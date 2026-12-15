import DplLean.CurrentComplete

/-!
# #16359: the `CompletedSlots` round trip in `getInputSpan` (O2 remote/dev 57bee18751eb)

#16359 (9ea9593f8437 "route completions through a per-processor queue", f70f73558d58 "add
a bounded hand-off for completed slots"; ktf's MT stack PR 1) is on dev. Since then
`getInputSpan(slot, op, timeslice)` (DataProcessingDevice.cxx:2282-2308 at 57bee18751eb,
called at :2540) does the following:

1. takes `relayer.completeSlot(slot, op)`, which `CurrentComplete.scompleteSlot` models;
2. locks the processor's `completedSlotsMutex` (DataProcessingContext.h:49-57);
3. pushes the arena with a `CompletedSlot` description (CompletedSlots.h:36-42) into the
   processor's `CompletedSlots` (CompletedSlots.h:69-103), under `assert(queued)`;
4. pops a description at once, under `assert(got)`;
5. moves `queue.arena(taken.arena)` into `currentSetOfInputs`;
6. calls `queue.release(taken.arena)`.

The lock is held until the accessors are built. Nothing in remote/dev between
73f2b83c8f62 and 57bee18751eb touches this code. The only change is the `OutboundQueue`
(57bee18751eb), which nothing here uses.

`CompletedSlots` (CompletedSlots.cxx at 57bee18751eb) has three parts:

* `mArenas`, the arena cells. Their number is `evenCapacity(completedSlotsCapacity())`
  (:41-44, :47-61): `DPL_COMPLETED_SLOTS_CAPACITY` or 64, at least 2 and even.
* `mFree`, a `std::vector` used as a stack: `push` takes `back()`, `release` does
  `push_back`.
* an x9 inbox of the same size, which carries the descriptions with the cell index.

`push` (:70-87) does three things. It fails if `mFree` is empty. Otherwise it moves the
arena into the cell and writes the description with the non-spinning
`x9_write_to_inbox` (x9.c:302-318). If that write fails, it moves the arena back to the
caller and returns false, leaving the index free. `pop` (:89-93) is
`x9_read_from_shared_inbox` (x9.c:390-412). `release` (:95-102) clears the cell and pushes
the index back.

The model is the C++ in sequence. That is exact, because the only user of the queue is
`getInputSpan` (no other reference at 57bee18751eb), and it holds the mutex from the push
to the release. The x9 inbox is modelled as its ring (`X9`): `sz` cells, a write index
and a read index, each used modulo `sz` (`x9_load_idx`, x9.c:93-101, is a remainder by
Lemire's method). A write fails iff the cell at the write index is occupied. A read
fails iff the cell at the read index is empty. With one thread at a time the
`msg_written` / `shared` flags change nothing. They matter with concurrent producers,
which is the bug that 69b76b63033e (PR 2) describes and avoids with a spinning write.
Arenas are a type parameter. A cell's `none` is an empty arena: default-constructed,
moved from, or cleared. Asserts are compiled out (`NDEBUG`, as in release builds), so a
failed push or pop goes on as the C++ does.

## What is proved

* `roundTrip_idle`: if the queue is idle (inbox empty, every cell empty, every index
  free, capacity > 0), the round trip hands back exactly the arena pushed, with the
  description pushed. The push cannot fail. Afterwards the queue is idle again, with the
  same free stack and the same (empty) cells.
* `fresh_idle`: the queue as constructed is idle.
* `runRT_fresh`: any sequence of round trips from the constructed queue delivers each
  arena exactly once, to its own call, in order, and leaves the queue idle. Nothing is
  lost, duplicated or handed to another call. Streams of one processor interleave their
  `completeSlot` calls, but their round trips are atomic for the queue (the mutex), so
  this covers every interleaving.
* `getInputSpanDev_eq`: **`getInputSpan_eq` carries over to dev**. The device gets the
  same arena and the slot keeps the same arena as at e0117406d359 (`getInputSpan`) and
  at 0d267ec5d787 (`getInputSpanOld`), for every op, every arena and every sequence of
  calls.

## A full queue

On dev the queue is never full or non-empty at the push, because it is idle outside the
mutex and the C++ never pushes twice without popping. If it were, `getInputSpan` would
not fail cleanly. With asserts off, a failed push leaves the arena in the lambda's local
`arena`, which is destroyed at return, so its messages are dropped. The pop then hands
over another call's arena, or, with nothing queued, `taken.arena = 0` and cell 0's
(empty or foreign) arena. `release(0)` then frees index 0 while another call may still
hold it, and that call frees it again. The traces `tFull`, `tBehind` and `tZero` show
these cases. They are unreachable on dev (`runRT_fresh`). The class
comment's contract ("Full is a normal condition ... who can leave the slot ready and
offer it again later") is not what `getInputSpan` does; its own comment says the queue
"cannot refuse" here, which is what the theorems prove.

PR 2 (#16365, 69b76b63033e) replaces `mFree` by a `SlotPool` ring and the inbox write by a
spinning one, and its `pop` claims a count first. The round trip is still under the
mutex. It is not modelled here; with a FIFO free list the idle argument is the same, up
to which index comes next.
-/

namespace DPL.Completed

/-- The x9 inbox as a ring: `sz` cells (`slot_has_data` and the message), the write and
read indices (taken modulo `sz`). -/
structure X9 (μ : Type) where
  sz : Nat
  cells : Nat → Option μ
  r : Nat
  w : Nat

namespace X9
variable {μ : Type}

/-- `x9_write_to_inbox`, one thread at a time. -/
def write (x : X9 μ) (m : μ) : Bool × X9 μ :=
  match x.cells (x.w % x.sz) with
  | none => (true, { x with cells := upd x.cells (x.w % x.sz) (some m), w := x.w + 1 })
  | some _ => (false, x)

/-- `x9_read_from_shared_inbox`, one thread at a time. -/
def read (x : X9 μ) : Option μ × X9 μ :=
  match x.cells (x.r % x.sz) with
  | some m => (some m, { x with cells := upd x.cells (x.r % x.sz) none, r := x.r + 1 })
  | none => (none, x)

/-- Empty: every cell free and both indices equal. -/
def Empty (x : X9 μ) : Prop := x.r = x.w ∧ ∀ k, x.cells k = none

end X9

/-- `CompletedSlots` on dev: the arena cells, the free stack (`mFree`, its back first)
and the inbox of descriptions `(what, arena index)`. -/
structure CS (α β : Type) where
  cap : Nat
  cells : Nat → Option α
  free : List Nat
  inbox : X9 (β × Nat)

namespace CS
variable {α β : Type}

/-- `CompletedSlots(capacity)` with `capacity` already made even. -/
def fresh (cap : Nat) : CS α β :=
  { cap := cap, cells := fun _ => none, free := List.range cap,
    inbox := { sz := cap, cells := fun _ => none, r := 0, w := 0 } }

/-- `CompletedSlots::push`: whether it was queued, the queue, and what the caller still
holds (`arena`, moved back on failure). -/
def push (q : CS α β) (a : α) (m : β) : Bool × CS α β × Option α :=
  match q.free with
  | [] => (false, q, some a)
  | i :: rest =>
    match q.inbox.write (m, i) with
    | (true, x) => (true, { q with cells := upd q.cells i (some a), free := rest, inbox := x }, none)
    | (false, _) => (false, { q with cells := upd q.cells i none }, some a)

/-- `CompletedSlots::pop`. -/
def pop (q : CS α β) : Option (β × Nat) × CS α β :=
  let (d, x) := q.inbox.read
  (d, { q with inbox := x })

/-- `CompletedSlots::release`: clear the cell, give the index back. -/
def release (q : CS α β) (i : Nat) : CS α β :=
  { q with cells := upd q.cells i none, free := i :: q.free }

/-- Idle: as between two round trips. -/
def Idle (q : CS α β) : Prop :=
  q.inbox.Empty ∧ (∀ k, q.cells k = none) ∧ q.free ≠ []

end CS

open CS

/-- The round trip of `getInputSpan` (DataProcessingDevice.cxx:2298-2308 at 57bee18751eb),
asserts compiled out: what `currentSetOfInputs` gets (`none`: an empty arena), the
description popped, and the queue after. The caller's `arena`, if the push failed, is
destroyed at the end of the lambda. -/
def roundTrip {α β : Type} (q : CS α β) (a : α) (m : β) : Option α × Option (β × Nat) × CS α β :=
  let q1 := (q.push a m).2.1
  let (d, q2) := q1.pop
  -- `CompletedSlot taken{}`: `arena = 0` unless the pop filled it.
  let i := match d with | some (_, i) => i | none => 0
  (q2.cells i, d, (q2.release i))

theorem fresh_idle {α β : Type} {cap : Nat} (h : 0 < cap) : (CS.fresh cap : CS α β).Idle := by
  refine ⟨⟨rfl, fun _ => rfl⟩, fun _ => rfl, ?_⟩
  simp only [CS.fresh]
  cases cap with
  | zero => cases h
  | succ n => simp [List.range_succ_eq_map]

theorem upd_upd_none {α : Type} {c : Nat → Option α} (h : ∀ k, c k = none) (i : Nat) (x : Option α) :
    upd (upd c i x) i none = c := by
  funext k; by_cases hk : k = i
  · subst hk; simp [upd, h]
  · simp [upd, hk]

/-- **The round trip on an idle queue**: the push succeeds, the pop returns the
description and the arena just pushed, and the queue is idle again with the same free
stack and cells. -/
theorem roundTrip_idle {α β : Type} {q : CS α β} (hq : q.Idle) (a : α) (m : β) :
    (q.push a m).1 = true ∧ ∃ i, (roundTrip q a m).1 = some a ∧ (roundTrip q a m).2.1 = some (m, i) ∧
      (roundTrip q a m).2.2.Idle ∧ (roundTrip q a m).2.2.free = q.free ∧
      (roundTrip q a m).2.2.cells = q.cells := by
  obtain ⟨⟨hrw, hx⟩, hc, hf⟩ := hq
  match hfree : q.free with
  | [] => exact absurd hfree hf
  | i :: rest =>
    let x1 : X9 (β × Nat) :=
      { q.inbox with cells := upd q.inbox.cells (q.inbox.w % q.inbox.sz) (some (m, i)), w := q.inbox.w + 1 }
    let q1 : CS α β := { q with cells := upd q.cells i (some a), free := rest, inbox := x1 }
    have hw : q.inbox.write (m, i) = (true, x1) := by
      simp [X9.write, hx, x1]
    have hpush : q.push a m = (true, q1, none) := by
      simp only [CS.push, hfree, hw, q1]
    have hread : q1.inbox.cells (q1.inbox.r % q1.inbox.sz) = some (m, i) := by
      simp [q1, x1, hrw, upd]
    have hcell : q1.cells i = some a := by simp [q1, upd]
    refine ⟨by rw [hpush], i, ?_⟩
    simp only [roundTrip, hpush, CS.pop, X9.read, hread, CS.release, hcell]
    refine ⟨trivial, trivial, ⟨⟨by simp [q1, x1, hrw], fun k => ?_⟩, fun k => ?_, by simp⟩, by simp [q1], ?_⟩
    · by_cases hk : k = q.inbox.w % q.inbox.sz <;> simp [q1, x1, hrw, upd, hk, hx]
    · by_cases hk : k = i <;> simp [q1, upd, hk, hc]
    · funext k; by_cases hk : k = i <;> simp [q1, upd, hk, hc]

/-- Round trips in sequence: what each call gets, and the queue after. -/
def runRT {α β : Type} : CS α β → List (α × β) → List (Option α) × CS α β
  | q, [] => ([], q)
  | q, (a, m) :: rest =>
    let r := roundTrip q a m
    let (got, q') := runRT r.2.2 rest
    (r.1 :: got, q')

/-- **Nothing lost, duplicated or swapped**: from an idle queue (as constructed, or
between two calls), every call gets exactly the arena it pushed, and the queue is idle
at the end. -/
theorem runRT_idle {α β : Type} : ∀ (calls : List (α × β)) (q : CS α β), q.Idle →
    (runRT q calls).1 = calls.map (fun c => some c.1) ∧ (runRT q calls).2.Idle
  | [], _, hq => ⟨rfl, hq⟩
  | (a, m) :: rest, q, hq => by
    obtain ⟨_, _, h1, _, h3, _⟩ := roundTrip_idle hq a m
    obtain ⟨ih1, ih2⟩ := runRT_idle rest _ h3
    exact ⟨by simp [runRT, h1, ih1], by simpa [runRT] using ih2⟩

theorem runRT_fresh {α β : Type} {cap : Nat} (h : 0 < cap) (calls : List (α × β)) :
    (runRT (CS.fresh cap) calls).1 = calls.map (fun c => some c.1) ∧ (runRT (CS.fresh cap) calls).2.Idle :=
  runRT_idle calls _ (fresh_idle h)

/-! ## `getInputSpan` on dev -/

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent DPL.Current in
/-- `getInputSpan(slot, op, timeslice)` at 57bee18751eb: `completeSlot`, then the round
trip. The arena the action gets (`none`: empty), the arena the slot keeps, the queue. -/
def getInputSpanDev {β : Type} (q : CS SArena β) (op : DPL.Op) (a : SArena) (m : β) :
    (Option SArena × SArena) × CS SArena β :=
  let r := scompleteSlot op a
  let t := roundTrip q r.1 m
  ((t.1, r.2), t.2.2)

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent DPL.Current in
/-- **`getInputSpan_eq` holds on dev**: on an idle queue (always, between calls), the
action gets the arena `completeSlot` hands out and the slot keeps the same arena as at
e0117406d359 and 0d267ec5d787, for every op and arena; the queue stays idle. -/
theorem getInputSpanDev_eq {β : Type} {q : CS SArena β} (hq : q.Idle) (op : DPL.Op) (a : SArena) (m : β) :
    (getInputSpanDev q op a m).1 = (some (getInputSpan op a).1, (getInputSpan op a).2) ∧
    (getInputSpanDev q op a m).1 = (some (getInputSpanOld op a).1, (getInputSpanOld op a).2) ∧
    (getInputSpanDev q op a m).2.Idle := by
  obtain ⟨_, _, h1, _, h3, _⟩ := roundTrip_idle hq (scompleteSlot op a).1 m
  refine ⟨?_, ?_, h3⟩
  · simp only [getInputSpanDev, h1]; rfl
  · simp only [getInputSpanDev, h1, ← getInputSpan_eq]; rfl

/-- Calls of `getInputSpan` in sequence (any interleaving of the streams: the round trips
are atomic under `completedSlotsMutex`). -/
def runDev {β : Type} : CS CostFix2.SArena β → List (DPL.Op × CostFix2.SArena × β) →
    List (Option CostFix2.SArena × CostFix2.SArena) × CS CostFix2.SArena β
  | q, [] => ([], q)
  | q, (op, a, m) :: rest =>
    let r := getInputSpanDev q op a m
    let (got, q') := runDev r.2 rest
    (r.1 :: got, q')

open DPL.Current in
/-- **Every call of a processor's `getInputSpan` on dev, from construction on, is the
`getInputSpan` of 0d267ec5d787** (`getInputSpanOld`): same arena handed out, same arena
kept, for each call. -/
theorem runDev_eq {β : Type} {cap : Nat} (hcap : 0 < cap) (calls : List (DPL.Op × CostFix2.SArena × β)) :
    (runDev (CS.fresh cap) calls).1 =
      calls.map (fun c => (some (getInputSpanOld c.1 c.2.1).1, (getInputSpanOld c.1 c.2.1).2)) := by
  suffices ∀ (q : CS CostFix2.SArena β), q.Idle → (runDev q calls).1 =
      calls.map (fun c => (some (getInputSpanOld c.1 c.2.1).1, (getInputSpanOld c.1 c.2.1).2)) from
    this _ (fresh_idle hcap)
  induction calls with
  | nil => intro _ _; rfl
  | cons c rest ih =>
    intro q hq
    obtain ⟨op, a, m⟩ := c
    obtain ⟨_, h2, h3⟩ := getInputSpanDev_eq hq op a m
    simp only [runDev, List.map_cons, h2, ih _ h3]

/-! ## If the queue were not idle (unreachable on dev) -/

/-- Capacity 2, both arenas (10, 11) in flight. -/
def qFull : CS Nat Unit :=
  { cap := 2, cells := fun k => if k = 0 then some 10 else if k = 1 then some 11 else none, free := [],
    inbox := { sz := 2, cells := fun k => if k = 0 then some ((), 0) else if k = 1 then some ((), 1) else none,
               r := 0, w := 2 } }

/-- A full queue: the push fails, the call gets arena 10 of another call, its own arena 7
is dropped. -/
theorem tFull : (qFull.push 7 ()).1 = false ∧ (roundTrip qFull 7 ()).1 = some 10 := by decide

/-- Capacity 2, arena 10 queued and not popped. -/
def qBehind : CS Nat Unit :=
  { cap := 2, cells := fun k => if k = 0 then some 10 else none, free := [1],
    inbox := { sz := 2, cells := fun k => if k = 0 then some ((), 0) else none, r := 0, w := 1 } }

/-- A queue with something in it: the call gets the older arena 10, and its own 7 stays
queued for the next call. -/
theorem tBehind : (roundTrip qBehind 7 ()).1 = some 10 ∧
    ((roundTrip qBehind 7 ()).2.2.pop.1.map Prod.snd).bind ((roundTrip qBehind 7 ()).2.2.cells) = some 7 := by
  decide

/-- An empty queue whose cell 0 holds an arena still in flight elsewhere, and a push
which fails: `taken.arena = 0` hands that arena over, and index 0 goes back on the free
stack while its holder has not released it. -/
def qZero : CS Nat Unit :=
  { cap := 2, cells := fun k => if k = 0 then some 10 else none, free := [],
    inbox := { sz := 2, cells := fun _ => none, r := 0, w := 0 } }

theorem tZero : (roundTrip qZero 7 ()).1 = some 10 ∧ (roundTrip qZero 7 ()).2.1 = none ∧
    (roundTrip qZero 7 ()).2.2.free = [0] := by decide

end DPL.Completed
