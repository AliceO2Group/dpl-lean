import DplLean.CurrentComplete

/-!
# #16359 and #16365: the `CompletedSlots` round trip in `getInputSpan` (O2 remote/dev ed96b9425bee)

#16359 (9ea9593f8437 "route completions through a per-processor queue", f70f73558d58 "add
a bounded hand-off for completed slots"; ktf's MT stack PR 1) is on dev. Since then
`getInputSpan(slot, op, timeslice)` (DataProcessingDevice.cxx:2276-2304 at ed96b9425bee,
called at :2536) does the following:

1. takes `relayer.completeSlot(slot, op)`, which `CurrentComplete.scompleteSlot` models;
2. locks the processor's `completedSlotsMutex` (DataProcessingContext.h:49-57);
3. pushes the arena with a `CompletedSlot` description (CompletedSlots.h:38-44) into the
   processor's `CompletedSlots` (CompletedSlots.h:71-106), under `assert(queued)`;
4. pops a description at once, under `assert(got)`;
5. moves `queue.arena(taken.arena)` into `currentSetOfInputs`;
6. calls `queue.release(taken.arena)`.

The lock is held until the accessors are built. #16365 (MT PR 2, merged between
57bee18751eb and ed96b9425bee as the same diffs as its head 91f193b9116c) adds one call
before step 1, `markAsDispatching` (92b695f8031e; `Outbound`, `OutboundPR2`), which does
not touch the arena or the queue, and changes the queue itself (92b25e499c29, "make the
hand-off queues safe for many threads", PR 2's 69b76b63033e).

`CompletedSlots` (CompletedSlots.cxx at ed96b9425bee) has four parts:

* `mArenas`, the arena cells, as many as the pool's capacity (:38-49).
* `mSlots`, a `SlotPool` (SlotPool.cxx): the free indices in an x9 ring of their own,
  filled with `0, 1, ..., capacity - 1` by the constructor (`SlotPool::SlotPool`, which
  now does the rounding to `completedSlotsCapacity()` or 64, at least 2 and even, that
  `evenCapacity` did). `take` claims one of `mAvailable` and reads the ring with the
  spinning shared read; `give` writes the ring with the spinning write. One thread at a
  time this is a FIFO: the index released first is taken first. Before 92b25e499c29 it
  was a `std::vector` used as a stack (the index released last was taken first).
* `mQueued`, the number of descriptions written and not yet claimed by a pop.
* an x9 inbox of the same size, which carries the descriptions with the cell index.

`push` (:58-75) fails if `take` fails. Otherwise it moves the arena into the cell, writes
the description with the spinning `x9_write_to_inbox_spin` (x9.c:320-335) and counts it
in `mQueued`. It no longer moves the arena back: the write cannot fail, it spins. `pop`
(:77-92) answers false if `mQueued` is 0, else claims one and reads with the spinning
`x9_read_from_shared_inbox_spin` (x9.c:414-437). `release` (:94-101) clears the cell and
gives the index back to the pool.

The model is the C++ in sequence. That is exact, because the only user of the queue is
`getInputSpan`, and it holds the mutex from the push to the release. The x9 inbox is
modelled as its ring (`X9`): `sz` cells, a write and a read index, each used modulo `sz`
(`x9_load_idx`, x9.c:93-101, is a remainder by Lemire's method). The spinning calls
take the next index at every try (`x9_increment_idx`), so one thread at a time a
spinning write lands in the first free cell from the write index on, and a spinning read
takes the first occupied cell from the read index on; if there is none, it spins for
ever (`none` in the model). The `SlotPool` ring is a list, oldest first: one thread at a
time its spinning calls never skip a cell, as `mAvailable` is its length and a
`give` writes only an index that was taken. Arenas are a type parameter. A cell's `none`
is an empty arena: default-constructed, moved from, or cleared. Asserts are compiled
out (`NDEBUG`, as in release builds), so a failed push or pop goes on as the C++ does.

## What is proved

* `roundTrip_idle`: if the queue is idle (inbox empty, nothing queued, every cell empty,
  a free index, capacity > 0), the round trip terminates and hands back exactly the arena
  pushed, with the description pushed. The push cannot fail. Afterwards the queue is idle
  again, with the same (empty) cells, and the index used moved from the front of the
  free list to its back (at 57bee18751eb, with the stack, the free list came back
  unchanged).
* `fresh_idle`: the queue as constructed is idle.
* `runRT_fresh`: any sequence of round trips from the constructed queue delivers each
  arena exactly once, to its own call, in order, and leaves the queue idle. Nothing is
  lost, duplicated or handed to another call. Streams of one processor interleave their
  `completeSlot` calls, but their round trips are atomic for the queue (the mutex), so
  this covers every interleaving.
* `getInputSpanDev_eq`: **`getInputSpan_eq` carries over to dev**. The device gets the
  same arena and the slot keeps the same arena as at e0117406d359 (`getInputSpan`) and
  at 0d267ec5d787 (`getInputSpanOld`), for every op, every arena and every sequence of
  calls (`runDev_eq`).

So 92b25e499c29 changes which index a round trip uses, never what it hands over: the
statements are those proved at 57bee18751eb, except that `roundTrip_idle` gives the free
list rotated instead of unchanged, and that each now also says the round trip terminates.

## A full queue

On dev the queue is never full or non-empty at the push, because it is idle outside the
mutex and the C++ never pushes twice without popping. If it were, `getInputSpan` would
not fail cleanly. With asserts off, a failed push leaves the arena in the lambda's local
`arena`, which is destroyed at return, so its messages are dropped. The pop then hands
over another call's arena, or, with nothing queued, `taken.arena = 0` and cell 0's
(empty or foreign) arena. `release(0)` then frees index 0 while another call may still
hold it, and that call frees it again. The traces `tFull`, `tBehind` and `tZero` show
these cases; they read the same at 57bee18751eb and at ed96b9425bee. They are
unreachable on dev (`runRT_fresh`). The class comment's contract ("Full is a normal
condition ... who can leave the slot ready and offer it again later") is not what
`getInputSpan` does; its own comment says the queue "cannot refuse" here, which is what
the theorems prove.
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

/-- The offset from `s` of the first cell for which `p` holds, looking at most once round
the ring: where a spinning call, which takes the next index at every try, ends. -/
def firstFrom (x : X9 μ) (s : Nat) (p : Option μ → Bool) : Option Nat :=
  (List.range x.sz).find? fun k => p (x.cells ((s + k) % x.sz))

/-- `x9_write_to_inbox_spin`, one thread at a time: the first free cell from the write
index on. `none`: every cell is occupied, and it spins for ever. -/
def writeSpin (x : X9 μ) (m : μ) : Option (X9 μ) :=
  (x.firstFrom x.w Option.isNone).map fun k =>
    { x with cells := upd x.cells ((x.w + k) % x.sz) (some m), w := x.w + k + 1 }

/-- `x9_read_from_shared_inbox_spin`, one thread at a time: the first occupied cell from
the read index on. `none`: every cell is empty, and it spins for ever. -/
def readSpin (x : X9 μ) : Option (μ × X9 μ) :=
  (x.firstFrom x.r Option.isSome).bind fun k =>
    (x.cells ((x.r + k) % x.sz)).map fun m =>
      (m, { x with cells := upd x.cells ((x.r + k) % x.sz) none, r := x.r + k + 1 })

/-- Empty: every cell free and both indices equal. -/
def Empty (x : X9 μ) : Prop := x.r = x.w ∧ ∀ k, x.cells k = none

end X9

/-- `CompletedSlots` on dev: the arena cells, the free indices (`mSlots`, the `SlotPool`
ring, the next to be taken first), `mQueued`, and the inbox of descriptions
`(what, arena index)`. -/
structure CS (α β : Type) where
  cap : Nat
  cells : Nat → Option α
  free : List Nat
  queued : Nat
  inbox : X9 (β × Nat)

namespace CS
variable {α β : Type}

/-- `CompletedSlots(capacity)` with `capacity` already made even (`SlotPool::SlotPool`). -/
def fresh (cap : Nat) : CS α β :=
  { cap := cap, cells := fun _ => none, free := List.range cap, queued := 0,
    inbox := { sz := cap, cells := fun _ => none, r := 0, w := 0 } }

/-- `CompletedSlots::push`: whether it was queued, the queue, and what the caller still
holds (`arena`, left with the caller if no index is free). `none`: it spins for ever. -/
def push (q : CS α β) (a : α) (m : β) : Option (Bool × CS α β × Option α) :=
  match q.free with
  | [] => some (false, q, some a)
  | i :: rest =>
    (q.inbox.writeSpin (m, i)).map fun x =>
      (true, { q with cells := upd q.cells i (some a), free := rest, queued := q.queued + 1,
                      inbox := x }, none)

/-- `CompletedSlots::pop`. `none`: it spins for ever. -/
def pop (q : CS α β) : Option (Option (β × Nat) × CS α β) :=
  if q.queued = 0 then some (none, q)
  else q.inbox.readSpin.map fun (d, x) => (some d, { q with queued := q.queued - 1, inbox := x })

/-- `CompletedSlots::release`: clear the cell, give the index back (`SlotPool::give`, to
the back of the ring). -/
def release (q : CS α β) (i : Nat) : CS α β :=
  { q with cells := upd q.cells i none, free := q.free ++ [i] }

/-- Idle: as between two round trips. -/
def Idle (q : CS α β) : Prop :=
  q.inbox.Empty ∧ 0 < q.inbox.sz ∧ q.queued = 0 ∧ (∀ k, q.cells k = none) ∧ q.free ≠ []

end CS

open CS

/-- The round trip of `getInputSpan` (DataProcessingDevice.cxx:2294-2304 at ed96b9425bee),
asserts compiled out: what `currentSetOfInputs` gets (`none`: an empty arena), the
description popped, and the queue after. The caller's `arena`, if the push failed, is
destroyed at the end of the lambda. `none`: the push or the pop spins for ever. -/
def roundTrip {α β : Type} (q : CS α β) (a : α) (m : β) :
    Option (Option α × Option (β × Nat) × CS α β) := do
  let (_, q1, _) ← q.push a m
  let (d, q2) ← q1.pop
  -- `CompletedSlot taken{}`: `arena = 0` unless the pop filled it.
  let i := match d with | some (_, i) => i | none => 0
  pure (q2.cells i, d, q2.release i)

theorem find_range_zero {p : Nat → Bool} {n : Nat} (hn : 0 < n) (h : p 0 = true) :
    (List.range n).find? p = some 0 := by
  cases n with
  | zero => cases hn
  | succ n => simp [List.range_succ_eq_map, h]

theorem fresh_idle {α β : Type} {cap : Nat} (h : 0 < cap) : (CS.fresh cap : CS α β).Idle := by
  refine ⟨⟨rfl, fun _ => rfl⟩, h, rfl, fun _ => rfl, ?_⟩
  simp only [CS.fresh]
  cases cap with
  | zero => cases h
  | succ n => simp [List.range_succ_eq_map]

theorem upd_upd_none {α : Type} {c : Nat → Option α} (h : ∀ k, c k = none) (i : Nat) (x : Option α) :
    upd (upd c i x) i none = c := by
  funext k; by_cases hk : k = i
  · subst hk; simp [upd, h]
  · simp [upd, hk]

/-- **The round trip on an idle queue**: the push succeeds, the round trip terminates, the
pop returns the description and the arena just pushed, and the queue is idle again with
the same cells and the index used moved to the back of the free list. -/
theorem roundTrip_idle {α β : Type} {q : CS α β} (hq : q.Idle) (a : α) (m : β) :
    ∃ i rest q', q.free = i :: rest ∧ (q.push a m).map (·.1) = some true ∧
      roundTrip q a m = some (some a, some (m, i), q') ∧
      q'.Idle ∧ q'.free = rest ++ [i] ∧ q'.cells = q.cells := by
  obtain ⟨⟨hrw, hx⟩, hsz, hqd, hc, hf⟩ := hq
  match hfree : q.free with
  | [] => exact absurd hfree hf
  | i :: rest =>
    let x1 : X9 (β × Nat) :=
      { q.inbox with cells := upd q.inbox.cells (q.inbox.w % q.inbox.sz) (some (m, i)), w := q.inbox.w + 1 }
    let q1 : CS α β := { q with cells := upd q.cells i (some a), free := rest, queued := 1, inbox := x1 }
    have hw : q.inbox.writeSpin (m, i) = some x1 := by
      have h0 : q.inbox.firstFrom q.inbox.w Option.isNone = some 0 :=
        find_range_zero hsz (by simp [hx])
      simp [X9.writeSpin, h0, x1]
    have hpush : q.push a m = some (true, q1, none) := by
      simp [CS.push, hfree, hw, q1, hqd]
    let x2 : X9 (β × Nat) := { x1 with cells := upd x1.cells (x1.r % x1.sz) none, r := x1.r + 1 }
    have hcell : x1.cells (x1.r % x1.sz) = some (m, i) := by simp [x1, hrw, upd]
    have hr : x1.readSpin = some ((m, i), x2) := by
      have h0 : x1.firstFrom x1.r Option.isSome = some 0 :=
        find_range_zero (show 0 < x1.sz from hsz) (by simp [hcell])
      simp [X9.readSpin, h0, hcell, x2]
    have hpop : q1.pop = some (some (m, i), { q1 with queued := 0, inbox := x2 }) := by
      simp [CS.pop, q1, hr]
    have hcellA : q1.cells i = some a := by simp [q1, upd]
    refine ⟨i, rest, CS.release { q1 with queued := 0, inbox := x2 } i, rfl, by simp [hpush], ?_, ?_,
      by simp [CS.release, q1], ?_⟩
    · simp [roundTrip, hpush, hpop, hcellA]
    · refine ⟨⟨by simp [CS.release, x2, x1, hrw], fun k => ?_⟩, hsz, rfl, fun k => ?_, by simp [CS.release]⟩
      · by_cases hk : k = q.inbox.w % q.inbox.sz <;> simp [CS.release, x2, x1, hrw, upd, hk, hx]
      · by_cases hk : k = i <;> simp [CS.release, q1, upd, hk, hc]
    · funext k; by_cases hk : k = i <;> simp [CS.release, q1, upd, hk, hc]

/-- Round trips in sequence: what each call gets, and the queue after (`none`: one of
them spins for ever). -/
def runRT {α β : Type} : CS α β → List (α × β) → Option (List (Option α) × CS α β)
  | q, [] => some ([], q)
  | q, (a, m) :: rest => do
    let (got, _, q1) ← roundTrip q a m
    let (gots, q') ← runRT q1 rest
    pure (got :: gots, q')

/-- **Nothing lost, duplicated or swapped**: from an idle queue (as constructed, or
between two calls), every call terminates and gets exactly the arena it pushed, and the
queue is idle at the end. -/
theorem runRT_idle {α β : Type} : ∀ (calls : List (α × β)) (q : CS α β), q.Idle →
    ∃ q', runRT q calls = some (calls.map (fun c => some c.1), q') ∧ q'.Idle
  | [], q, hq => ⟨q, rfl, hq⟩
  | (a, m) :: rest, q, hq => by
    obtain ⟨_, _, q1, _, _, h1, h2, _, _⟩ := roundTrip_idle hq a m
    obtain ⟨q', ih1, ih2⟩ := runRT_idle rest q1 h2
    exact ⟨q', by simp [runRT, h1, ih1], ih2⟩

theorem runRT_fresh {α β : Type} {cap : Nat} (h : 0 < cap) (calls : List (α × β)) :
    ∃ q', runRT (CS.fresh cap) calls = some (calls.map (fun c => some c.1), q') ∧ q'.Idle :=
  runRT_idle calls _ (fresh_idle h)

/-! ## `getInputSpan` on dev -/

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent DPL.Current in
/-- `getInputSpan(slot, op, timeslice)` at ed96b9425bee: `completeSlot`, then the round
trip (`markAsDispatching` before them touches neither). The arena the action gets
(`none`: empty), the arena the slot keeps, the queue; `none`: the round trip spins for
ever. -/
def getInputSpanDev {β : Type} (q : CS SArena β) (op : DPL.Op) (a : SArena) (m : β) :
    Option ((Option SArena × SArena) × CS SArena β) :=
  let r := scompleteSlot op a
  (roundTrip q r.1 m).map fun t => ((t.1, r.2), t.2.2)

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent DPL.Current in
/-- **`getInputSpan_eq` holds on dev**: on an idle queue (always, between calls), the call
terminates, the action gets the arena `completeSlot` hands out and the slot keeps the
same arena as at e0117406d359 and 0d267ec5d787, for every op and arena; the queue stays
idle. -/
theorem getInputSpanDev_eq {β : Type} {q : CS SArena β} (hq : q.Idle) (op : DPL.Op) (a : SArena) (m : β) :
    ∃ q', getInputSpanDev q op a m = some ((some (getInputSpan op a).1, (getInputSpan op a).2), q') ∧
    getInputSpanDev q op a m = some ((some (getInputSpanOld op a).1, (getInputSpanOld op a).2), q') ∧
    q'.Idle := by
  obtain ⟨_, _, q', _, _, h1, h3, _, _⟩ := roundTrip_idle hq (scompleteSlot op a).1 m
  refine ⟨q', ?_, ?_, h3⟩
  · simp only [getInputSpanDev, h1]; rfl
  · simp only [getInputSpanDev, h1, ← getInputSpan_eq]; rfl

/-- Calls of `getInputSpan` in sequence (any interleaving of the streams: the round trips
are atomic under `completedSlotsMutex`). -/
def runDev {β : Type} : CS CostFix2.SArena β → List (DPL.Op × CostFix2.SArena × β) →
    Option (List (Option CostFix2.SArena × CostFix2.SArena) × CS CostFix2.SArena β)
  | q, [] => some ([], q)
  | q, (op, a, m) :: rest => do
    let (got, q1) ← getInputSpanDev q op a m
    let (gots, q') ← runDev q1 rest
    pure (got :: gots, q')

open DPL.Current in
/-- **Every call of a processor's `getInputSpan` on dev, from construction on, is the
`getInputSpan` of 0d267ec5d787** (`getInputSpanOld`): every call terminates, with the
same arena handed out and the same arena kept. -/
theorem runDev_eq {β : Type} {cap : Nat} (hcap : 0 < cap) (calls : List (DPL.Op × CostFix2.SArena × β)) :
    (runDev (CS.fresh cap) calls).map Prod.fst =
      some (calls.map (fun c => (some (getInputSpanOld c.1 c.2.1).1, (getInputSpanOld c.1 c.2.1).2))) := by
  suffices ∀ (q : CS CostFix2.SArena β), q.Idle → (runDev q calls).map Prod.fst =
      some (calls.map (fun c => (some (getInputSpanOld c.1 c.2.1).1, (getInputSpanOld c.1 c.2.1).2))) from
    this _ (fresh_idle hcap)
  induction calls with
  | nil => intro _ _; rfl
  | cons c rest ih =>
    intro q hq
    obtain ⟨op, a, m⟩ := c
    obtain ⟨q', _, h2, h3⟩ := getInputSpanDev_eq hq op a m
    have ih' := ih q' h3
    revert ih'
    cases hr : runDev q' rest with
    | none => intro h; cases h
    | some p => intro h; simp at h; simp [runDev, h2, hr, h]

/-! ## If the queue were not idle (unreachable on dev) -/

/-- Capacity 2, both arenas (10, 11) in flight. -/
def qFull : CS Nat Unit :=
  { cap := 2, cells := fun k => if k = 0 then some 10 else if k = 1 then some 11 else none, free := [],
    queued := 2,
    inbox := { sz := 2, cells := fun k => if k = 0 then some ((), 0) else if k = 1 then some ((), 1) else none,
               r := 0, w := 2 } }

/-- A full queue: the push fails, the call gets arena 10 of another call, its own arena 7
is dropped. -/
theorem tFull : (qFull.push 7 ()).map (·.1) = some false ∧
    (roundTrip qFull 7 ()).map (·.1) = some (some 10) := by decide

/-- Capacity 2, arena 10 queued and not popped. -/
def qBehind : CS Nat Unit :=
  { cap := 2, cells := fun k => if k = 0 then some 10 else none, free := [1], queued := 1,
    inbox := { sz := 2, cells := fun k => if k = 0 then some ((), 0) else none, r := 0, w := 1 } }

/-- A queue with something in it: the call gets the older arena 10, and its own 7 stays
queued for the next call. -/
theorem tBehind : (roundTrip qBehind 7 ()).map (·.1) = some (some 10) ∧
    ((roundTrip qBehind 7 ()).bind fun t => t.2.2.pop.bind fun p =>
      (p.1.map Prod.snd).bind t.2.2.cells) = some 7 := by
  decide

/-- An empty queue whose cell 0 holds an arena still in flight elsewhere, and a push
which fails: `taken.arena = 0` hands that arena over, and index 0 goes back to the free
indices while its holder has not released it. -/
def qZero : CS Nat Unit :=
  { cap := 2, cells := fun k => if k = 0 then some 10 else none, free := [], queued := 0,
    inbox := { sz := 2, cells := fun _ => none, r := 0, w := 0 } }

theorem tZero : (roundTrip qZero 7 ()).map (fun t => (t.1, t.2.1, t.2.2.free)) =
    some (some 10, none, [0]) := by decide

end DPL.Completed
