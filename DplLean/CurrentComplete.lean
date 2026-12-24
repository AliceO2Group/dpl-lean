import DplLean.Current
import DplLean.Model

/-!
# #16342: every slot completion goes through `DataRelayer::completeSlot`

O2 #16342 ("DPL: route every slot completion through one call") is merged as e0117406d359,
the current O2 `dev`. It is a refactor: the choice between `consumeAllInputsForTimeslice`
and `consumeExistingInputsForTimeslice` moves from the device into the relayer. This file
switches the model of `dev` (`Current`) to it and proves that nothing changes: the slot
bookkeeping (`completeSlot_eq`), the arenas handed out and kept (`scompleteSlot_eq`,
`getInputSpan_eq`), and the arena guarantees of `Current` for the operations of `dev`,
where a dispatch completes its slot through `completeSlot` (`OpD`, `current_arena_inv_D`,
`current_lookups_total_D`, `current_dangling_never_null_D`).

It is a separate module because `Model` and the rate-limit modules that `Current` opens
both declare `Ev` and `TS`.

**Since #16359 (merged as 9ea9593f8437 and f70f73558d58, on remote/dev 73f2b83c8f62;
ktf's MT stack PR 1, aab8d7a006ec and 32df56de4b19 there) the arena makes a round trip
before the action gets it**: `getInputSpan(slot, op, timeslice)`
(DataProcessingDevice.cxx:2282-2308 at 73f2b83c8f62, the call :2540) takes
`relayer.completeSlot(slot, op)`, pushes it with a `CompletedSlot` description into the
processor's `CompletedSlots` ring (a fixed array of arenas, an index travels through an x9
ring), pops a description at once and moves `queue.arena(taken.arena)` into
`currentSetOfInputs`, all under the per-processor `completedSlotsMutex`, with
`assert(queued)` and `assert(got)`. The theorems below are about the code of e0117406d359;
CompletedSlots.lean models the round trip (at remote/dev ed96b9425bee, where #16365 changed
the queue's free list and x9 calls but not the round trip) and proves that they carry over: the pop hands back the arena just pushed, because the queue
is idle at every push (`getInputSpanDev_eq`, `runDev_eq`). Nothing else of `completeSlot`
or of the arena changed.
-/

namespace DPL.Current

/-! ## One call completes every slot (#16342, e0117406d359)

Before #16342 (0d267ec5d787) `tryDispatchComputation` chose the relayer call itself:
`shouldConsume = action.op == Consume || action.op == Discard`, then
`getInputSpan(slot, shouldConsume)` called `consumeAllInputsForTimeslice` or
`consumeExistingInputsForTimeslice`. #16342 moves that choice into the relayer:
`DataRelayer::completeSlot(slot, op)` (DataRelayer.cxx:884-897 at e0117406d359, declared at
DataRelayer.h:164 at e0117406d359), and `getInputSpan(action.slot, action.op)` calls it
(DataProcessingDevice.cxx:2261-2264 at e0117406d359, the call :2496). The merged
`completeSlot` is, token for token, the one of ktf's stack at 296e1c06bedb that
`Relayer.completeSlot` (Model.lean) models; the stack tip's adds the timeslice check of
the F1 fix, which is not on `dev`. The theorems below say that the refactor changes
nothing: per op, the same relayer call, on the slot bookkeeping and on the arena. -/

/-- `consumeAllInputsForTimeslice` on the slot bookkeeping: `markAsInvalid`, a fresh arena
(nothing present). `picked := false` is the stack's `markAsPicked(slot, false)`
(296e1c06bedb); `dev` had no `mPicked` before #16376, so there it was a ghost (since
9e2b6ce72857, merged with #16376, `dev` has it). -/
def rConsumeAll (r : Relayer) (k : Nat) : Relayer :=
  { r with slots := upd r.slots k { r.slots k with valid := false, present := fun _ => false, picked := false } }

/-- `consumeExistingInputsForTimeslice` on the slot bookkeeping: the slot stays valid with
its headers (only `picked`, the stack's ghost, is reset). -/
def rConsumeExisting (r : Relayer) (k : Nat) : Relayer :=
  { r with slots := upd r.slots k { r.slots k with picked := false } }

/-- **`completeSlot` is the old choice of the device** (#16342): Consume and Discard
consume all, every other op consumes the existing inputs. -/
theorem completeSlot_eq (r : Relayer) (k : Nat) (op : DPL.Op) :
    r.completeSlot k op =
      if op = .consume ∨ op = .discard then rConsumeAll r k else rConsumeExisting r k := by
  cases op <;> rfl

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
/-- `DataRelayer::completeSlot` on the slot's arena (DataRelayer.cxx:884-897 at
e0117406d359): the arena handed to the caller, and the one the slot keeps. Consume and
Discard: `consumeAllInputsForTimeslice` (the whole arena, a fresh one stays). The rest:
`consumeExistingInputsForTimeslice` (a copy of the headers with the moved payloads; the
slot keeps its headers, payloads moved out). -/
def scompleteSlot (op : DPL.Op) (a : SArena) : SArena × SArena :=
  match op with
  | .consume | .discard => sconsumeAll a
  | _ => (sconsumeExistingCopy a, sconsumeExisting a)

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
theorem scompleteSlot_eq (op : DPL.Op) (a : SArena) :
    scompleteSlot op a =
      if op = .consume ∨ op = .discard then sconsumeAll a
      else (sconsumeExistingCopy a, sconsumeExisting a) := by
  cases op <;> rfl

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
/-- `getInputSpan(slot, consume)` at 0d267ec5d787, with the device's
`shouldConsume = op ∈ {Consume, Discard}`. -/
def getInputSpanOld (op : DPL.Op) (a : SArena) : SArena × SArena :=
  let shouldConsume := decide (op = .consume ∨ op = .discard)
  if shouldConsume then sconsumeAll a else (sconsumeExistingCopy a, sconsumeExisting a)

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
/-- `getInputSpan(slot, op)` at e0117406d359: `relayer.completeSlot(slot, op)` (since #16359
the arena goes through `CompletedSlots` first: `Completed.getInputSpanDev`). -/
def getInputSpan (op : DPL.Op) (a : SArena) : SArena × SArena := scompleteSlot op a

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
/-- **No behaviour change** (#16342): for every op and every arena, the device gets the
same arena and the slot keeps the same arena as before. -/
theorem getInputSpan_eq (op : DPL.Op) (a : SArena) : getInputSpan op a = getInputSpanOld op a := by
  cases op <;> rfl

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
/-- What the arena a dispatch hands out satisfies: the invariant, both for the caller's
arena and for the one the slot keeps. -/
theorem scompleteSlot_inv (op : DPL.Op) {a : SArena} (h : SInv a) :
    SInv (scompleteSlot op a).1 ∧ SInv (scompleteSlot op a).2 := by
  cases op <;> first
    | exact sconsumeAll_inv h
    | exact ⟨sconsumeExistingCopy_inv h, sconsumeExisting_inv h⟩

/-- The relayer's operations on one slot's arena on `dev` since #16342: the dispatch goes
through `completeSlot` (`complete op`); `prune` is `pruneCache` / `clear`. -/
inductive OpD where
  | relay (i : Nat) (ms : List Arena.Msg)
  | expire (i : Nat)
  | drop (i : Nat)
  | complete (op : DPL.Op)
  | prune

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
def stepD (a : SArena) : OpD → Option SArena
  | .relay i ms => if i < a.n ∧ WF ms = true then some (sappend a i ms) else none
  | .expire i => if i < a.n then some (sexpire true a i).1 else none
  | .drop i => if i < a.n then some (sdropInput a i) else none
  | .complete op => some (scompleteSlot op a).2
  | .prune => some (sclear a)

open DPL.ArenaCurrent in
/-- The same operation at 0d267ec5d787, where the device picked consumeAll or
consumeExisting. -/
def OpD.old : OpD → OpC
  | .relay i ms => .relay i ms
  | .expire i => .expire i
  | .drop i => .drop i
  | .complete op => if op = .consume ∨ op = .discard then .consumeAll else .consumeExisting
  | .prune => .prune

open DPL.ArenaCurrent in
theorem stepD_eq (a : CostFix2.SArena) (o : OpD) : stepD a o = stepC a o.old := by
  cases o with
  | complete op => cases op <;> rfl
  | _ => rfl

open DPL.ArenaCurrent in
theorem runD_eq : ∀ (os : List OpD) (a : CostFix2.SArena),
    os.foldlM stepD a = (os.map OpD.old).foldlM stepC a
  | [], _ => rfl
  | o :: os, a => by
    simp only [List.foldlM, List.map, stepD_eq]
    cases stepC a o.old with
    | none => rfl
    | some b => exact runD_eq os b

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
/-- **The arena invariant on `dev` since #16342**: any sequence of relays, expiries, drops,
completions through `completeSlot` and prunes keeps `SInv`. -/
theorem current_arena_inv_D (os : List OpD) (n : Nat) (b : SArena)
    (hrun : os.foldlM stepD (sfresh n) = some b) : SInv b :=
  current_arena_inv (os.map OpD.old) n b (by rw [← runD_eq]; exact hrun)

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
theorem current_lookups_total_D (os : List OpD) (n : Nat) (b : SArena)
    (hrun : os.foldlM stepD (sfresh n) = some b) {i p : Nat} (hi : i < b.n)
    (hp : p < nparts (cellView b.base i)) :
    (∃ sp si, getHeader (cellView b.base i) p = .ok (.hdr sp si)) ∧
    ∃ m, getPayload (cellView b.base i) p = .ok m :=
  current_lookups_total (os.map OpD.old) n b (by rw [← runD_eq]; exact hrun) hi hp

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
theorem current_dangling_never_null_D (os : List OpD) (n : Nat) (b : SArena)
    (hrun : os.foldlM stepD (sfresh n) = some b) {i : Nat} (hi : i < b.n) :
    danglingHead (cellView b.base i) = .absent ∨ danglingHead (cellView b.base i) = .present :=
  current_dangling_never_null (os.map OpD.old) n b (by rw [← runD_eq]; exact hrun) hi

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
/-- The cost theorems (`current_moves_le` …) start from the arena `consumeAll` leaves
behind; on `dev` that is what `completeSlot` leaves for Consume and Discard. -/
theorem scompleteSlot_consume {op : DPL.Op} (h : op = .consume ∨ op = .discard) (a : SArena) :
    scompleteSlot op a = sconsumeAll a := by
  rcases h with rfl | rfl <;> rfl

end DPL.Current
