import DplLean.Cost
import DplLean.Fold
import DplLean.RateLimit

/-!
# Cost semantics: the F1 skip, consumeExisting, offerResources; model tables

Cost model and the SlotArena theorems: `Cost.lean`. This file covers areas 2-4 of the
arenacost brief and the tables the micro-benchmark is compared with.

* **F1 skip** (ktf's stack c91efaa3b49a, from 5bc8eea4d6ea "DPL: run the process
  callbacks of a reentrant processor on several streams"; before = 5e13552f769a):
  `getReadyToProcess` gains `if (mTimesliceIndex.isPicked(slot)) continue;`
  (DataRelayer.cxx:792-797) after the dirty test, `hasDirtySlots` tests
  `isDirty && !isPicked` (:732). `getReadyC` / `getReadyFixC`: one pass over the slots
  in both (`scanned = nSlots`, `getReady_counts`, `getReadyFix_counts`), at most
  `nSlots·nIn` inputs visited by the policy callbacks (same theorems), one `mMutex`
  (:742). The fix adds one flag test per dirty slot (`steps`) and never evaluates more
  policies (the visited bound is the same); with no picked slot at the start of the pass (every
  non-reentrant processor, `Invariants.InvM`) its result and its other counts are those
  of the old pass (`getReadyFix_eq`). `hasDirtyC`: one pass with early exit
  (`hasDirty_scanned_le`) in both.
* **consumeExisting** (4ba89c85b794 "DPL: keep every payload when consuming existing
  inputs", DataRelayer.cxx:991-999 on top of 4d9629c314bc; merged unchanged as
  d3a409de2754, same lines at remote/dev 6d11296827de; #16330, merged as 0d267ec5d787,
  keeps the same loop over the arena's cell, 0d267ec5d787 DataRelayer.cxx:911-925, pushing
  into the caller's arena with `prepareAppend`/`push_back`/`finish` instead of a vector:
  so `cePartFix` was the code up to #16340 and `cePartOld` before it): per part the header is
  copied (`CreateMessage` + `Copy`, :993-994) and the payloads moved; every
  `DataModelViews` accessor walks the cell from its start (`count_parts` in the loop
  condition, `get_header{pi}`, `get_payload{pi, ppi}`, `get_num_payloads{pi}` in the inner
  loop condition). `ceFix_moves`: the fix moves exactly the messages of the cell (O(total
  payloads)); `ce_same_width1`: with one payload per part its moves, copies and
  allocations equal the old ones, and its header visits are `n(n+1)` more;
  `ce_visited_quadratic`: header visits are ≥ n(n+1) in both: **not** O(payloads) but
  O(parts²) per cell, already before the fix.
* **consumeExisting since #16340** ("DPL: walk the parts of a message span once", merged
  2026-12-17; `ViewWalk`): the loop is `for (auto part : cell | walk_parts{})`, one header read
  per part (`cePartWalk`, `ceCellWalk`). `ceWalk_linear`: the cell's messages moved and `n`
  header reads for `n` parts; `ceWalk_vs_fix`: the same moves, copies and allocations as
  `cePartFix`, header reads `n` instead of at least `n(n+1)` (counts only; no time was measured
  for this path).
* **offerResources** before/after #16324 (`RateLimit.lean`): `offerC`; the loop scans at
  most `devices` entries and sends at most `devices` offers (`offer_bounds`), before and after; the patch adds exactly one budget recompute
  (`steps` 1 → 2) and, on a consistent state, nothing else (`offer_after_eq`).
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace DPL.Cost

open DPL DPL.Relayer

/-! ## F1: getReadyToProcess and hasDirtySlots -/

/-- One iteration of the `getReadyToProcess` loop before the fix: the slot is scanned;
if dirty, the completion policy callback runs over the slot's `nIn` inputs. -/
def visitC (r : Relayer) (p : Pass × Cost) (k : Nat) : Pass × Cost :=
  (r.visit p.1 k, p.2 + { scanned := 1, visited := if (p.1.slots k).dirty then r.nIn else 0 })

/-- The F1 fix: a picked slot is skipped (c91efaa3b49a DataRelayer.cxx:792-797). -/
def visitFix (r : Relayer) (st : Pass) (k : Nat) : Pass :=
  if (st.slots k).picked then st else r.visit st k

def visitFixC (r : Relayer) (p : Pass × Cost) (k : Nat) : Pass × Cost :=
  (visitFix r p.1 k, p.2 + ({ scanned := 1, steps := if (p.1.slots k).dirty then 1 else 0, visited := if (p.1.slots k).dirty then (if (p.1.slots k).picked then 0 else r.nIn) else 0 } : Cost))

def getReadyC (r : Relayer) : (Relayer × List Action) × Cost :=
  let p := ((List.range r.nSlots).reverse).foldl (visitC r) (⟨r.slots, [], r.nextTs⟩, { mutex := 1 })
  (({ r with slots := p.1.slots, nextTs := p.1.next }, sortByTs p.1.acts), p.2)

def getReadyFix (r : Relayer) : Relayer × List Action :=
  let st := ((List.range r.nSlots).reverse).foldl (visitFix r) ⟨r.slots, [], r.nextTs⟩
  ({ r with slots := st.slots, nextTs := st.next }, sortByTs st.acts)

def getReadyFixC (r : Relayer) : (Relayer × List Action) × Cost :=
  let p := ((List.range r.nSlots).reverse).foldl (visitFixC r) (⟨r.slots, [], r.nextTs⟩, { mutex := 1 })
  (({ r with slots := p.1.slots, nextTs := p.1.next }, sortByTs p.1.acts), p.2)

theorem foldC_fst {α : Type} (f : α → Nat → α) (g : α × Cost → Nat → Cost)
    : ∀ (l : List Nat) (a : α) (c : Cost),
    (l.foldl (fun p k => (f p.1 k, g p k)) (a, c)).1 = l.foldl f a
  | [], _, _ => rfl
  | k :: t, a, c => foldC_fst f g t (f a k) (g (a, c) k)

theorem fold_visitC_fst (r : Relayer) : ∀ (l : List Nat) (st : Pass) (c : Cost),
    (l.foldl (visitC r) (st, c)).1 = l.foldl r.visit st
  | [], _, _ => rfl
  | _ :: t, _, _ => fold_visitC_fst r t _ _

theorem fold_visitFixC_fst (r : Relayer) : ∀ (l : List Nat) (st : Pass) (c : Cost),
    (l.foldl (visitFixC r) (st, c)).1 = l.foldl (visitFix r) st
  | [], _, _ => rfl
  | _ :: t, _, _ => fold_visitFixC_fst r t _ _

theorem getReadyC_result (r : Relayer) : (getReadyC r).1 = r.getReady := by
  unfold getReadyC getReady; dsimp only; rw [fold_visitC_fst]

theorem getReadyFixC_result (r : Relayer) : (getReadyFixC r).1 = getReadyFix r := by
  unfold getReadyFixC getReadyFix; dsimp only; rw [fold_visitFixC_fst]

/-- Counts of a fold of an instrumented step that scans one slot per element and visits
at most `b` per element. -/
theorem foldC_counts {α : Type} (step : α × Cost → Nat → α × Cost) (b : Nat)
    (hs : ∀ p k, (step p k).2.scanned = p.2.scanned + 1)
    (hv : ∀ p k, (step p k).2.visited ≤ p.2.visited + b)
    (hm : ∀ p k, (step p k).2.mutex = p.2.mutex) :
    ∀ (l : List Nat) (p : α × Cost),
    (l.foldl step p).2.scanned = p.2.scanned + l.length ∧
    (l.foldl step p).2.visited ≤ p.2.visited + l.length * b ∧
    (l.foldl step p).2.mutex = p.2.mutex
  | [], p => by simp
  | k :: t, p => by
    obtain ⟨h1, h2, h3⟩ := foldC_counts step b hs hv hm t (step p k)
    simp only [List.foldl_cons, List.length_cons]
    have := hs p k; have := hv p k; have := hm p k
    refine ⟨by omega, ?_, by omega⟩
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- **Before the fix: one pass.** Every slot is scanned once, the policy callbacks visit
at most `nSlots·nIn` inputs, one mutex acquisition. -/
theorem getReady_counts (r : Relayer) :
    (getReadyC r).2.scanned = r.nSlots ∧ (getReadyC r).2.visited ≤ r.nSlots * r.nIn ∧
    (getReadyC r).2.mutex = 1 := by
  obtain ⟨h1, h2, h3⟩ := foldC_counts (visitC r) r.nIn (fun p k => by simp [visitC])
    (fun p k => by simp only [visitC, Cost.add_visited]; (try split) <;> omega)
    (fun p k => by simp [visitC]) ((List.range r.nSlots).reverse) (⟨r.slots, [], r.nextTs⟩, { mutex := 1 })
  simp only [List.length_reverse, List.length_range] at h1 h2 h3
  unfold getReadyC
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

theorem fold_steps (r : Relayer) : ∀ (l : List Nat) (p : Pass × Cost),
    (l.foldl (visitFixC r) p).2.steps ≤ p.2.steps + l.length
  | [], p => by simp
  | k :: t, p => by
    have := fold_steps r t (visitFixC r p k)
    have hk : (visitFixC r p k).2.steps ≤ p.2.steps + 1 := by
      simp only [visitFixC, Cost.add_steps]; (try split) <;> omega
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- **After the fix: still one pass**, the same bounds, plus at most one flag test per
slot. -/
theorem getReadyFix_counts (r : Relayer) :
    (getReadyFixC r).2.scanned = r.nSlots ∧ (getReadyFixC r).2.visited ≤ r.nSlots * r.nIn ∧
    (getReadyFixC r).2.mutex = 1 ∧ (getReadyFixC r).2.steps ≤ r.nSlots := by
  obtain ⟨h1, h2, h3⟩ := foldC_counts (visitFixC r) r.nIn (fun p k => by simp [visitFixC])
    (fun p k => by simp only [visitFixC, Cost.add_visited]; (repeat' split) <;> omega)
    (fun p k => by simp [visitFixC]) ((List.range r.nSlots).reverse) (⟨r.slots, [], r.nextTs⟩, { mutex := 1 })
  have h4 := fold_steps r ((List.range r.nSlots).reverse) (⟨r.slots, [], r.nextTs⟩, { mutex := 1 })
  simp only [List.length_reverse, List.length_range] at h1 h2 h3 h4
  unfold getReadyFixC
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

/-- A visit of slot `k` leaves another slot's picked flag false if it was false. -/
theorem visit_unpicked (r : Relayer) (st : Pass) {k j : Nat} (hjk : j ≠ k)
    (h : (st.slots j).picked = false) : ((r.visit st k).slots j).picked = false := by
  unfold visit; split
  · cases hp : ((visitOp st k _ _).slots j).picked
    · rfl
    · rcases visitOp_picked_new st k _ _ j hp with h' | ⟨h', _⟩
      · rw [h] at h'; cases h'
      · exact absurd h' hjk
  · exact h

theorem fold_fix_eq (r : Relayer) : ∀ (l : List Nat) (st : Pass), l.Nodup →
    (∀ j ∈ l, (st.slots j).picked = false) → l.foldl (visitFix r) st = l.foldl r.visit st
  | [], _, _, _ => rfl
  | k :: t, st, hnd, hp => by
    simp only [List.foldl_cons]
    have hk : visitFix r st k = r.visit st k := by
      simp [visitFix, hp k (by simp)]
    rw [hk]
    have hnd' := List.nodup_cons.mp hnd
    exact fold_fix_eq r t _ hnd'.2 (fun j hj => visit_unpicked r st (fun e => hnd'.1 (e ▸ hj)) (hp j (by simp [hj])))

/-- **No picked slot at the start of the pass** (every non-reentrant processor: the
dispatch mutex is held from the pick to `completeSlot`): the fixed pass is the old pass. -/
theorem getReadyFix_eq (r : Relayer) (h : ∀ j, (r.slots j).picked = false) :
    getReadyFix r = r.getReady := by
  unfold getReadyFix getReady; dsimp only
  rw [fold_fix_eq r _ _ ((List.reverse_perm _).nodup_iff.mpr List.nodup_range) (fun j _ => h j)]

/-- `hasDirtySlots`: scan the slots until the predicate holds (`return true`). Before:
`isDirty` (5e13552f769a DataRelayer.cxx:731); after: `isDirty && !isPicked`
(c91efaa3b49a :732). -/
def hasDirtyC (pred : Nat → Bool) : List Nat → Bool × Cost
  | [] => (false, {})
  | k :: t => if pred k then (true, { scanned := 1 }) else ((hasDirtyC pred t).1, (hasDirtyC pred t).2 + { scanned := 1 })

theorem hasDirtyC_result (pred : Nat → Bool) : ∀ l, (hasDirtyC pred l).1 = l.any pred
  | [] => rfl
  | k :: t => by
    simp only [hasDirtyC, List.any_cons]
    cases h : pred k <;> simp [hasDirtyC_result pred t]

theorem hasDirtyC_scanned (pred : Nat → Bool) : ∀ l, (hasDirtyC pred l).2.scanned ≤ l.length
  | [] => Nat.le_refl _
  | k :: t => by
    simp only [hasDirtyC]; have := hasDirtyC_scanned pred t
    split <;> simp <;> omega

/-- **hasDirtySlots: one pass** (with early exit) before and after; the fix can make
it scan further (a picked dirty slot no longer ends the scan), never past `nSlots`. -/
theorem hasDirty_scanned_le (r : Relayer) :
    (hasDirtyC (fun k => (r.slots k).dirty) (List.range r.nSlots)).2.scanned ≤ r.nSlots ∧
    (hasDirtyC (fun k => (r.slots k).dirty && !(r.slots k).picked) (List.range r.nSlots)).2.scanned ≤ r.nSlots := by
  have h1 := hasDirtyC_scanned (fun k => (r.slots k).dirty) (List.range r.nSlots)
  have h2 := hasDirtyC_scanned (fun k => (r.slots k).dirty && !(r.slots k).picked) (List.range r.nSlots)
  simp only [List.length_range] at h1 h2
  exact ⟨h1, h2⟩

/-! ## consumeExistingInputsForTimeslice: before and after the payload fix -/

/-- The group widths of a cell (`width sp si` payloads after each header). -/
def widths : List DPL.Arena.Msg → List Nat
  | [] => []
  | .hdr sp si :: rest => DPL.Arena.width sp si :: widths (rest.drop (DPL.Arena.width sp si))
  | _ :: _ => []
termination_by l => l.length
decreasing_by simp_wf; omega

theorem widths_nparts : ∀ r : List DPL.Arena.Msg, (widths r).length = DPL.Arena.nparts r
  | [] => by simp [widths, DPL.Arena.nparts]
  | .hdr sp si :: rest => by
    rw [widths, DPL.Arena.nparts, List.length_cons, widths_nparts]
  | .pay _ :: _ => by simp [widths, DPL.Arena.nparts]
  | .null :: _ => by simp [widths, DPL.Arena.nparts]
termination_by r => r.length
decreasing_by all_goals simp_wf; omega

/-- On a `WF` cell the message count is parts + payloads. -/
theorem widths_length : ∀ r : List DPL.Arena.Msg, DPL.Arena.WF r = true →
    r.length = (widths r).length + (widths r).sum
  | [] => by simp [widths]
  | .hdr sp si :: rest => by
    intro hw
    simp only [DPL.Arena.WF, Bool.and_eq_true, decide_eq_true_eq] at hw
    have ih := widths_length (rest.drop (DPL.Arena.width sp si)) hw.2
    rw [List.length_drop] at ih
    rw [widths]; simp only [List.length_cons, List.sum_cons]
    omega
  | .pay _ :: _ => by simp [DPL.Arena.WF]
  | .null :: _ => by simp [DPL.Arena.WF]
termination_by r => r.length
decreasing_by simp_wf; omega

/-- Per part `pi` (0-based) of width `w`, before the fix (4d9629c314bc:992-996):
`get_header{pi}` walks `pi+1` headers, `CreateMessage` + `Copy`, the header and
payload 0 are moved into the output (`get_payload{pi, 0}` walks `pi+1` headers). -/
def cePartOld (pi _w : Nat) : Cost := { alloc := 1, copies := 1, moves := 2, visited := 2 * (pi + 1) }

/-- After the fix (4ba89c85b794 :996-998): the inner loop condition
`get_num_payloads{pi}` is evaluated `w+1` times, `get_payload{pi, ppi}` `w` times, each a
walk of `pi+1` headers; `w` payloads moved. -/
def cePartFix (pi w : Nat) : Cost :=
  { alloc := 1, copies := 1, moves := 1 + w, visited := (pi + 1) * (2 * w + 2) }

def sumParts (f : Nat → Nat → Cost) : List Nat → Nat → Cost
  | [], _ => {}
  | w :: t, i => f i w + sumParts f t (i + 1)

/-- One input's cell of `n` parts: the outer loop condition `count_parts` (a walk of the
`n` headers) is evaluated `n+1` times (:991), then the parts. -/
def ceCell (f : Nat → Nat → Cost) (ws : List Nat) : Cost :=
  { visited := (ws.length + 1) * ws.length } + sumParts f ws 0

theorem sumParts_moves_fix : ∀ (ws : List Nat) (i : Nat),
    (sumParts cePartFix ws i).moves = ws.length + ws.sum
  | [], _ => rfl
  | w :: t, i => by
    simp only [sumParts, Cost.add_moves, cePartFix, List.length_cons, List.sum_cons]
    rw [sumParts_moves_fix t]; omega

/-- **The fix is O(total payloads) in moves**: exactly the messages of the cell. -/
theorem ceFix_moves (r : List DPL.Arena.Msg) (h : DPL.Arena.WF r = true) :
    (ceCell cePartFix (widths r)).moves = r.length := by
  simp [ceCell, sumParts_moves_fix, widths_length r h]

theorem sumParts_same : ∀ (ws : List Nat) (i : Nat), (∀ w ∈ ws, w = 1) →
    (sumParts cePartFix ws i).moves = (sumParts cePartOld ws i).moves ∧
    (sumParts cePartFix ws i).copies = (sumParts cePartOld ws i).copies ∧
    (sumParts cePartFix ws i).alloc = (sumParts cePartOld ws i).alloc ∧
    (sumParts cePartFix ws i).visited = 2 * (sumParts cePartOld ws i).visited
  | [], _, _ => by simp [sumParts]
  | w :: t, i, h => by
    have hw : w = 1 := h w (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := sumParts_same t (i + 1) (fun x hx => h x (by simp [hx]))
    subst hw
    simp only [sumParts, Cost.add_moves, Cost.add_copies, Cost.add_alloc, Cost.add_visited,
      cePartFix, cePartOld]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [h4, Nat.mul_add]; simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul]; omega

/-- **One payload per part: the fix costs the same** moves, copies and allocations as
before; its header walks double in the per-part term (`2·Σ(pi+1)` more, i.e. `n(n+1)`
more for `n` parts). -/
theorem ce_same_width1 (ws : List Nat) (h : ∀ w ∈ ws, w = 1) :
    (ceCell cePartFix ws).moves = (ceCell cePartOld ws).moves ∧
    (ceCell cePartFix ws).copies = (ceCell cePartOld ws).copies ∧
    (ceCell cePartFix ws).alloc = (ceCell cePartOld ws).alloc ∧
    (ceCell cePartFix ws).visited = (ceCell cePartOld ws).visited + (sumParts cePartOld ws 0).visited := by
  obtain ⟨h1, h2, h3, h4⟩ := sumParts_same ws 0 h
  simp only [ceCell, Cost.add_moves, Cost.add_copies, Cost.add_alloc, Cost.add_visited]
  omega

/-- **Header walks are quadratic in the parts of a cell**, before and after the fix
(the `count_parts` in the loop condition alone visits `n(n+1)` headers). -/
theorem ce_visited_quadratic (f : Nat → Nat → Cost) (ws : List Nat) :
    (ws.length + 1) * ws.length ≤ (ceCell f ws).visited := by
  simp [ceCell]

/-! ## consumeExistingInputsForTimeslice since #16340: one walk of the cell -/

/-- Per part, since #16340 (`for (auto part : cell | walk_parts{})`, DataRelayer.cxx:960-968 of
its post-image): `walk_parts` reads the part's header once (`iterator::at`), then
`CreateMessage` + `Copy` of the header and its `nPayloads` payloads moved, indexed from
`payloadIdx` without a walk. The end test compares with the cell's size, no header read. -/
def cePartWalk (_pi w : Nat) : Cost := { alloc := 1, copies := 1, moves := 1 + w, visited := 1 }

/-- One input's cell since #16340: the parts, nothing else. -/
def ceCellWalk (ws : List Nat) : Cost := sumParts cePartWalk ws 0

theorem sumParts_walk : ∀ (ws : List Nat) (i : Nat),
    (sumParts cePartWalk ws i).moves = ws.length + ws.sum ∧
    (sumParts cePartWalk ws i).copies = ws.length ∧
    (sumParts cePartWalk ws i).alloc = ws.length ∧
    (sumParts cePartWalk ws i).visited = ws.length
  | [], _ => by simp [sumParts]
  | w :: t, i => by
    obtain ⟨h1, h2, h3, h4⟩ := sumParts_walk t (i + 1)
    simp only [sumParts, Cost.add_moves, Cost.add_copies, Cost.add_alloc, Cost.add_visited,
      cePartWalk, List.length_cons, List.sum_cons]
    omega

theorem sumParts_fix_ca : ∀ (ws : List Nat) (i : Nat),
    (sumParts cePartFix ws i).copies = ws.length ∧ (sumParts cePartFix ws i).alloc = ws.length
  | [], _ => by simp [sumParts]
  | w :: t, i => by
    obtain ⟨h1, h2⟩ := sumParts_fix_ca t (i + 1)
    simp only [sumParts, Cost.add_copies, Cost.add_alloc, cePartFix, List.length_cons]
    omega

/-- **Since #16340, linear**: on a well-formed cell the walk moves exactly its messages, as
before, and reads one header per part (`ViewWalk.walk_reads`: at most half the messages). -/
theorem ceWalk_linear (r : List DPL.Arena.Msg) (h : DPL.Arena.WF r = true) :
    (ceCellWalk (widths r)).moves = r.length ∧
    (ceCellWalk (widths r)).visited = DPL.Arena.nparts r := by
  obtain ⟨h1, -, -, h4⟩ := sumParts_walk (widths r) 0
  refine ⟨?_, ?_⟩
  · rw [ceCellWalk, h1, ← widths_length r h]
  · rw [ceCellWalk, h4, widths_nparts]

/-- **Only the header reads change**: moves, copies and allocations are those of the indexed
loop it replaces (`cePartFix`), for any widths; the header reads go from at least
`n (n + 1)` (`ce_visited_quadratic`) to `n`. -/
theorem ceWalk_vs_fix (ws : List Nat) :
    (ceCellWalk ws).moves = (ceCell cePartFix ws).moves ∧
    (ceCellWalk ws).copies = (ceCell cePartFix ws).copies ∧
    (ceCellWalk ws).alloc = (ceCell cePartFix ws).alloc ∧
    (ceCellWalk ws).visited = ws.length ∧
    (ws.length + 1) * ws.length ≤ (ceCell cePartFix ws).visited := by
  obtain ⟨h1, h2, h3, h4⟩ := sumParts_walk ws 0
  obtain ⟨g2, g3⟩ := sumParts_fix_ca ws 0
  have gm := sumParts_moves_fix ws 0
  refine ⟨?_, ?_, ?_, ?_, ce_visited_quadratic cePartFix ws⟩
  · simp only [ceCellWalk, ceCell, Cost.add_moves, h1, gm]; omega
  · simp only [ceCellWalk, ceCell, Cost.add_copies, h2, g2]; omega
  · simp only [ceCellWalk, ceCell, Cost.add_alloc, h3, g3]; omega
  · rw [ceCellWalk, h4]

/-! ## offerResources, before and after #16324 -/

namespace RLC
open DPL.RL

/-- The loop with a count of the iterations that run (`break` ends it: later ones are
not executed; in the model they are no-ops). -/
def runLoopC (v : Version) (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap) : Loop × Nat :=
  (List.range devs.length).foldl
    (fun p di => (loopBody sp devs st.lastDeviceOffered p.1 di, p.2 + if p.1.stopped then 0 else 1))
    (loopInit v sp st m, 0)

/-- `offerResources` (ArrowSupport.cxx) with its cost: the loop iterations (`scanned`),
the offers queued (`queueMessage`, `offers`), the budget recomputes (`steps`: the
end-of-function one in both versions, plus the first statement after #16324). -/
def offerC (v : Version) (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap) :
    (ResourceState × List (Nat × Int)) × Cost :=
  (offerResources v sp devs st m,
   { scanned := (runLoopC v sp devs st m).2,
     offers := (runLoop v sp devs st m).offers.length,
     steps := match v with | .before => 1 | .after => 2 })

theorem offerC_result (v : Version) (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap) :
    (offerC v sp devs st m).1 = offerResources v sp devs st m := rfl

theorem loopC_counts (sp : ResourceSpec) (devs : List DevInfo) (ldo : Nat) :
    ∀ (l : List Nat) (p : Loop × Nat),
    (l.foldl (fun p di => (loopBody sp devs ldo p.1 di, p.2 + if p.1.stopped then 0 else 1)) p).2 ≤ p.2 + l.length ∧
    (l.foldl (fun p di => (loopBody sp devs ldo p.1 di, p.2 + if p.1.stopped then 0 else 1)) p).1.offers.length ≤
      p.1.offers.length + l.length
  | [], p => by simp
  | di :: t, p => by
    have ih := loopC_counts sp devs ldo t (loopBody sp devs ldo p.1 di, p.2 + if p.1.stopped then 0 else 1)
    have hb : (loopBody sp devs ldo p.1 di).offers.length ≤ p.1.offers.length + 1 := by
      unfold loopBody
      split
      · omega
      · split
        · simp
        · split
          · omega
          · split <;> simp
    dsimp only at ih
    have h1 : (if p.1.stopped = true then 0 else 1) ≤ 1 := by split <;> omega
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem runLoopC_fst (v : Version) (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap) :
    (runLoopC v sp devs st m).1 = runLoop v sp devs st m := by
  unfold runLoopC runLoop
  exact foldC_fst' _ _ _ _ _
where
  foldC_fst' {α : Type} (f : α → Nat → α) (g : α × Nat → Nat → Nat) :
      ∀ (l : List Nat) (a : α) (c : Nat), (l.foldl (fun p k => (f p.1 k, g p k)) (a, c)).1 = l.foldl f a
    | [], _, _ => rfl
    | k :: t, a, c => foldC_fst' f g t (f a k) (g (a, c) k)

/-- **O(devices) per call, before and after**: at most one loop iteration and one offer
per device. -/
theorem offer_bounds (v : Version) (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap) :
    (offerC v sp devs st m).2.scanned ≤ devs.length ∧ (offerC v sp devs st m).2.offers ≤ devs.length := by
  have h := loopC_counts sp devs st.lastDeviceOffered (List.range devs.length) (loopInit v sp st m, 0)
  have e := runLoopC_fst v sp devs st m
  simp only [List.length_range] at h
  simp only [offerC]
  unfold runLoopC at e ⊢
  rw [← e]
  simp [loopInit] at h ⊢; omega

/-- **The patch adds O(1)**: on a consistent state (every call leaves one,
`consistent_after_call`) the two versions run the same loop and differ by one budget
recompute. -/
theorem offer_after_eq (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap)
    (h : Consistent sp st m) :
    (offerC .after sp devs st m).2 = (offerC .before sp devs st m).2 + { steps := 1 } := by
  have hs : startAvail .before sp st m = startAvail .after sp st m := by simp [startAvail]; exact h
  have hl : loopInit .before sp st m = loopInit .after sp st m := by simp only [loopInit, hs]
  simp only [offerC, runLoopC, runLoop, hl]
  apply Cost.ext' <;> simp

end RLC

/-! ## Model tables (compare with the micro-benchmark) -/

def reverseOrder (K P : Nat) : List (Nat × List DPL.Arena.Msg) :=
  ((List.range K).reverse).flatMap fun i => (List.range P).map fun p => (i, part p)

def inOrder (K P : Nat) : List (Nat × List DPL.Arena.Msg) :=
  (List.range K).flatMap fun i => (List.range P).map fun p => (i, part p)

/-- (moves, allocations) of one timeslice: new arena, old cache. -/
def table (t : List (Nat × List DPL.Arena.Msg)) (n : Nat) : (Nat × Nat) × (Nat × Nat) :=
  (((runNew n t).2.moves, (runNew n t).2.alloc), ((runOld t).2.moves, (runOld t).2.alloc))

-- K = 16 inputs, 1 part: the in-order quadratic term (16·17 = 272 vs 48).
#guard table (inOrder 16 1) 16 = ((272, 16), (48, 32))
#guard table (reverseOrder 16 1) 16 = ((272, 16), (48, 32))
-- K = 4, P = 16: interleaved relocates 4·16·15 = 960 messages.
#guard (table (interleaved 4 16) 4).1.1 ≥ 960 + 4 * 16 * 2
#guard (table (interleaved 4 16) 4).2.1 ≤ 6 * 4 * 16
-- in order with P parts: no relocation, one exact reserve per input, then doubling.
#guard (table (inOrder 4 16) 4).1.1 < (table (interleaved 4 16) 4).1.1

end DPL.Cost
