import DplLean.CostFix1
import DplLean.CostFix2

/-!
# The SlotArena on O2 `dev`: #16330 with both performance fixes

O2 #16330 ("DPL: store relayed messages in a SlotArena") is merged as 0d267ec5d787, the
same diff as the analysed d103d53f27f5, which folds the two fixes into the PR:

* **arenafix1** (`CostFix1`): `SlotArena::grow(messages, n)` (SlotArena.cxx:97-102)
  reserves `max(size + n, 2·capacity)`; it is used by the cold paths only
  (`prepareAppend`'s relocation, SlotArena.cxx:88, and `AppendRef::reserve`, SlotArena.h:62).
  And `consumeAllInputsForTimeslice` leaves a fresh arena behind with
  `messages.reserve(consumed.arenaSize())` (DataRelayer.cxx:895-897): the **capacity hint**.
* **arenafix2** (`CostFix2`): per-cell capacity and geometric slack. `appendToInput`
  (SlotArena.cxx:45-76), the relay hot path (`arena.appendToInput(input, span)`,
  DataRelayer.cxx:548), is exactly `CostFix2.sappend`; `prepareAppend` (SlotArena.cxx:78-95)
  plus `AppendRef::finish` (SlotArena.h:64, `capacity = count`) is `CostFix2.scold`.

So the arena on `dev` is `CostFix2.SArena` with the operations of `CostFix2`, and the cost
of a timeslice is `CostFix2.sappendC` run from the arena `consumeAll` leaves behind, whose
buffer capacity is the size of the arena just handed out (`consumeAllHintC`). The layout
`CostFix1.appendCostF` describes (d02b8fc3be05's relocation with `grow`) is historical:
the merged hot path never calls `grow`.

What this file proves, for the merged code:

* **The invariant** (`runC_inv`): from a fresh slot, any sequence of relayer operations
  (relay, expire, drop, consumeAll, prune, consumeExisting) keeps `CostFix2.SInv`, so
  every lookup of a part a cell holds succeeds (`runC_lookups_total`) and the
  dangling-input check never sees a null first message (`runC_dangling_never_null`).
  `consumeExisting` moves every payload out in place (`Arena.kCurrent`, DataRelayer.cxx
  :911-925, the payload loop :920-922) and hands the caller an arena built with `prepareAppend`/`finish`
  (`sconsumeExistingCopy_inv`).
* **The stale-span assert is fixed** (`sexpire_ok`): `processDanglingInputs` re-reads the
  cell after the append (`freshPart`, DataRelayer.cxx:258-261), and the assert passes.
* **The cost** (composition of the two fixes): `fix2_moves_le` holds for any starting
  capacity; the hint only chooses it. So from the arena `consumeAll` leaves, any timeslice
  of `N` messages costs at most `17·N` moves in any arrival order (`current_moves_le`).
  The layout does not depend on the capacity (`sfold_eq`), so a timeslice whose arena
  ends no larger than the start capacity allocates nothing (`sfit_run`), and in steady
  state (the slot's next timeslice ends no larger than the one handed out) relaying makes
  **0 allocations** (`current_steady`); the whole cycle (hand out with the hint, relay)
  costs the 2 allocations of the consume, whatever `K` and `P` (`current_timeslice_steady`).

Not covered: the cost of the cold paths (`prepareAppend`: expiration, consumeExisting's
copy), which are not per-message hot paths.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace DPL.ArenaCurrent

open DPL.Arena DPL.Cost DPL.CostFix2

/-! ## consumeExisting on the arena with capacities -/

/-- Overwrite cell `i`'s range in place (`Arena.rewrite` on the arena without capacities):
moving payloads out of `arena.cell(arg)`. -/
def srewrite (a : SArena) (i : Nat) (f : List Msg → List Msg) : SArena :=
  { a with buf := (rewrite a.base i f).buf }

theorem srewrite_base (a : SArena) (i : Nat) (f : List Msg → List Msg) :
    (srewrite a i f).base = rewrite a.base i f := rfl

theorem srewrite_spec {a : SArena} (h : SInv a) {i : Nat} (hi : i < a.n) {f : List Msg → List Msg}
    (hf : ∀ r, WF r = true → WF (f r) = true ∧ (f r).length = r.length) :
    SInv (srewrite a i f) ∧ cellView (srewrite a i f).base i = f (cellView a.base i) := by
  have hc := rewrite_spec h.base (i := i) (by simpa using hi) hf
  rw [← srewrite_base] at hc
  exact ⟨⟨fun k hk => (hc.1.1 k hk).2, h.2⟩, hc.2⟩

theorem srewrite_n (a : SArena) (i : Nat) (f : List Msg → List Msg) : (srewrite a i f).n = a.n := rfl

/-- `consumeExistingInputsForTimeslice` on the slot's own arena: every payload of every
input is moved out (`Arena.kCurrent` = `kFix`), headers stay. -/
def sconsumeExisting (a : SArena) : SArena :=
  (List.range a.n).foldl (fun b i => srewrite b i (moveOut kCurrent)) a

theorem foldl_srewrite_inv : ∀ (is : List Nat) (b : SArena) (n : Nat),
    SInv b → b.n = n → (∀ i ∈ is, i < n) →
    SInv (is.foldl (fun b i => srewrite b i (moveOut kCurrent)) b) ∧
      (is.foldl (fun b i => srewrite b i (moveOut kCurrent)) b).n = n
  | [], b, n, h, hn, _ => ⟨h, hn⟩
  | i :: is, b, n, h, hn, hall => by
    simp only [List.foldl_cons]
    have hi : i < b.n := by rw [hn]; exact hall i (by simp)
    exact foldl_srewrite_inv is _ n (srewrite_spec h hi (moveOut_spec kCurrent)).1 hn
      (fun j hj => hall j (by simp [hj]))

theorem sconsumeExisting_inv {a : SArena} (h : SInv a) : SInv (sconsumeExisting a) :=
  (foldl_srewrite_inv _ a a.n h rfl (fun i hi => by simpa using hi)).1

theorem sappend_n (a : SArena) (i : Nat) (ms : List Msg) : (sappend a i ms).n = a.n := by
  unfold sappend; dsimp only
  split <;> (try split) <;> (try split) <;> rfl

theorem sprepare_n (a : SArena) (i : Nat) : (sprepare a i).n = a.n := by
  unfold sprepare
  split <;> (try split) <;> rfl

theorem scold_n (a : SArena) (i : Nat) (ms : List Msg) : (scold a i ms).n = a.n := by
  unfold scold; rw [sappend_n, sprepare_n]

/-- The arena `consumeExistingInputsForTimeslice` returns: `SlotArena copied(n)`, then per
input `prepareAppend`, a copy of each header and the moved payloads (`copyFixed`, the
span itself on whole groups, `ArenaNull.copyFixed_eq`), `finish`. -/
def sconsumeExistingCopy (a : SArena) : SArena :=
  (List.range a.n).foldl (fun b i => scold b i (cellView a.base i)) (sfresh a.n)

theorem foldl_scold_inv (a : SArena) (ha : SInv a) : ∀ (is : List Nat) (b : SArena),
    SInv b → b.n = a.n → (∀ i ∈ is, i < a.n) →
    SInv (is.foldl (fun b i => scold b i (cellView a.base i)) b) ∧
      (is.foldl (fun b i => scold b i (cellView a.base i)) b).n = a.n
  | [], b, h, hn, _ => ⟨h, hn⟩
  | i :: is, b, h, hn, hall => by
    simp only [List.foldl_cons]
    have hia : i < a.n := hall i (by simp)
    have hi : i < b.n := by rw [hn]; exact hia
    exact foldl_scold_inv a ha is _ (scold_spec h hi (ha.1 i hia)).1 (by rw [scold_n, hn])
      (fun j hj => hall j (by simp [hj]))

theorem sconsumeExistingCopy_inv {a : SArena} (h : SInv a) : SInv (sconsumeExistingCopy a) :=
  (foldl_scold_inv a h _ (sfresh a.n) (sfresh_inv a.n) rfl (fun i hi => by simpa using hi)).1

/-! ## Expiration: the assert reads the cell again -/

theorem sclearInput_n (a : SArena) (i : Nat) : (sclearInput a i).n = a.n := by
  unfold sclearInput; dsimp only; split <;> rfl

/-- `processDanglingInputs` for input `i` on `dev`: `clearInput`, `prepareAppend`, push the
handler's `[header, payload]`, `finish`; then the asserts on `freshPart`, the cell read
again (DataRelayer.cxx:250-261). -/
def sexpire (cassert : Bool) (a : SArena) (i : Nat) : SArena × Except Err Unit :=
  let a' := scold (sclearInput a i) i expired
  (a', if cassert then check (cellView a'.base i) else .ok ())

/-- **The stale-span assert is fixed on `dev`**: the step keeps the invariant, the expired
input holds exactly the handler's pair, and the asserts pass. -/
theorem sexpire_ok {a : SArena} (h : SInv a) {i : Nat} (hi : i < a.n) (c : Bool) :
    SInv (sexpire c a i).1 ∧ cellView (sexpire c a i).1.base i = expired ∧
    (sexpire c a i).2 = .ok () := by
  obtain ⟨h1, hv1⟩ := sclearInput_spec h hi
  obtain ⟨h2, hv2, -⟩ := scold_spec h1 (by rw [sclearInput_n]; exact hi) expired_wf
  rw [hv1, List.nil_append] at hv2
  refine ⟨h2, hv2, ?_⟩
  cases c
  · rfl
  · show (if true = true then check (cellView (scold (sclearInput a i) i expired).base i) else .ok ()) = .ok ()
    rw [if_pos rfl, hv2]; simp [check, getHeader, getPayload, expired, dr]

/-! ## Every relayer operation keeps the invariant -/

/-- The relayer's operations on one slot's arena on `dev`. -/
inductive OpC where
  /-- `relay` → `saveInSlot` → `arena.appendToInput(input, span)` (DataRelayer.cxx:548). -/
  | relay (i : Nat) (ms : List Msg)
  /-- `processDanglingInputs`, one expired input. -/
  | expire (i : Nat)
  /-- `SlotArena::dropInput`. -/
  | drop (i : Nat)
  /-- `consumeAllInputsForTimeslice`: the slot keeps a fresh arena. -/
  | consumeAll
  /-- `pruneCache` / `clear`: `SlotArena::clear`. -/
  | prune
  /-- `consumeExistingInputsForTimeslice`: payloads moved out in place. -/
  | consumeExisting

def stepC (a : SArena) : OpC → Option SArena
  | .relay i ms => if i < a.n ∧ WF ms = true then some (sappend a i ms) else none
  | .expire i => if i < a.n then some (sexpire true a i).1 else none
  | .drop i => if i < a.n then some (sdropInput a i) else none
  | .consumeAll => some (sconsumeAll a).2
  | .prune => some (sclear a)
  | .consumeExisting => some (sconsumeExisting a)

theorem stepC_inv {a b : SArena} {o : OpC} (h : SInv a) (hs : stepC a o = some b) : SInv b := by
  cases o with
  | relay i ms =>
    simp only [stepC] at hs; split at hs
    · rename_i hc; cases hs; exact (sappend_spec h hc.1 hc.2).1
    · cases hs
  | expire i =>
    simp only [stepC] at hs; split at hs
    · rename_i hc; cases hs; exact (sexpire_ok h hc true).1
    · cases hs
  | drop i =>
    simp only [stepC] at hs; split at hs
    · rename_i hc; cases hs; exact (sdropInput_spec h hc).1
    · cases hs
  | consumeAll => simp only [stepC, Option.some.injEq] at hs; subst hs; exact (sconsumeAll_inv h).2
  | prune => simp only [stepC, Option.some.injEq] at hs; subst hs; exact sclear_inv a
  | consumeExisting =>
    simp only [stepC, Option.some.injEq] at hs; subst hs; exact sconsumeExisting_inv h

/-- **The arena invariant on `dev`**: any sequence of relayer operations keeps it. -/
theorem runC_inv : ∀ (os : List OpC) (a b : SArena), SInv a → os.foldlM stepC a = some b → SInv b
  | [], a, b, h, hs => by simp at hs; subst hs; exact h
  | o :: os, a, b, h, hs => by
    simp only [List.foldlM_cons] at hs
    cases e : stepC a o with
    | none => rw [e] at hs; cases hs
    | some a' => rw [e] at hs; exact runC_inv os a' b (stepC_inv h e) hs

/-- **Lookups are total on `dev`**: after any sequence of operations from a fresh slot,
every part a cell holds has a header and a payload. -/
theorem runC_lookups_total (os : List OpC) (n : Nat) (b : SArena)
    (hrun : os.foldlM stepC (sfresh n) = some b) {i p : Nat} (hi : i < b.n)
    (hp : p < nparts (cellView b.base i)) :
    (∃ sp si, getHeader (cellView b.base i) p = .ok (.hdr sp si)) ∧
    ∃ m, getPayload (cellView b.base i) p = .ok m :=
  lookups_total (runC_inv os _ b (sfresh_inv n) hrun) hi hp

/-- **No null first message in `processDanglingInputs` on `dev`**. -/
theorem runC_dangling_never_null (os : List OpC) (n : Nat) (b : SArena)
    (hrun : os.foldlM stepC (sfresh n) = some b) {i : Nat} (hi : i < b.n) :
    danglingHead (cellView b.base i) = .absent ∨ danglingHead (cellView b.base i) = .present :=
  danglingHead_wf ((runC_inv os _ b (sfresh_inv n) hrun).1 i hi)

/-! ## Cost: the two fixes together -/

/-- The buffer never shrinks while relaying. -/
theorem sappend_len_ge (a : SArena) (i : Nat) (ms : List Msg) : a.len ≤ (sappend a i ms).len := by
  unfold sappend
  generalize start a i = c
  by_cases hs : ms.length = 0
  · simp [hs]
  · simp only [if_neg hs]
    by_cases hf : c.cnt + ms.length ≤ c.cap
    · simp only [if_pos hf]; exact Nat.le_refl _
    · simp only [if_neg hf]
      by_cases ht : c.off + c.cap = a.len
      · simp only [if_pos ht]; omega
      · simp only [if_neg ht, reloc]; omega

/-- An append whose resulting buffer fits the vector's capacity allocates nothing and
keeps the capacity (every `resize`/`insert` of the hot path stays within it). -/
theorem sfit_step (a : SArena) (capv i : Nat) (ms : List Msg) (h : (sappend a i ms).len ≤ capv) :
    (sappendCost a capv i ms.length).2.alloc = 0 ∧ (sappendCost a capv i ms.length).1.cap = capv := by
  unfold sappend at h
  unfold sappendCost
  generalize start a i = c at h ⊢
  by_cases hs : ms.length = 0
  · simp [hs]
  · simp only [if_neg hs] at h ⊢
    by_cases hf : c.cnt + ms.length ≤ c.cap
    · simp [if_pos hf]
    · simp only [if_neg hf] at h ⊢
      by_cases ht : c.off + c.cap = a.len
      · simp only [if_pos ht] at h ⊢
        unfold CostFix2.grow; rw [if_pos (by simp only; omega)]; simp
      · simp only [if_neg ht, reloc] at h ⊢
        unfold CostFix2.grow; rw [if_pos (by simp only; omega)]; simp

/-- The arena alone: the fold of `sappend`. -/
def sfoldA (a : SArena) (t : List (Nat × List Msg)) : SArena :=
  t.foldl (fun a x => sappend a x.1 x.2) a

/-- The layout does not depend on the capacity of the buffer. -/
theorem sfold_eq : ∀ (t : List (Nat × List Msg)) (a : SArena) (cap : Nat),
    (runW sappendC (a, cap) t).1.1 = sfoldA a t
  | [], _, _ => rfl
  | x :: t, a, cap => by
    simp only [runW, sappendC, sfoldA, List.foldl_cons]
    exact sfold_eq t _ _

theorem sfoldA_len_ge : ∀ (t : List (Nat × List Msg)) (a : SArena), a.len ≤ (sfoldA a t).len
  | [], _ => Nat.le_refl _
  | x :: t, a => by
    simp only [sfoldA, List.foldl_cons]
    exact Nat.le_trans (sappend_len_ge a x.1 x.2) (sfoldA_len_ge t _)

theorem sfoldA_n : ∀ (t : List (Nat × List Msg)) (a : SArena), (sfoldA a t).n = a.n
  | [], _ => rfl
  | x :: t, a => by
    show (sfoldA (sappend a x.1 x.2) t).n = a.n
    rw [sfoldA_n t, sappend_n]

/-- **Any timeslice that fits allocates nothing**: interleaved, multi-part, relocating;
if the buffer the timeslice ends with (messages, holes and slack: `messages.size()`) is no
larger than the starting capacity, relaying makes no allocation. -/
theorem sfit_run : ∀ (t : List (Nat × List Msg)) (a : SArena) (cap : Nat),
    (sfoldA a t).len ≤ cap →
    (runW sappendC (a, cap) t).2.alloc = 0 ∧ (runW sappendC (a, cap) t).1.2 = cap
  | [], _, _, _ => by simp [runW]
  | x :: t, a, cap, h => by
    have hrest : (sfoldA (sappend a x.1 x.2) t).len ≤ cap := by
      simpa [sfoldA, List.foldl_cons] using h
    have hstep := sfit_step a cap x.1 x.2 (Nat.le_trans (sfoldA_len_ge t _) hrest)
    simp only [runW, sappendC, Cost.add_alloc, hstep.1, hstep.2]
    have ih := sfit_run t (sappend a x.1 x.2) cap hrest
    refine ⟨?_, ih.2⟩
    simp [ih.1]

/-- `consumeAllInputsForTimeslice` on `dev` (DataRelayer.cxx:884-900): the caller gets the
arena; the slot keeps the moved-from arena `resize`d to `n` inputs (fresh cells; one
allocation, the cell table) whose buffer reserves `consumed.arenaSize()` (one allocation
unless it is 0). Returns (caller's arena, (slot's arena, buffer capacity)). -/
def sconsumeAllHintC (a : SArena) : (SArena × (SArena × Nat)) × Cost :=
  ((a, (sfresh a.n, a.len)), { alloc := 1 + (if a.len = 0 then 0 else 1), visited := 2 * a.n, mutex := 1 })

theorem sconsumeAllHintC_result (a : SArena) :
    ((sconsumeAllHintC a).1.1, (sconsumeAllHintC a).1.2.1) = sconsumeAll a := rfl

/-- **The two fixes compose.** Whatever arena `A` the slot's previous timeslice ended with,
the next timeslice, relayed from the arena `consumeAll` leaves behind (capacity
`A.len`, the hint), costs at most `17·N` moves for `N` messages, in any arrival order; its
buffer is at most `4·N` long. This is `CostFix2.fix2_moves_le`, which holds for every
starting capacity, at the capacity the hint chooses. -/
theorem current_moves_le (A : SArena) (K : Nat) (t : List (Nat × List Msg)) (hk : ∀ x ∈ t, x.1 < K) :
    (runW sappendC (sconsumeAllHintC A).1.2 t).2.moves ≤ 17 * msgs t ∧
    (runW sappendC (sconsumeAllHintC A).1.2 t).1.1.len ≤ 4 * msgs t :=
  let h := fix2_moves_le A.n K A.len t hk
  ⟨h.1, h.2.1⟩

/-- K inputs × P parts interleaved (regression 2 of the PR as first proposed): at most
`34·K·P` moves from the hinted arena. -/
theorem current_interleaved (A : SArena) (K P : Nat) :
    (runW sappendC (sconsumeAllHintC A).1.2 (Cost.interleaved K P)).2.moves ≤ 34 * K * P :=
  fix2_interleaved A.n K P A.len

/-- **Steady state on `dev`.** Let the slot's previous timeslice `t` end with arena `A`
(from any capacity `c`), handed out with the hint. If the next timeslice `t'` ends with a
buffer no larger than `A`'s (the steady-state assumption), relaying `t'` makes no
allocation. -/
theorem current_steady (n c : Nat) (t t' : List (Nat × List Msg))
    (hss : (sfoldA (sfresh n) t').len ≤ (sfoldA (sfresh n) t).len) :
    let A := (runW sappendC (sfresh n, c) t).1.1
    (runW sappendC (sconsumeAllHintC A).1.2 t').2.alloc = 0 := by
  intro A
  have hA : A = sfoldA (sfresh n) t := sfold_eq t _ c
  have hn : A.n = n := by rw [hA, sfoldA_n]; rfl
  simp only [sconsumeAllHintC, hn]
  exact (sfit_run t' (sfresh n) A.len (by rw [hA]; exact hss)).1

/-- The same timeslice again (same inputs, parts and arrival pattern): no allocation
while relaying. -/
theorem current_steady_same (n c : Nat) (t : List (Nat × List Msg)) :
    (runW sappendC (sconsumeAllHintC (runW sappendC (sfresh n, c) t).1.1).1.2 t).2.alloc = 0 :=
  current_steady n c t t (Nat.le_refl _)

/-- **A whole timeslice cycle in steady state on `dev`**: hand the previous timeslice out
with the hint, then relay this one: exactly the consume's allocations (the cell table and
the pre-sized buffer), 2, or 1 after an empty timeslice, whatever the number of inputs and
parts and the arrival order. -/
theorem current_timeslice_steady (n c : Nat) (t t' : List (Nat × List Msg))
    (hss : (sfoldA (sfresh n) t').len ≤ (sfoldA (sfresh n) t).len) :
    let A := (runW sappendC (sfresh n, c) t).1.1
    (sconsumeAllHintC A).2.alloc + (runW sappendC (sconsumeAllHintC A).1.2 t').2.alloc =
      1 + (if A.len = 0 then 0 else 1) := by
  intro A
  rw [current_steady n c t t' hss]
  rfl

end DPL.ArenaCurrent
