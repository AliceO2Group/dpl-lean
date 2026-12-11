/-!
# Cursor search of the index builders (`Framework/Core/src/IndexBuilderHelpers.cxx`)

`IndexBuilder::materialize` looks up the keys of the index table's rows, in increasing
order, in the key column of every other table, through `SingleBuilder::find` (rows) and
`SliceBuilder::find` (the distinct keys `value_counts` returns, in order of first
occurrence). Both keep a cursor that only moves forward.

The source column is `a : Nat → Int` with `n` rows.

* Before the fix (O2 4d9629c314bc) the cursor search is a binary search that, on going
  right, stays on the probed row instead of the row after it (`mPosition += step`, no
  `+ 1`), followed by a one-row fix-up. It undershoots a key that is 6 or more rows ahead
  of the cursor. `old_misses`: the key column `[2, 5, 9, 10, 11, 12, 13]` queried for 13
  gives "not found", although 13 is row 6. `SliceBuilder` has no working fix-up
  (`++mPosition` instead of `++mValuePos`) and assumes that the distinct keys are sorted:
  `oldSlice_misses`, `oldSlice_misses_unsorted`.
* The fix advances the cursor over the rows smaller than the key, one at a time
  (`advance`), then, for `SingleBuilder`, over the following rows holding the key
  (`extend`, so a repeated key gives its last row, as the old search did for consecutive
  keys), and reports a match iff the row it stops on holds the key. Over increasing keys
  the cursor passes each row once: a whole pass costs at most `n` moves plus a constant
  per key (`find_le`). On the distinct keys of `SliceBuilder`, `extend` never moves.

This file proves `run_spec`: for any non-decreasing sequence of keys, starting from row 0,
each lookup returns a row holding the key iff the key is in the column, provided no row
before an occurrence of the key is larger than the key (`Ok`). This holds for every key
when the column is sorted (`ok_of_sorted`), and for every key `≥ 0` when only the
non-negative rows are sorted, i.e. with unassigned (`-1`) rows anywhere
(`ok_of_sorted_nonneg`), which `validateOrder` accepts. In a sorted column the row is the
last one holding the key (`find_last`).
-/

namespace IndexFind

/-- Advance the cursor over the rows smaller than `q` (`fuel ≥ n - pos` suffices). -/
def advance (n : Nat) (a : Nat → Int) (q : Int) : Nat → Nat → Nat
  | 0, pos => pos
  | fuel + 1, pos => if pos < n ∧ a pos < q then advance n a q fuel (pos + 1) else pos

/-- From a row holding `q`, advance over the next rows holding `q`. -/
def extend (n : Nat) (a : Nat → Int) (q : Int) : Nat → Nat → Nat
  | 0, pos => pos
  | fuel + 1, pos =>
    if pos + 1 < n ∧ a pos = q ∧ a (pos + 1) = q then extend n a q fuel (pos + 1) else pos

/-- The fixed `SingleBuilder::find`/`fill`: the new cursor, and the matching row if any. -/
def find (n : Nat) (a : Nat → Int) (q : Int) (pos : Nat) : Nat × Option Nat :=
  let p := extend n a q n (advance n a q n pos)
  (p, if p < n ∧ a p = q then some p else none)

/-- Look up a sequence of keys, carrying the cursor from one key to the next. -/
def run (n : Nat) (a : Nat → Int) : Nat → List Int → List (Option Nat)
  | _, [] => []
  | pos, q :: qs => (find n a q pos).2 :: run n a (find n a q pos).1 qs

/-- What a lookup of `q` must return: a row holding `q`, or none iff no row does. -/
def Spec (n : Nat) (a : Nat → Int) (q : Int) : Option Nat → Prop
  | some p => p < n ∧ a p = q
  | none => ∀ i < n, a i ≠ q

/-- `Spec` for each key and its result, pairwise. -/
def AllSpec (n : Nat) (a : Nat → Int) : List Int → List (Option Nat) → Prop
  | [], [] => True
  | q :: qs, r :: rs => Spec n a q r ∧ AllSpec n a qs rs
  | _, _ => False

/-- No row before an occurrence of `q` is larger than `q`. -/
def Ok (n : Nat) (a : Nat → Int) (q : Int) : Prop :=
  ∀ i j, i ≤ j → j < n → a j = q → a i ≤ q

theorem ok_of_sorted {n : Nat} {a : Nat → Int} (h : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    (q : Int) : Ok n a q := by
  intro i j hij hj hq
  have := h i j hij hj
  omega

theorem ok_of_sorted_nonneg {n : Nat} {a : Nat → Int}
    (h : ∀ i j, i ≤ j → j < n → 0 ≤ a i → 0 ≤ a j → a i ≤ a j) {q : Int} (hq : 0 ≤ q) :
    Ok n a q := by
  intro i j hij hj hjq
  by_cases hi : 0 ≤ a i
  · have := h i j hij hj hi (by omega)
    omega
  · omega

/-- `advance` passes only rows smaller than `q`, and stops at the end or on a row `≥ q`. -/
theorem advance_spec (n : Nat) (a : Nat → Int) (q : Int) :
    ∀ fuel pos, n - pos ≤ fuel →
      pos ≤ advance n a q fuel pos ∧
      (∀ i, pos ≤ i → i < advance n a q fuel pos → a i < q) ∧
      (advance n a q fuel pos < n → q ≤ a (advance n a q fuel pos)) ∧
      advance n a q fuel pos ≤ max pos n
  | 0, pos, hf => by
    simp only [advance]
    refine ⟨Nat.le_refl _, fun i h1 h2 => by omega, fun h => by omega, by omega⟩
  | fuel + 1, pos, hf => by
    simp only [advance]
    by_cases hc : pos < n ∧ a pos < q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      obtain ⟨h1, h2, h3, h4⟩ := advance_spec n a q fuel (pos + 1) (by omega)
      refine ⟨by omega, fun i hi1 hi2 => ?_, h3, by omega⟩
      by_cases hip : i = pos
      · subst hip; exact hc.2
      · exact h2 i (by omega) hi2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      refine ⟨Nat.le_refl _, fun i h1 h2 => by omega, fun h => ?_, by omega⟩
      by_cases hlt : a pos < q
      · exact absurd ⟨h, hlt⟩ hc
      · omega

/-- `extend` moves only from a row holding `q`, over rows holding `q`, and stops before a
row that does not hold `q`. -/
theorem extend_spec (n : Nat) (a : Nat → Int) (q : Int) :
    ∀ fuel pos, n - pos ≤ fuel →
      pos ≤ extend n a q fuel pos ∧
      (¬(pos < n ∧ a pos = q) → extend n a q fuel pos = pos) ∧
      (pos < n ∧ a pos = q →
        extend n a q fuel pos < n ∧ a (extend n a q fuel pos) = q ∧
        (∀ i, pos ≤ i → i ≤ extend n a q fuel pos → a i = q) ∧
        (extend n a q fuel pos + 1 < n → a (extend n a q fuel pos + 1) ≠ q))
  | 0, pos, hf => by
    simp only [extend]
    exact ⟨Nat.le_refl _, fun _ => trivial, fun h => ⟨h.1, h.2, fun i h1 h2 => by
      have : i = pos := by omega
      subst this; exact h.2, fun h' => by omega⟩⟩
  | fuel + 1, pos, hf => by
    simp only [extend]
    by_cases hc : pos + 1 < n ∧ a pos = q ∧ a (pos + 1) = q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      obtain ⟨h1, -, h3⟩ := extend_spec n a q fuel (pos + 1) (by omega)
      obtain ⟨h3a, h3b, h3c, h3d⟩ := h3 ⟨hc.1, hc.2.2⟩
      refine ⟨by omega, fun h => absurd ⟨by omega, hc.2.1⟩ h, fun _ => ⟨h3a, h3b, ?_, h3d⟩⟩
      intro i hi1 hi2
      by_cases hip : i = pos
      · subst hip; exact hc.2.1
      · exact h3c i (by omega) hi2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      refine ⟨Nat.le_refl _, fun _ => rfl, fun h => ⟨h.1, h.2, fun i h1 h2 => ?_, fun h' hq => ?_⟩⟩
      · have : i = pos := by omega
        subst this; exact h.2
      · exact hc ⟨h', h.2, hq⟩

/-- Cost: the cursor only moves forward and stays within the column, so over increasing
keys the rows are passed once each. -/
theorem find_le (n : Nat) (a : Nat → Int) (q : Int) (pos : Nat) (h : pos ≤ n) :
    pos ≤ (find n a q pos).1 ∧ (find n a q pos).1 ≤ n := by
  obtain ⟨h1, -, -, h4⟩ := advance_spec n a q n pos (by omega)
  obtain ⟨e1, e2, e3⟩ := extend_spec n a q n (advance n a q n pos) (by omega)
  simp only [find]
  by_cases hm : advance n a q n pos < n ∧ a (advance n a q n pos) = q
  · have := (e3 hm).1; omega
  · rw [e2 hm]; omega

/-- The cursor invariant before a lookup of `q`: every row before the cursor is smaller
than `q`, or holds `q` and so does the cursor's row (after a lookup of the same key). -/
def Inv (n : Nat) (a : Nat → Int) (q : Int) (pos : Nat) : Prop :=
  ∀ i < pos, a i < q ∨ (a i = q ∧ pos < n ∧ a pos = q)

/-- One lookup: the result is right and the invariant holds for the next key. -/
theorem find_spec {n : Nat} {a : Nat → Int} {q : Int} {pos : Nat} (hok : Ok n a q)
    (hinv : Inv n a q pos) :
    Spec n a q (find n a q pos).2 ∧ ∀ q', q ≤ q' → Inv n a q' (find n a q pos).1 := by
  obtain ⟨h1, h2, h3, -⟩ := advance_spec n a q n pos (by omega)
  have hstay : pos < n ∧ a pos = q → advance n a q n pos = pos := fun h => by
    by_cases hlt : pos < advance n a q n pos
    · have := h2 pos (Nat.le_refl _) hlt; omega
    · omega
  obtain ⟨e1, e2, e3⟩ := extend_spec n a q n (advance n a q n pos) (by omega)
  simp only [find]
  by_cases hm : advance n a q n pos < n ∧ a (advance n a q n pos) = q
  · obtain ⟨e3a, e3b, e3c, -⟩ := e3 hm
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨e3a, e3b⟩)]
    refine ⟨⟨e3a, e3b⟩, fun q' hq' i hi => ?_⟩
    by_cases hip : i < pos
    · rcases hinv i hip with h | ⟨h, -⟩
      · left; omega
      · by_cases hqq : q = q'
        · subst hqq; right; exact ⟨h, e3a, e3b⟩
        · left; omega
    · by_cases hia : i < advance n a q n pos
      · left; have := h2 i (by omega) hia; omega
      · have := e3c i (by omega) (by omega)
        by_cases hqq : q = q'
        · subst hqq; right; exact ⟨this, e3a, e3b⟩
        · left; omega
  · rw [e2 hm, ite_eq_right_of_eq_false _ _ (eq_false hm)]
    have below : ∀ i < advance n a q n pos, a i < q := fun i hi => by
      by_cases hip : i < pos
      · rcases hinv i hip with h | ⟨-, hp, hpq⟩
        · exact h
        · exact absurd (by rw [hstay ⟨hp, hpq⟩]; exact ⟨hp, hpq⟩) hm
      · exact h2 i (by omega) hi
    refine ⟨fun j hj hjq => ?_, fun q' hq' i hi => Or.inl (by have := below i hi; omega)⟩
    have hpj : advance n a q n pos ≤ j := by
      by_cases hjp : j < advance n a q n pos
      · have := below j hjp; omega
      · omega
    have hpn : advance n a q n pos < n := by omega
    have := h3 hpn
    have := hok _ j hpj hj hjq
    exact hm ⟨hpn, by omega⟩

/-- **The fixed search is correct**: for non-decreasing keys, each lookup returns a row
holding the key iff the key is present. -/
theorem run_spec {n : Nat} {a : Nat → Int} :
    ∀ (qs : List Int) (pos : Nat), qs.Pairwise (· ≤ ·) → (∀ q ∈ qs, Ok n a q) →
      (∀ q ∈ qs, Inv n a q pos) → AllSpec n a qs (run n a pos qs)
  | [], _, _, _, _ => by simp [run, AllSpec]
  | q :: qs, pos, hs, hok, hinv => by
    simp only [run]
    obtain ⟨hsq, hrest⟩ := List.pairwise_cons.mp hs
    obtain ⟨hspec, hnext⟩ := find_spec (hok q (by simp)) (hinv q (by simp))
    exact ⟨hspec, run_spec qs _ hrest (fun q' hq' => hok q' (by simp [hq']))
      (fun q' hq' => hnext q' (hsq q' hq'))⟩

theorem inv_zero (n : Nat) (a : Nat → Int) (q : Int) : Inv n a q 0 :=
  fun i hi => absurd hi (Nat.not_lt_zero i)

/-- With a sorted column, from row 0, any non-decreasing keys. -/
theorem run_spec_sorted {n : Nat} {a : Nat → Int} (h : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    (qs : List Int) (hs : qs.Pairwise (· ≤ ·)) : AllSpec n a qs (run n a 0 qs) :=
  run_spec qs 0 hs (fun q _ => ok_of_sorted h q) (fun q _ => inv_zero n a q)

/-- With unassigned (negative) rows anywhere and the other rows sorted, any non-decreasing
keys `≥ 0`. -/
theorem run_spec_sorted_nonneg {n : Nat} {a : Nat → Int}
    (h : ∀ i j, i ≤ j → j < n → 0 ≤ a i → 0 ≤ a j → a i ≤ a j)
    (qs : List Int) (hs : qs.Pairwise (· ≤ ·)) (hq : ∀ q ∈ qs, 0 ≤ q) :
    AllSpec n a qs (run n a 0 qs) :=
  run_spec qs 0 hs (fun q hm => ok_of_sorted_nonneg h (hq q hm)) (fun q _ => inv_zero n a q)

/-- In a sorted column the row found is the last one holding the key. -/
theorem find_last {n : Nat} {a : Nat → Int} (h : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    {q : Int} {pos p : Nat} (hp : (find n a q pos).2 = some p) :
    ∀ j, p < j → j < n → a j ≠ q := by
  obtain ⟨e1, e2, e3⟩ := extend_spec n a q n (advance n a q n pos) (by omega)
  simp only [find] at hp
  by_cases hm : advance n a q n pos < n ∧ a (advance n a q n pos) = q
  · obtain ⟨e3a, e3b, -, e3d⟩ := e3 hm
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨e3a, e3b⟩)] at hp
    injection hp with hp
    subst hp
    intro j hj hjn hjq
    have h1 := h _ (extend n a q n (advance n a q n pos) + 1) (Nat.le_succ _) (by omega)
    have h2 := h (extend n a q n (advance n a q n pos) + 1) j (by omega) hjn
    have := e3d (by omega)
    omega
  · rw [e2 hm, ite_eq_right_of_eq_false _ _ (eq_false hm)] at hp
    cases hp

/-! ## The search before the fix -/

/-- The binary search of `SingleBuilder::find`/`SliceBuilder::find` on 4d9629c314bc:
`mPosition += step; if (v <= idx) count -= step + 1; else { mPosition -= step; count = step; }`. -/
def oldLoop (a : Nat → Int) (q : Int) : Nat → Nat → Nat → Nat
  | 0, pos, _ => pos
  | fuel + 1, pos, count =>
    if count = 0 then pos
    else if a (pos + count / 2) ≤ q then oldLoop a q fuel (pos + count / 2) (count - (count / 2 + 1))
    else oldLoop a q fuel pos (count / 2)

/-- `SingleBuilder::find`: the loop, then one step forward if the row is smaller than `q`. -/
def oldFind (n : Nat) (a : Nat → Int) (q : Int) (pos : Nat) : Nat × Option Nat :=
  let p := oldLoop a q n pos (n - pos)
  let p := if p < n ∧ a p < q then p + 1 else p
  (p, if p < n ∧ a p = q then some p else none)

/-- `SliceBuilder::find` on the distinct keys: its fix-up moves `mPosition`, so it does
nothing to the search position. -/
def oldSliceFind (n : Nat) (a : Nat → Int) (q : Int) (pos : Nat) : Option Nat :=
  let p := oldLoop a q n pos (n - pos)
  if p < n ∧ a p = q then some p else none

/-- A column as a function. -/
def col (l : List Int) : Nat → Int := fun i => l.getD i 0

/-- The counterexample: 13 is row 6 of `[2, 5, 9, 10, 11, 12, 13]`, the old search starting
at row 0 does not find it; the fixed one does. -/
theorem old_misses :
    col [2, 5, 9, 10, 11, 12, 13] 6 = 13 ∧
    (oldFind 7 (col [2, 5, 9, 10, 11, 12, 13]) 13 0).2 = none ∧
    (find 7 (col [2, 5, 9, 10, 11, 12, 13]) 13 0).2 = some 6 := by decide

/-- Also with consecutive keys: the old search from row 0 misses 7 in `0..7`. -/
theorem old_misses_dense :
    (oldFind 8 (col [0, 1, 2, 3, 4, 5, 6, 7]) 7 0).2 = none ∧
    (find 8 (col [0, 1, 2, 3, 4, 5, 6, 7]) 7 0).2 = some 7 := by decide

/-- `SliceBuilder`: distinct keys `[-1, 1, 5]`, key 5 is not found. -/
theorem oldSlice_misses :
    oldSliceFind 3 (col [-1, 1, 5]) 5 0 = none ∧ (find 3 (col [-1, 1, 5]) 5 0).2 = some 2 := by
  decide

/-- `SliceBuilder`: an unassigned row between two groups (`[4, 4, -1, 8]` gives the distinct
keys `[4, -1, 8]`): key 4, in the first row, is not found. -/
theorem oldSlice_misses_unsorted :
    oldSliceFind 3 (col [4, -1, 8]) 4 0 = none ∧ (find 3 (col [4, -1, 8]) 4 0).2 = some 0 := by
  decide

/-- A repeated key gives its last row, as the old search does for consecutive keys:
`[3, 3, 5]` looked up for 0, 1, 2, 3 (the `MatchedBCCollisionsSparse` case: a BC with two
collisions). -/
theorem repeated_last :
    run 3 (col [3, 3, 5]) 0 [0, 1, 2, 3] = [none, none, none, some 1] ∧
    (oldFind 3 (col [3, 3, 5]) 3 0).2 = some 1 := by decide

end IndexFind
