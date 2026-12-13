import DplLean.Basic
import DplLean.IndexBuild

/-!
# Table slicing on remote/dev e0117406d359

`Framework/Core/src/ArrowTableSlicingCache.cxx` (the per-device slicing cache, rebuilt for
every DF by the `preProcessing` of `ArrowSupport::arrowTableSlicingCacheSpec`,
ArrowSupport.cxx:751-770), `Framework/Core/include/Framework/GroupSlicer.h`, and the
`sliceBy` family of `Framework/Core/include/Framework/ASoA.h` (:1527-1656) with
`sliceSelection` (ASoA.cxx:58-70).

A sliced table is sliced by an index column `a : Nat → Int` (`n` rows; `-1`: no group).

* **sorted cache** (`updateCacheEntry`, :116-173, after `validateOrder`, :288-326):
  `maxValue` = the last non-negative value (scanning from the end), `offsets`/`sizes` of
  length `maxValue + 1`, then one pass: a non-negative `v` different from the previous
  non-negative value sets `offsets[v] = row`, every `v` increments `sizes[v]`.
  `SliceInfoPtr::getSliceFor(v)` (:59-66): `{0, 0}` if `(size_t)v >= offsets.size()`
  (negative `v` included), else `{offsets[v], sizes[v]}`.
* **unsorted cache** (`updateCacheEntryUnsorted`, :175-206): `groups[v]` gets every row
  with value `v ≥ 0` (`push_back`, so in row order); `valuesUnsorted` the distinct values
  (`std::find`, then `std::sort`). `SliceInfoUnsortedPtr::getSliceFor(v)` (:68-78): `{}` if
  there are no values or `v > max`, else `groups[v]` — **for `v < 0` this indexes
  `groups[-1]`** (B1).
* `sliceBy(Preslice)` / `sliceByCached` (ASoA.h:1527-1542, :1616-1636): the row range
  `[offset, offset + count)`; on a `Filtered` table (`prepareFilteredSlice`, :1583-1599) the
  selected rows in the range (`sliceSelection`: two `std::lower_bound`).
  `sliceBy(PresliceUnsorted)` / `sliceByCachedUnsorted` (:1569-1578, :1638-1656): a
  `Filtered` table with selection `groups[v]`, intersected with the table's own selection.
* `GroupSlicer` (GroupSlicer.h:168-258): for the grouping element at position `pos`
  (`groupSelection[position]` for a filtered grouping table), each associated table with an
  index to the grouping table is sliced: sorted, plain: `rawSlice(offset, offset + count -
  1)` (`uint64_t` arithmetic, `rawSlice_count`); sorted, filtered: the selection between two
  `lower_bound`s searched from the cursor `starts[index]`, which then moves to the end of the
  group; `SmallGroups` (unsorted): `groups[pos]`, intersected with the table's selection
  unless that selection is empty (B2).

## Specification

`slice(v)` = the rows whose index column holds `v`, in row order (∩ the table's selection
for a filtered table); for a sorted column a contiguous range; empty for `v < 0` and for
values no row holds.

## Results

* `validateOrder_sound`: the C++ check accepts only `Valid` columns: non-negative values in
  increasing order, each in one block (`-1` rows anywhere).
* `sorted_spec`: for a `Valid` column and **any** `v` (negative, absent, past the end),
  `getSliceFor v = (o, c)` with `[o, o + c)` exactly the rows holding `v` (empty for
  `v < 0`), `o + c ≤ n`.
* `unsorted_spec`: for any column and `v ≥ 0`, the unsorted slice is the list of rows
  holding `v` in row order. **B1** `unsorted_neg_oob` (`decide`): column `[0, 1, 0]`,
  `v = -1`: `(*groups)[-1]`, an out-of-bounds read (`none`); the spec is the empty slice.
  Reached by `PresliceUnsorted::sliceBy(-1)` / `sliceByCachedUnsorted(-1)`, i.e. slicing by
  the index of a row that has none.
* `filteredSlice_spec`, `unsortedFiltered_spec`: the filtered variants select exactly the
  selected rows holding `v`.
* `groupSlicer_sorted_spec`: the `starts` cursor of a filtered sorted associated table gives,
  for every grouping element visited in increasing order, exactly its selected rows (the
  empty groups' `{0, 0}` do not move the cursor). `rawSlice_count`: the `uint64_t` wrap in
  `offset + count - 1` gives `count` rows, also for `count = 0`.
* **B2** `smallgroups_empty_filter` (`decide`): a `SmallGroups` argument whose filter selects
  no row in this DF has an empty selection, which `GroupSlicer` (GroupSlicer.h:184-187)
  takes for "no filter" and hands every group **all** its rows, unfiltered. A `SmallGroups`
  without a filter has the same empty selection (`info.selection == nullptr`,
  AnalysisTask.h:263-276, `getSpan(nullptr)` = `{}`), so the two cannot be told apart here.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Slicing
open DPL

/-! ## `validateOrder` (ArrowTableSlicingCache.cxx:288-326) -/

structure VOSt where
  cur : Int
  lastNeg : Int
  lastPos : Int
  deriving DecidableEq, Repr

/-- `if (prev >= 0) lastPos = prev;` (:303-304). -/
def effLast (s : VOSt) : Int := if 0 ≤ s.cur then s.cur else s.lastPos

/-- `else lastNeg = prev;` (:305-307). -/
def effNeg (s : VOSt) : Int := if 0 ≤ s.cur then s.lastNeg else s.cur

/-- One element of the loop (:302-323), `prev = s.cur`. `none`: the `throw`. -/
def voStep (s : VOSt) (x : Int) : Option VOSt :=
  if 0 ≤ x then
    if x < effLast s ∨ (effLast s = x ∧ s.cur < 0) then none else some ⟨x, effNeg s, effLast s⟩
  else
    if effNeg s < x ∨ (effNeg s = x ∧ 0 ≤ s.cur) then none else some ⟨x, effNeg s, effLast s⟩

/-- `cur = Value(0); lastNeg = cur < 0 ? cur : 0; lastPos = cur < 0 ? -1 : cur;` (:296-298). -/
def voInit (x : Int) : VOSt := ⟨x, if x < 0 then x else 0, if x < 0 then -1 else x⟩

/-- The state after rows `0..i` (the loop starts at row 0 again, comparing it to itself). -/
def voRun (a : Nat → Int) : Nat → Option VOSt
  | 0 => voStep (voInit (a 0)) (a 0)
  | i + 1 => (voRun a i).bind (fun s => voStep s (a (i + 1)))

/-- `validateOrder` accepts (it is not called on empty tables, :120). -/
def validateOrder (n : Nat) (a : Nat → Int) : Bool :=
  match n with
  | 0 => true
  | n + 1 => (voRun a n).isSome

/-- What slicing needs: non-negative values in increasing order, each in one block. -/
def Valid (n : Nat) (a : Nat → Int) : Prop :=
  ∀ i < n, 0 ≤ a i → (∀ j < i, 0 ≤ a j → a j ≤ a i) ∧ (∀ j < i, a j = a i → a (i - 1) = a i)

theorem voRun_inv (a : Nat → Int) : ∀ i s, voRun a i = some s →
    s.cur = a i ∧ (∀ j ≤ i, 0 ≤ a j → a j ≤ effLast s) ∧ Valid (i + 1) a
  | 0, s, h => by
    have hs : s = ⟨a 0, effNeg (voInit (a 0)), effLast (voInit (a 0))⟩ := by
      simp only [voRun, voStep] at h
      by_cases h0 : 0 ≤ a 0
      · rw [if_pos h0, if_neg (by simp only [effLast, voInit, if_pos h0]; omega)] at h
        exact (Option.some.inj h).symm
      · rw [if_neg h0, if_neg (by simp only [effNeg, voInit, if_neg h0]; omega)] at h
        exact (Option.some.inj h).symm
    subst hs
    refine ⟨rfl, fun j hj hj0 => ?_, fun i hi _ => ⟨fun j hj => absurd hj (by omega),
      fun j hj => absurd hj (by omega)⟩⟩
    have : j = 0 := by omega
    subst this
    simp only [effLast, voInit, if_pos hj0, Int.le_refl]
  | i + 1, s, h => by
    simp only [voRun] at h
    cases hr : voRun a i with
    | none => rw [hr] at h; cases h
    | some s0 =>
      rw [hr] at h
      simp only [Option.bind] at h
      obtain ⟨hc, hle, hv⟩ := voRun_inv a i s0 hr
      simp only [voStep] at h
      by_cases hx : 0 ≤ a (i + 1)
      · rw [if_pos hx] at h
        by_cases hbad : a (i + 1) < effLast s0 ∨ (effLast s0 = a (i + 1) ∧ s0.cur < 0)
        · rw [if_pos hbad] at h; cases h
        · rw [if_neg hbad] at h
          cases h
          refine ⟨rfl, fun j hj hj0 => ?_, fun k hk hk0 => ?_⟩
          · simp only [effLast, hx, if_true]
            by_cases hji : j ≤ i
            · have := hle j hji hj0; omega
            · have : j = i + 1 := by omega
              subst this; exact Int.le_refl _
          · by_cases hki : k < i + 1
            · exact hv k hki hk0
            · have hk' : k = i + 1 := by omega
              subst hk'
              refine ⟨fun j hj hj0 => by have := hle j (by omega) hj0; omega, fun j hj hjk => ?_⟩
              have h1 := hle j (by omega) (by omega)
              have h2 : effLast s0 = a (i + 1) := by omega
              have h3 : 0 ≤ s0.cur := by
                refine Classical.byContradiction fun hneg => hbad (Or.inr ⟨h2, by omega⟩)
              simp only [effLast, h3, if_true] at h2
              simp only [Nat.add_sub_cancel]
              rw [← hc]; exact h2
      · rw [if_neg hx] at h
        by_cases hbad : effNeg s0 < a (i + 1) ∨ (effNeg s0 = a (i + 1) ∧ 0 ≤ s0.cur)
        · rw [if_pos hbad] at h; cases h
        · rw [if_neg hbad] at h
          cases h
          refine ⟨rfl, fun j hj hj0 => ?_, fun k hk hk0 => ?_⟩
          · simp only [effLast, hx, if_false]
            by_cases hji : j ≤ i
            · exact hle j hji hj0
            · have : j = i + 1 := by omega
              subst this; omega
          · by_cases hki : k < i + 1
            · exact hv k hki hk0
            · have : k = i + 1 := by omega
              subst this; omega

/-- **`validateOrder` accepts only `Valid` columns.** -/
theorem validateOrder_sound {n : Nat} {a : Nat → Int} (h : validateOrder n a = true) : Valid n a := by
  cases n with
  | zero => intro i hi; omega
  | succ n =>
    simp only [validateOrder] at h
    cases hr : voRun a n with
    | none => rw [hr] at h; cases h
    | some s => exact (voRun_inv a n s hr).2.2

theorem valid_mono {n m : Nat} {a : Nat → Int} (h : Valid n a) (hm : m ≤ n) : Valid m a :=
  fun i hi => h i (by omega)

theorem valid_sorted {n : Nat} {a : Nat → Int} (h : Valid n a) :
    ∀ i j, i ≤ j → j < n → 0 ≤ a i → 0 ≤ a j → a i ≤ a j := by
  intro i j hij hj hi0 hj0
  by_cases he : i = j
  · subst he; exact Int.le_refl _
  · exact (h j hj hj0).1 i (by omega) hi0

/-! ## The sorted cache (`updateCacheEntry`, :116-173) -/

/-- `lastValue` (`none`: `std::numeric_limits<int>::max()`, which no index value reaches),
`offsets[pos]`, `sizes[pos]`. -/
structure SC where
  last : Option Int
  off : Nat → Nat
  sz : Nat → Nat

/-- One row of the loop :155-170. -/
def scStep (s : SC) (r : Nat) (v : Int) : SC :=
  if 0 ≤ v then
    if s.last = some v then { s with sz := upd s.sz v.toNat (s.sz v.toNat + 1) }
    else { last := some v, sz := upd s.sz v.toNat (s.sz v.toNat + 1), off := upd s.off v.toNat r }
  else s

/-- After rows `0..r-1`; `resize(maxValue + 1)` after `clear()` starts from zeros. -/
def scRun (a : Nat → Int) : Nat → SC
  | 0 => ⟨none, fun _ => 0, fun _ => 0⟩
  | r + 1 => scStep (scRun a r) r (a r)

/-- `maxValue` (:129-147): the last non-negative value, `-1` if none. -/
def lastNN (a : Nat → Int) : Nat → Int
  | 0 => -1
  | r + 1 => if 0 ≤ a r then a r else lastNN a r

/-- `SliceInfoPtr::getSliceFor` on the cache of an `n`-row column (:59-66). -/
def sortedSlice (n : Nat) (a : Nat → Int) (v : Int) : Nat × Nat :=
  if v < 0 ∨ (lastNN a n + 1).toNat ≤ v.toNat then (0, 0)
  else ((scRun a n).off v.toNat, (scRun a n).sz v.toNat)

def SCInv (a : Nat → Int) (r : Nat) (s : SC) : Prop :=
  (∀ u : Nat, s.off u + s.sz u ≤ r ∧ (s.sz u = 0 → s.off u = 0) ∧
    ∀ j < r, (a j = (u : Int) ↔ s.off u ≤ j ∧ j < s.off u + s.sz u)) ∧
  (s.last = none → ∀ j < r, a j < 0) ∧
  (∀ w, s.last = some w → 0 ≤ w ∧ ∃ j < r, a j = w ∧ ∀ i, j < i → i < r → a i < 0)

theorem scRun_inv {n : Nat} {a : Nat → Int} (hv : Valid n a) : ∀ r, r ≤ n → SCInv a r (scRun a r)
  | 0, _ => ⟨fun u => ⟨by simp [scRun], fun _ => rfl, fun j hj => by omega⟩, fun _ j hj => by omega,
      fun w h => by simp [scRun] at h⟩
  | r + 1, hr => by
    obtain ⟨hU, hN, hS⟩ := scRun_inv hv r (by omega)
    simp only [scRun, scStep]
    generalize scRun a r = s at hU hN hS
    by_cases h0 : 0 ≤ a r
    · rw [if_pos h0]
      have hu0 : ((a r).toNat : Int) = a r := Int.toNat_of_nonneg h0
      by_cases hl : s.last = some (a r)
      · rw [if_pos hl]
        obtain ⟨-, j, hj, hja, -⟩ := hS _ hl
        have hprev : a (r - 1) = a r := ((hv r (by omega) h0).2 j hj hja)
        obtain ⟨hb, -, hiff⟩ := hU (a r).toNat
        have hr1 := (hiff (r - 1) (by omega)).mp (by rw [hprev, hu0])
        have hend : s.off (a r).toNat + s.sz (a r).toNat = r := by omega
        refine ⟨fun u => ?_, fun h => (by simp only at h; rw [hl] at h; cases h), fun w hw => ?_⟩
        · by_cases hu : u = (a r).toNat
          · subst hu
            simp only [upd_same]
            refine ⟨by omega, fun h => by omega, fun j hj => ?_⟩
            by_cases hjr : j < r
            · rw [hiff j hjr]; omega
            · have : j = r := by omega
              subst this; constructor
              · intro _; omega
              · intro _; exact hu0.symm
          · simp only [upd_ne _ _ hu]
            obtain ⟨hb', hz', hiff'⟩ := hU u
            refine ⟨by omega, hz', fun j hj => ?_⟩
            by_cases hjr : j < r
            · exact hiff' j hjr
            · have : j = r := by omega
              subst this
              constructor
              · intro h; exact absurd (by rw [← hu0] at h; exact_mod_cast h.symm) hu
              · intro h; omega
        · simp only at hw
          rw [hl] at hw; cases hw
          exact ⟨h0, r, by omega, rfl, fun i h1 h2 => by omega⟩
      · rw [if_neg hl]
        -- `a r` has not occurred before
        have hnew : ∀ j < r, a j ≠ a r := by
          intro j hj hja
          have hprev : a (r - 1) = a r := (hv r (by omega) h0).2 j hj hja
          cases hlast : s.last with
          | none => have := hN hlast (r - 1) (by omega); omega
          | some w =>
            obtain ⟨-, j', hj', hj'a, hneg⟩ := hS w hlast
            by_cases hj'r : j' < r - 1
            · have := hneg (r - 1) (by omega) (by omega); omega
            · have : j' = r - 1 := by omega
              subst this
              exact hl (by rw [hlast, ← hj'a, hprev])
        obtain ⟨hb, hz, hiff⟩ := hU (a r).toNat
        have hsz : s.sz (a r).toNat = 0 := by
          refine Classical.byContradiction fun hne => ?_
          have := (hiff (s.off (a r).toNat) (by omega)).mpr ⟨Nat.le_refl _, by omega⟩
          exact hnew (s.off (a r).toNat) (by omega) (by rw [this, hu0])
        have hoff := hz hsz
        refine ⟨fun u => ?_, fun h => (by simp at h), fun w hw => ?_⟩
        · by_cases hu : u = (a r).toNat
          · subst hu
            simp only [upd_same, hsz]
            refine ⟨by omega, fun h => by omega, fun j hj => ?_⟩
            by_cases hjr : j < r
            · constructor
              · intro h; exact absurd (by rw [hu0] at h; exact h) (hnew j hjr)
              · intro h; omega
            · have : j = r := by omega
              subst this
              constructor
              · intro _; omega
              · intro _; exact hu0.symm
          · simp only [upd_ne _ _ hu]
            obtain ⟨hb', hz', hiff'⟩ := hU u
            refine ⟨by omega, hz', fun j hj => ?_⟩
            by_cases hjr : j < r
            · exact hiff' j hjr
            · have : j = r := by omega
              subst this
              constructor
              · intro h; exact absurd (by rw [← hu0] at h; exact_mod_cast h.symm) hu
              · intro h; omega
        · simp only at hw
          cases hw
          exact ⟨h0, r, by omega, rfl, fun i h1 h2 => by omega⟩
    · rw [if_neg h0]
      refine ⟨fun u => ?_, fun hl j hj => ?_, fun w hw => ?_⟩
      · obtain ⟨hb, hz, hiff⟩ := hU u
        refine ⟨by omega, hz, fun j hj => ?_⟩
        by_cases hjr : j < r
        · exact hiff j hjr
        · have : j = r := by omega
          subst this
          constructor
          · intro h; omega
          · intro h; omega
      · by_cases hjr : j < r
        · exact hN hl j hjr
        · have : j = r := by omega
          subst this; omega
      · obtain ⟨hw0, j, hj, hja, hneg⟩ := hS w hw
        refine ⟨hw0, j, by omega, hja, fun i h1 h2 => ?_⟩
        by_cases hir : i < r
        · exact hneg i h1 hir
        · have : i = r := by omega
          subst this; omega

theorem lastNN_ge {n : Nat} {a : Nat → Int} (hv : Valid n a) :
    ∀ r, r ≤ n → ∀ j < r, 0 ≤ a j → a j ≤ lastNN a r
  | 0, _, j, hj, _ => by omega
  | r + 1, hr, j, hj, hj0 => by
    simp only [lastNN]
    by_cases h0 : 0 ≤ a r
    · rw [if_pos h0]
      by_cases hjr : j = r
      · subst hjr; exact Int.le_refl _
      · exact (hv r (by omega) h0).1 j (by omega) hj0
    · rw [if_neg h0]
      by_cases hjr : j = r
      · subst hjr; omega
      · exact lastNN_ge hv r (by omega) j (by omega) hj0

/-- **The sorted cache is right** for every value, for a column `validateOrder` accepts. -/
theorem sorted_spec {n : Nat} {a : Nat → Int} (hv : Valid n a) (v : Int) :
    (sortedSlice n a v).1 + (sortedSlice n a v).2 ≤ n ∧
    ((sortedSlice n a v).2 = 0 → (sortedSlice n a v).1 = 0) ∧
    ∀ j < n, ((0 ≤ v ∧ a j = v) ↔ (sortedSlice n a v).1 ≤ j ∧ j < (sortedSlice n a v).1 + (sortedSlice n a v).2) := by
  obtain ⟨hU, -, -⟩ := scRun_inv hv n (Nat.le_refl _)
  simp only [sortedSlice]
  by_cases hc : v < 0 ∨ (lastNN a n + 1).toNat ≤ v.toNat
  · rw [if_pos hc]
    refine ⟨by simp, fun _ => rfl, fun j hj => ⟨fun ⟨h0, hja⟩ => ?_, fun h => by simp at h⟩⟩
    rcases hc with hc | hc
    · omega
    · have := lastNN_ge hv n (Nat.le_refl _) j hj (by omega)
      omega
  · rw [if_neg hc]
    have h0 : 0 ≤ v := by omega
    obtain ⟨hb, hz, hiff⟩ := hU v.toNat
    have hv' : ((v.toNat : Nat) : Int) = v := Int.toNat_of_nonneg h0
    refine ⟨hb, hz, fun j hj => ?_⟩
    rw [← hiff j hj, hv']
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h0, h⟩

/-! ## The unsorted cache (`updateCacheEntryUnsorted`, :175-206) -/

/-- `valuesUnsorted[pos]` (insertion order before the final `std::sort`), `groups[pos]`
and its size. -/
structure UC where
  vals : List Int
  groups : Nat → List Nat
  gsize : Nat

def ucStep (s : UC) (r : Nat) (v : Int) : UC :=
  if 0 ≤ v then
    { vals := if v ∈ s.vals then s.vals else s.vals ++ [v],
      groups := upd s.groups v.toNat (s.groups v.toNat ++ [r]),
      gsize := max s.gsize (v.toNat + 1) }
  else s

def ucRun (a : Nat → Int) : Nat → UC
  | 0 => ⟨[], fun _ => [], 0⟩
  | r + 1 => ucStep (ucRun a r) r (a r)

/-- `values[values.size() - 1]` after `std::sort`: the maximum. -/
def maxOf (l : List Int) : Int := l.foldl max (-1)

/-- `SliceInfoUnsortedPtr::getSliceFor` (:68-78); `none`: `(*groups)[value]` out of bounds. -/
def unsortedSlice (s : UC) (v : Int) : Option (List Nat) :=
  if s.vals = [] then some []
  else if maxOf s.vals < v then some []
  else if v < 0 then none
  else if v.toNat < s.gsize then some (s.groups v.toNat) else none

/-- The rows `< r` holding `v`, in row order. -/
def rowsUpTo (a : Nat → Int) : Nat → Int → List Nat
  | 0, _ => []
  | r + 1, v => rowsUpTo a r v ++ (if a r = v then [r] else [])

theorem foldl_max_ge (l : List Int) : ∀ (i : Int), i ≤ l.foldl max i := by
  induction l with
  | nil => intro i; exact Int.le_refl _
  | cons x xs ih => intro i; simp only [List.foldl]; have := ih (max i x); omega

theorem le_maxOf_aux (l : List Int) : ∀ (i : Int) (x : Int), x ∈ l → x ≤ l.foldl max i := by
  induction l with
  | nil => intro i x h; simp at h
  | cons y ys ih =>
    intro i x h
    simp only [List.foldl]
    rcases List.mem_cons.mp h with rfl | h
    · have := foldl_max_ge ys (max i x); omega
    · exact ih _ x h

theorem maxOf_append (l : List Int) (v : Int) : maxOf (l ++ [v]) = max (maxOf l) v := by
  simp [maxOf, List.foldl_append]

def UCInv (a : Nat → Int) (r : Nat) (s : UC) : Prop :=
  (∀ u : Nat, s.groups u = rowsUpTo a r u) ∧
  (∀ x, x ∈ s.vals ↔ 0 ≤ x ∧ ∃ j < r, a j = x) ∧
  maxOf s.vals + 1 = s.gsize

theorem rowsUpTo_neg (a : Nat → Int) : ∀ r (v : Int), (∀ j < r, a j ≠ v) → rowsUpTo a r v = []
  | 0, _, _ => rfl
  | r + 1, v, h => by
    simp only [rowsUpTo, rowsUpTo_neg a r v (fun j hj => h j (by omega)), if_neg (h r (by omega))]
    rfl

theorem ucRun_inv (a : Nat → Int) : ∀ r, UCInv a r (ucRun a r)
  | 0 => ⟨fun u => rfl, fun x => by simp [ucRun], by simp [ucRun, maxOf]⟩
  | r + 1 => by
    obtain ⟨hg, hm, hs⟩ := ucRun_inv a r
    simp only [ucRun, ucStep]
    generalize ucRun a r = s at hg hm hs
    by_cases h0 : 0 ≤ a r
    · rw [if_pos h0]
      have hu0 : ((a r).toNat : Int) = a r := Int.toNat_of_nonneg h0
      refine ⟨fun u => ?_, fun x => ?_, ?_⟩
      · simp only [rowsUpTo]
        by_cases hu : u = (a r).toNat
        · subst hu; simp only [upd_same, hg, hu0, if_true]
        · simp only [upd_ne _ _ hu, hg]
          rw [if_neg (fun e => hu (by omega))]
          simp
      · by_cases hin : a r ∈ s.vals
        · rw [if_pos hin, hm]
          constructor
          · rintro ⟨hx, j, hj, hja⟩; exact ⟨hx, j, by omega, hja⟩
          · rintro ⟨hx, j, hj, hja⟩
            by_cases hjr : j = r
            · subst hjr; exact (hm _).mp (hja ▸ hin)
            · exact ⟨hx, j, by omega, hja⟩
        · rw [if_neg hin, List.mem_append, hm]
          constructor
          · rintro (⟨hx, j, hj, hja⟩ | h)
            · exact ⟨hx, j, by omega, hja⟩
            · simp at h; subst h; exact ⟨h0, r, by omega, rfl⟩
          · rintro ⟨hx, j, hj, hja⟩
            by_cases hjr : j = r
            · subst hjr; right; simp [hja]
            · left; exact ⟨hx, j, by omega, hja⟩
      · by_cases hin : a r ∈ s.vals
        · rw [if_pos hin]
          have := le_maxOf_aux s.vals (-1) _ hin
          simp only [maxOf] at hs ⊢
          rcases Nat.le_total s.gsize ((a r).toNat + 1) with hle | hle
          · rw [Nat.max_eq_right hle]; omega
          · rw [Nat.max_eq_left hle]; omega
        · dsimp only
          rw [if_neg hin, maxOf_append, Int.max_def]
          rcases Nat.le_total s.gsize ((a r).toNat + 1) with hle | hle
          · rw [Nat.max_eq_right hle]; split <;> omega
          · rw [Nat.max_eq_left hle]; split <;> omega
    · rw [if_neg h0]
      refine ⟨fun u => ?_, fun x => ?_, hs⟩
      · simp only [rowsUpTo, hg]
        rw [if_neg (by omega)]; simp
      · rw [hm]
        constructor
        · rintro ⟨hx, j, hj, hja⟩; exact ⟨hx, j, by omega, hja⟩
        · rintro ⟨hx, j, hj, hja⟩
          by_cases hjr : j = r
          · subst hjr; omega
          · exact ⟨hx, j, by omega, hja⟩

/-- **The unsorted cache is right for `v ≥ 0`**, for any column. -/
theorem unsorted_spec (n : Nat) (a : Nat → Int) (v : Int) (h0 : 0 ≤ v) :
    unsortedSlice (ucRun a n) v = some (rowsUpTo a n v) := by
  obtain ⟨hg, hm, hs⟩ := ucRun_inv a n
  have hv' : ((v.toNat : Nat) : Int) = v := Int.toNat_of_nonneg h0
  simp only [unsortedSlice]
  by_cases he : (ucRun a n).vals = []
  · rw [if_pos he]
    congr 1
    symm
    apply rowsUpTo_neg
    intro j hj hja
    have := (hm v).mpr ⟨h0, j, hj, hja⟩
    rw [he] at this; simp at this
  · rw [if_neg he]
    by_cases hlt : maxOf (ucRun a n).vals < v
    · rw [if_pos hlt]
      congr 1; symm
      apply rowsUpTo_neg
      intro j hj hja
      have := le_maxOf_aux _ (-1) v ((hm v).mpr ⟨h0, j, hj, hja⟩)
      simp only [maxOf] at hlt; omega
    · rw [if_neg hlt, if_neg (by omega), if_pos (by omega), hg, hv']

/-- **B1**: a negative value indexes `groups[-1]`: column `[0, 1, 0]`, value `-1`. The
value `5 > max` is handled (`some []`); the spec for `-1` is `some []`. -/
theorem unsorted_neg_oob :
    let a := IndexFind.col [0, 1, 0]
    unsortedSlice (ucRun a 3) (-1) = none ∧ unsortedSlice (ucRun a 3) 5 = some [] ∧
    unsortedSlice (ucRun a 3) 0 = some [0, 2] := by decide

/-! ## `sliceBy` on filtered tables -/

/-- Sorted lists (selections are sorted: gandiva selections, `lower_bound` assumes it). -/
abbrev Sorted (l : List Nat) : Prop := l.Pairwise (· ≤ ·)

theorem dropWhile_of_all (b : Nat) : ∀ (l : List Nat), (∀ x ∈ l, b ≤ x) → l.dropWhile (· < b) = l
  | [], _ => rfl
  | x :: xs, h => by
    have : ¬ x < b := by have := h x (by simp); omega
    simp [List.dropWhile, this]

theorem takeWhile_sorted (b : Nat) : ∀ (l : List Nat), Sorted l →
    l.takeWhile (· < b) = l.filter (· < b)
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    by_cases hx : x < b
    · simp [List.takeWhile, List.filter, hx, takeWhile_sorted b xs h2]
    · have : xs.filter (· < b) = [] := List.filter_eq_nil_iff.mpr (fun y hy => by
        have := h1 y hy; simp; omega)
      simp [List.takeWhile, List.filter, hx, this]

/-- `sliceSelection` (ASoA.cxx:58-70), in global row numbers: the selected rows between the
two `lower_bound`s. -/
def sliceSel (sel : List Nat) (o c : Nat) : List Nat :=
  (sel.dropWhile (· < o)).takeWhile (· < o + c)

theorem sliceSel_eq (sel : List Nat) (hs : Sorted sel) (o c : Nat) :
    sliceSel sel o c = sel.filter (fun j => o ≤ j ∧ j < o + c) := by
  induction sel with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    by_cases hx : x < o
    · have : ¬ (o ≤ x ∧ x < o + c) := by omega
      simp only [sliceSel, List.dropWhile, hx, decide_true] at ih ⊢
      rw [ih h2]
      simp [List.filter, this]
    · simp only [sliceSel, List.dropWhile, hx, decide_false]
      rw [takeWhile_sorted _ _ hs]
      simp only [List.filter]
      have hall : ∀ y ∈ xs, o ≤ y := fun y hy => by have := h1 y hy; omega
      have : xs.filter (fun j => decide (j < o + c)) = xs.filter (fun j => decide (o ≤ j ∧ j < o + c)) :=
        List.filter_congr (fun y hy => by have := hall y hy; simp; omega)
      by_cases hxc : x < o + c
      · simp [hxc, show o ≤ x by omega, this]
      · simp [hxc, this]

/-- `doFilteredSliceBy` / `doFilteredSliceByCached` (ASoA.h:1602-1611, :1629-1635) with
`prepareFilteredSlice` (:1583-1599): the selected rows of the slice. -/
def filteredSlice (n : Nat) (a : Nat → Int) (sel : List Nat) (v : Int) : List Nat :=
  if n ≤ (sortedSlice n a v).1 then [] else sliceSel sel (sortedSlice n a v).1 (sortedSlice n a v).2

/-- **Filtered sorted slice**: exactly the selected rows holding `v`. -/
theorem filteredSlice_spec {n : Nat} {a : Nat → Int} (hv : Valid n a) {sel : List Nat}
    (hs : Sorted sel) (hr : ∀ j ∈ sel, j < n) (v : Int) :
    filteredSlice n a sel v = sel.filter (fun j => 0 ≤ v ∧ a j = v) := by
  obtain ⟨hb, hz, hiff⟩ := sorted_spec hv v
  simp only [filteredSlice]
  generalize sortedSlice n a v = oc at hb hz hiff ⊢
  obtain ⟨o, c⟩ := oc
  simp only at hb hz hiff ⊢
  · by_cases ho : n ≤ o
    · rw [if_pos ho]
      symm
      apply List.filter_eq_nil_iff.mpr
      intro j hj hjv
      have := (hiff j (hr j hj)).mp (by simpa using hjv)
      have := hr j hj
      omega
    · rw [if_neg ho, sliceSel_eq sel hs]
      apply List.filter_congr
      intro j hj
      have := hiff j (hr j hj)
      simp only [decide_eq_decide]
      exact this.symm

/-- `sliceBy(PresliceUnsorted)` on a filtered table (:1544-1553 with
`intersectWithSelection`, :3761-3769), for `v ≥ 0`: the group, intersected with the
selection (`std::set_intersection` of sorted lists = the group's rows that are selected). -/
theorem unsortedFiltered_spec (n : Nat) (a : Nat → Int) (sel : List Nat) (v : Int) (h0 : 0 ≤ v) :
    (unsortedSlice (ucRun a n) v).map (fun g => g.filter (· ∈ sel)) =
      some ((rowsUpTo a n v).filter (· ∈ sel)) := by
  rw [unsorted_spec n a v h0]; rfl

/-! ## `GroupSlicer` -/

/-- `rawSlice(offset, offset + count - 1)` (GroupSlicer.h:255, ASoA.h:2177-2180) in `uint64_t`:
the size `end - start + 1` is `count`, also for `count = 0`. -/
theorem rawSlice_count (o c : Nat) (h : o + c < 2 ^ 64) :
    (((o + c + (2 ^ 64 - 1)) % 2 ^ 64 + 2 ^ 64 - o) % 2 ^ 64 + 1) % 2 ^ 64 = c := by
  omega

/-- The filtered sorted associated table (GroupSlicer.h:202-236) for the grouping elements
`gs`, from the cursor `rest` (`starts[index]`, a suffix of the selection). -/
def gsFiltered (slice : Int → Nat × Nat) : List Nat → List Nat → List (List Nat)
  | _, [] => []
  | rest, g :: gs =>
    let oc := slice (g : Int)
    let start := rest.dropWhile (· < oc.1)
    start.takeWhile (· < oc.1 + oc.2) :: gsFiltered slice (start.dropWhile (· < oc.1 + oc.2)) gs

theorem dropWhile_dropWhile (b o : Nat) (hbo : b ≤ o) :
    ∀ (l : List Nat), (l.dropWhile (· < b)).dropWhile (· < o) = l.dropWhile (· < o)
  | [] => rfl
  | x :: xs => by
    by_cases hx : x < b
    · simp only [List.dropWhile, hx, decide_true, show x < o by omega]
      exact dropWhile_dropWhile b o hbo xs
    · simp only [List.dropWhile, hx, decide_false]

theorem sorted_dropWhile (b : Nat) : ∀ (l : List Nat), Sorted l → Sorted (l.dropWhile (· < b))
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    by_cases hx : x < b
    · simp only [List.dropWhile, hx, decide_true]
      exact sorted_dropWhile b xs (List.pairwise_cons.mp h).2
    · simp only [List.dropWhile, hx, decide_false]; exact h

/-- **`GroupSlicer` on a filtered sorted associated table**: visiting the grouping elements in
increasing order (the grouping table's rows, or its sorted selection), the `starts` cursor
gives every group exactly its selected rows. -/
theorem groupSlicer_sorted_spec {n : Nat} {a : Nat → Int} (hv : Valid n a) (sel : List Nat)
    (hs : Sorted sel) (hr : ∀ j ∈ sel, j < n) :
    ∀ (gs : List Nat) (b : Nat), gs.Pairwise (· < ·) →
      (∀ g ∈ gs, ∀ j < n, a j = (g : Int) → b ≤ j) →
      gsFiltered (sortedSlice n a) (sel.dropWhile (· < b)) gs =
        gs.map (fun (g : Nat) => sel.filter (fun j => a j = (g : Int)))
  | [], _, _, _ => rfl
  | g :: gs, b, hgs, hb => by
    obtain ⟨hlt, hgs'⟩ := List.pairwise_cons.mp hgs
    obtain ⟨hoc, hz, hiff⟩ := sorted_spec hv (g : Int)
    simp only [gsFiltered, List.map_cons]
    generalize hsl : sortedSlice n a (g : Int) = oc at hoc hz hiff
    obtain ⟨o, c⟩ := oc
    simp only at hoc hz hiff ⊢
    by_cases hc : c = 0
    · have ho := hz hc
      subst hc; subst ho
      have hnone : ∀ j < n, a j ≠ (g : Int) := fun j hj hja => by
        have := (hiff j hj).mp ⟨by omega, hja⟩; omega
      have hd : (sel.dropWhile (· < b)).dropWhile (· < 0) = sel.dropWhile (· < b) :=
        dropWhile_of_all 0 _ (fun x _ => Nat.zero_le x)
      rw [hd]
      congr 1
      · have : (sel.dropWhile (· < b)).takeWhile (· < 0 + 0) = [] := by
          cases h : sel.dropWhile (· < b) with
          | nil => rfl
          | cons x xs => simp [List.takeWhile]
        rw [this]
        symm
        exact List.filter_eq_nil_iff.mpr (fun j hj => by simpa using hnone j (hr j hj))
      · rw [dropWhile_of_all 0 _ (fun x _ => Nat.zero_le x)]
        exact groupSlicer_sorted_spec hv sel hs hr gs b hgs' (fun g' hg' => hb g' (by simp [hg']))
    · -- the group is the range [o, o + c), and b ≤ o
      have hon : o < n := by omega
      have hog : a o = (g : Int) := ((hiff o hon).mpr ⟨Nat.le_refl _, by omega⟩).2
      have hbo : b ≤ o := hb g (by simp) o hon hog
      rw [dropWhile_dropWhile b o hbo]
      congr 1
      · rw [show (sel.dropWhile (· < o)).takeWhile (· < o + c) = sliceSel sel o c from rfl,
          sliceSel_eq sel hs]
        apply List.filter_congr
        intro j hj
        have := hiff j (hr j hj)
        simp only [decide_eq_decide]
        constructor
        · intro h; exact (this.mpr h).2
        · intro h; exact this.mp ⟨by omega, h⟩
      · rw [dropWhile_dropWhile o (o + c) (by omega)]
        apply groupSlicer_sorted_spec hv sel hs hr gs (o + c) hgs'
        intro g' hg' j hj hja
        have hgg : g < g' := hlt g' hg'
        refine Classical.byContradiction fun hlt' => ?_
        -- a row of g at or after j would put g' before g
        have hrow : o + c - 1 < n := by omega
        have hrowg : a (o + c - 1) = (g : Int) := ((hiff (o + c - 1) hrow).mpr ⟨by omega, by omega⟩).2
        have := valid_sorted hv j (o + c - 1) (by omega) hrow (by rw [hja]; omega) (by rw [hrowg]; omega)
        rw [hja, hrowg] at this
        omega

/-- The grouping positions `0..G-1`, from the start of the selection. -/
theorem groupSlicer_sorted_all {n : Nat} {a : Nat → Int} (hv : Valid n a) (sel : List Nat)
    (hs : Sorted sel) (hr : ∀ j ∈ sel, j < n) (G : Nat) :
    gsFiltered (sortedSlice n a) sel (List.range G) =
      (List.range G).map (fun (g : Nat) => sel.filter (fun j => a j = (g : Int))) := by
  have := groupSlicer_sorted_spec hv sel hs hr (List.range G) 0 List.pairwise_lt_range
    (fun _ _ j _ _ => Nat.zero_le j)
  rwa [dropWhile_of_all 0 sel (fun x _ => Nat.zero_le x)] at this

/-- A `SmallGroups` argument's selection: `none` = no filter (`info.selection == nullptr`),
`some s` = the rows the filter selected. `GroupSlicer` sees only the span (`getSpan`). -/
def span (sel : Option (List Nat)) : List Nat := sel.getD []

/-- `prepareArgument` for `SmallGroups` (GroupSlicer.h:168-200), `applyFilters = true`. -/
def smallGroupsDev (grp : List Nat) (sel : Option (List Nat)) : List Nat :=
  if span sel = [] then grp else grp.filter (· ∈ span sel)

/-- What it should be. -/
def smallGroupsSpec (grp : List Nat) (sel : Option (List Nat)) : List Nat :=
  match sel with
  | none => grp
  | some s => grp.filter (· ∈ s)

/-- Right when there is no filter, or when the filter selects something. -/
theorem smallgroups_ok (grp : List Nat) (sel : Option (List Nat)) (h : sel = none ∨ span sel ≠ []) :
    smallGroupsDev grp sel = smallGroupsSpec grp sel := by
  rcases h with h | h
  · subst h; simp [smallGroupsDev, smallGroupsSpec, span]
  · cases sel with
    | none => simp [smallGroupsDev, smallGroupsSpec, span]
    | some s =>
      simp only [span, Option.getD_some] at h
      have h' : span (some s) ≠ [] := h
      unfold smallGroupsDev
      rw [if_neg h']
      rfl

/-- **B2**: a filter that selects no row in this DF: every group gets all its rows. Column
`[0, 0, 1]` (unsorted cache), group 0, filter selecting nothing. -/
theorem smallgroups_empty_filter :
    let a := IndexFind.col [0, 0, 1]
    (unsortedSlice (ucRun a 3) 0).map (fun g => smallGroupsDev g (some [])) = some [0, 1] ∧
    (unsortedSlice (ucRun a 3) 0).map (fun g => smallGroupsSpec g (some [])) = some [] := by
  decide

end Slicing
