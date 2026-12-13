import DplLean.IndexFind
import DplLean.Chunked

/-!
# Index building: `IndexBuilder::materialize` and its column builders

`Framework/Core/src/AnalysisHelpers.cxx:47-78` (`IndexBuilder::materialize`, remote/dev
e0117406d359), `:19-45` (`makeBuilders`, `resetBuilders`), and the builders of
`Framework/Core/src/IndexBuilderHelpers.cxx` (dev; the fixed cursor searches of ktf's
local commit aeaf24271700 are `IndexFind.find` / `advance`).

An index table has one row per row `r` of its first table (`tables[0]`). The key of row
`r` is `r` itself (`counter` mode: the first table is the Key table) or the value of
the first table's index-to-Key column at `r` (`keyIndex` mode, read through a
`ChunkedArrayIterator`, `Chunked.reads_fix`). Every other source table `i` has an
index-to-Key column and a builder by the kind of its index column in the index table
(`getIndexKind`, AnalysisHelpers.h:279-298):

* `SingleBuilder` (`int`): the row of the source holding the key, or `-1`;
* `SliceBuilder` (`int[2]`): the first and last row holding the key, or `[-1, -1]`;
  it searches the distinct values of arrow `value_counts` (in order of first occurrence)
  and sums the counts of the values before the one found (`fill`, dev :208-220);
* `ArrayBuilder` (`std::vector<int>`): all rows holding the key (`preFind` builds a
  `mIndices[value]` list per value, dev :305-333).

For each row `r`, `materialize` calls `find(key)` on **every** builder (`found &=
builder.find(idx)`, :65, so every cursor moves), and then, unless the table is
Exclusive and some builder did not find the key, `fill` on every builder (:67-70). So a
Sparse table has one row per row of the first table, with `-1` / `[-1, -1]` / `[]`
where a source has no row for the key; an Exclusive table drops the row instead.

The builders live as long as the index-builder device (`Builder::builders`,
AnalysisHelpers.cxx:213-223, captured by `indexBuilderCallback`): the first DF makes them
(`makeBuilders`), every later DF calls `resetBuilders`, i.e. each builder's `reset`.

## Results

* `materialize_spec` (**the fixed index builder is correct**): with the cursor searches of
  aeaf24271700, for keys that are `≥ 0` and non-decreasing (`counter` mode always;
  `keyIndex` mode when the first table's index column is sorted with no `-1` rows), and
  source columns as `validateOrder` accepts them (non-negative values in increasing order,
  each value in one contiguous block; `-1` rows anywhere, in one block per value for a
  `SliceBuilder` source), the output of the first DF satisfies `OutOk`: Sparse: one row per
  key, Exclusive: exactly the keys present in every source; each cell references exactly
  the rows holding the key (`CellOk`: Single: the last such row or `-1`; Slice: the first
  and last, and every row between holds the key; Array: the list of all such rows).
* **A1, `ArrayBuilder::reset` clears what it has just computed** (dev :268-278: `preFind()`
  fills `mValues`/`mIndices`, then `mValues.clear(); mIndices.clear();`). From the second
  DF on, `find` is always false: `array_reset_empty`, `array_df2` (`decide`): a Sparse
  `*Multi` index table (`MatchedBCCollisionsSparseMulti`, BCId + CollisionIds) gets `[]`
  for every BC, an Exclusive one (`MatchedBCCollisionsExclusiveMulti`) is empty. The same
  ordering bug was fixed for `SliceBuilder` in 34d96168b97b ("fix for slice index builder
  resetting its caches in a wrong order"); fix: clear before `preFind`.
* **A2, `SliceBuilder` with a value in two or more separate blocks** (the open item of
  idxfind): `value_counts` merges the blocks, so the offsets of the groups after the first
  block are shifted. `slice_neg_blocks` (`decide`): column `[-1, 4, 4, -1, 8]`, key 4:
  `[2, 3]` (row 3 is `-1`, row 1 is missed); right: `[1, 2]`. `validateOrder` rejects such a
  column, but nothing validates the source columns of an index builder.
  **Fix** (`sliceFix`, `sliceFix_spec`): find the first row `≥ key` with the row cursor of
  `SingleBuilder` (`advance`), and the last row by scanning on (`extend`), keeping the
  cursor on the first row: `[first, last]` is exactly the rows holding the key for
  non-negative sorted columns with one block per value; it needs no `value_counts` and no
  per-row sum of counts (`IndexCost`).
* `neg_key_matches` (`decide`): a key of `-1` (a first-table row with no Key) is looked up
  like any other and matches a `-1` row of a source (Single) — reported by idxfind, kept here
  as a trace; `materialize_spec` assumes keys `≥ 0`.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace IndexBuild
open IndexFind

/-! ## Columns, runs, `value_counts` -/

/-- Rows of a list holding `k`, numbered from `i`. -/
def rowsFrom (k : Int) : Nat → List Int → List Nat
  | _, [] => []
  | i, x :: xs => if x = k then i :: rowsFrom k (i + 1) xs else rowsFrom k (i + 1) xs

/-- All rows of `l` holding `k`, in increasing order. -/
def rowsOf (l : List Int) (k : Int) : List Nat := rowsFrom k 0 l

theorem rowsFrom_nil_of_not_mem (k : Int) : ∀ (i : Nat) (l : List Int), k ∉ l → rowsFrom k i l = []
  | _, [], _ => rfl
  | i, x :: xs, h => by
    have hx : x ≠ k := fun e => h (by simp [e])
    have hxs : k ∉ xs := fun e => h (by simp [e])
    simp [rowsFrom, hx, rowsFrom_nil_of_not_mem k (i + 1) xs hxs]

theorem mem_iff_col {l : List Int} {k : Int} : k ∈ l ↔ ∃ i, i < l.length ∧ col l i = k := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, by simp [col, List.getD, hi, h]⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, by simpa [col, List.getD, hi] using h⟩

/-- Non-negative values in increasing order (`-1` rows anywhere). -/
def NS (n : Nat) (a : Nat → Int) : Prop :=
  ∀ i j, i ≤ j → j < n → 0 ≤ a i → 0 ≤ a j → a i ≤ a j

/-- Each value in one contiguous block. -/
def Grouped (n : Nat) (a : Nat → Int) : Prop :=
  ∀ i m j, i < m → m < j → j < n → a i = a j → a m = a i

/-- A column given as runs `(value, count)`. -/
def expand : List (Int × Nat) → List Int
  | [] => []
  | (v, c) :: rs => List.replicate c v ++ expand rs

/-- `arrow::compute` `value_counts`: the distinct values in order of first occurrence and
their counts (fuel-structured so that `decide` can run it). -/
def vcF : Nat → List Int → List (Int × Nat)
  | 0, _ => []
  | _, [] => []
  | f + 1, x :: xs => (x, xs.count x + 1) :: vcF f (xs.filter (· ≠ x))

def valueCounts (l : List Int) : List (Int × Nat) := vcF l.length l

theorem vcF_fuel : ∀ (f g : Nat) (l : List Int), l.length ≤ f → l.length ≤ g → vcF f l = vcF g l
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, [], _, _ => by simp [vcF]
  | 0, _, _ :: _, h, _ => by simp at h
  | _ + 1, 0, [], _, _ => by simp [vcF]
  | _, 0, _ :: _, _, h => by simp at h
  | _ + 1, _ + 1, [], _, _ => by simp [vcF]
  | f + 1, g + 1, x :: xs, hf, hg => by
    simp only [vcF]
    have := List.length_filter_le (fun y => decide (y ≠ x)) xs
    simp at hf hg
    rw [vcF_fuel f g _ (by omega) (by omega)]

theorem filter_ne_of_not_mem (x : Int) (l : List Int) (h : x ∉ l) : l.filter (· ≠ x) = l :=
  List.filter_eq_self.mpr (fun y hy => by
    simp only [decide_eq_true_eq]; intro e; exact h (e ▸ hy))

theorem count_not_mem (x : Int) (l : List Int) (h : x ∉ l) : l.count x = 0 :=
  List.count_eq_zero.mpr h

theorem mem_expand {v : Int} : ∀ {rs : List (Int × Nat)}, v ∈ expand rs → v ∈ rs.map Prod.fst
  | [], h => by simp [expand] at h
  | (w, c) :: rs, h => by
    simp only [expand, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨-, rfl⟩ | h
    · simp
    · simp [mem_expand h]

/-- **`value_counts` of a column with one block per value is its run list.** -/
theorem valueCounts_expand : ∀ (rs : List (Int × Nat)), (rs.map Prod.fst).Nodup →
    (∀ p ∈ rs, 0 < p.2) → valueCounts (expand rs) = rs
  | [], _, _ => by simp [valueCounts, expand, vcF]
  | (v, c) :: rs, hnd, hpos => by
    have hc : 0 < c := hpos (v, c) (by simp)
    have hv : v ∉ rs.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hv' : v ∉ expand rs := fun h => hv (mem_expand h)
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have hfilt : (List.replicate c' v ++ expand rs).filter (· ≠ v) = expand rs := by
      rw [List.filter_append]
      have : (List.replicate c' v).filter (· ≠ v) = [] := by
        simp [List.filter_eq_nil_iff]
      rw [this, filter_ne_of_not_mem v _ hv']
      rfl
    have hcount : (List.replicate c' v ++ expand rs).count v = c' := by
      rw [List.count_append, List.count_replicate_self, count_not_mem v _ hv', Nat.add_zero]
    show vcF (List.replicate (c' + 1) v ++ expand rs).length (List.replicate (c' + 1) v ++ expand rs) = _
    simp only [List.replicate_succ, List.cons_append, List.length_cons]
    simp only [vcF]
    rw [hfilt, hcount]
    have ih := valueCounts_expand rs (List.nodup_cons.mp hnd).2
      (fun p hp => hpos p (by simp [hp]))
    unfold valueCounts at ih
    rw [vcF_fuel _ (expand rs).length _ (by simp) (Nat.le_refl _), ih]

/-! ## The builders (fixed cursor searches of aeaf24271700) -/

inductive Kind
  | single
  | slice
  | array
  deriving DecidableEq, Repr

/-- A source table: the kind of its index column and its index-to-Key column. -/
structure Src where
  kind : Kind
  col : List Int
  deriving DecidableEq, Repr

/-- One cell of an index row (`Append(row)`, `AppendValues(data, 2)`, list). -/
inductive Cell
  | single (r : Int)
  | slice (first last : Int)
  | array (rows : List Nat)
  deriving DecidableEq, Repr

/-- The distinct values (`mValues`) and counts (`mCounts`) of `preSlice` (dev :232-249). -/
def sVals (l : List Int) : List Int := (valueCounts l).map Prod.fst
def sCnts (l : List Int) : List Nat := (valueCounts l).map Prod.snd

/-- `preFind` (dev :305-333): `mValues` = the non-negative values (with repetitions;
sorted, which does not matter to `std::find`), `mIndices[v]` = the rows holding `v`. -/
structure ArrayIdx where
  values : List Int
  indices : Int → List Nat

def preFind (l : List Int) : ArrayIdx := ⟨l.filter (0 ≤ ·), fun v => rowsOf l v⟩

/-- `ArrayBuilder::reset` on dev (:268-278): `preFind()` then `mValues.clear();
mIndices.clear();`. -/
def arrayReset (_ : List Int) : ArrayIdx := ⟨[], fun _ => []⟩

/-- The `ArrayBuilder` contents: `makeBuilders` on the first DF, `reset` afterwards. -/
def arrayIdx (fresh : Bool) (l : List Int) : ArrayIdx := if fresh then preFind l else arrayReset l

/-- `find(idx)`: the new cursor and the result. Single (aeaf24271700 :113-123): advance over
smaller rows, then over the following rows holding the key. Slice (:178-185): advance over
smaller distinct values. Array (dev :280-283): `std::find(mValues, idx)`. -/
def findS (fresh : Bool) (s : Src) (k : Int) (cur : Nat) : Nat × Bool :=
  match s.kind with
  | .single =>
    let p := (find s.col.length (col s.col) k cur).1
    (p, decide (p < s.col.length ∧ col s.col p = k))
  | .slice =>
    let m := (sVals s.col).length
    let p := advance m (col (sVals s.col)) k m cur
    (p, decide (p < m ∧ col (sVals s.col) p = k))
  | .array => (cur, (arrayIdx fresh s.col).values.contains k)

/-- `fill(idx)`. Single (:125-136): the cursor's row if it holds the key, else `-1`. Slice
(dev :208-220): `data[0] = -1 + Σ counts[0..mValuePos) + 1`, `data[1] = data[0] +
counts[mValuePos] - 1`. Array (dev :285-293). -/
def fillS (fresh : Bool) (s : Src) (k : Int) (cur : Nat) : Cell :=
  match s.kind with
  | .single => if cur < s.col.length ∧ col s.col cur = k then .single cur else .single (-1)
  | .slice =>
    if cur < (sVals s.col).length ∧ col (sVals s.col) cur = k then
      let f : Int := (((sCnts s.col).take cur).sum : Nat)
      .slice f (f + ((sCnts s.col).getD cur 0 : Nat) - 1)
    else .slice (-1) (-1)
  | .array =>
    if (arrayIdx fresh s.col).values.contains k then .array ((arrayIdx fresh s.col).indices k)
    else .array []

/-- One row of `materialize` (:56-71): `find` on every builder, then `fill` on every builder
unless Exclusive and not found. Returns the new cursors and the output row, if any. -/
def matRow (fresh excl : Bool) (srcs : List Src) (r : Nat) (k : Int) (curs : List Nat) :
    List Nat × Option (Nat × List Cell) :=
  let fs := List.zipWith (fun s c => findS fresh s k c) srcs curs
  let curs' := fs.map Prod.fst
  if !excl || fs.all Prod.snd then
    (curs', some (r, List.zipWith (fun s c => fillS fresh s k c) srcs curs'))
  else (curs', none)

/-- `IndexBuilder::materialize` over the keys of the first table's rows `r, r+1, ...`. -/
def mat (fresh excl : Bool) (srcs : List Src) : Nat → List Int → List Nat →
    List (Nat × List Cell)
  | _, [], _ => []
  | r, k :: ks, curs =>
    match matRow fresh excl srcs r k curs with
    | (curs', none) => mat fresh excl srcs (r + 1) ks curs'
    | (curs', some row) => row :: mat fresh excl srcs (r + 1) ks curs'

/-- A whole DF: cursors start at 0 (constructor / `reset`). -/
def materialize (fresh excl : Bool) (srcs : List Src) (keys : List Int) : List (Nat × List Cell) :=
  mat fresh excl srcs 0 keys (srcs.map fun _ => 0)

/-! ## Specification -/

/-- Two lists related elementwise. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a b as bs} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

/-- What a cell must hold for key `k`. -/
def CellOk (s : Src) (k : Int) : Cell → Prop
  | .single r => s.kind = .single ∧
      ((r = -1 ∧ k ∉ s.col) ∨
       (0 ≤ r ∧ r < s.col.length ∧ col s.col r.toNat = k ∧
        ∀ j, r.toNat < j → j < s.col.length → col s.col j ≠ k))
  | .slice f l => s.kind = .slice ∧
      ((f = -1 ∧ l = -1 ∧ k ∉ s.col) ∨
       (0 ≤ f ∧ f ≤ l ∧ l < s.col.length ∧
        ∀ j, j < s.col.length → (col s.col j = k ↔ f ≤ j ∧ j ≤ l)))
  | .array rs => s.kind = .array ∧ rs = rowsOf s.col k

/-- The output of a DF: Sparse keeps every row, Exclusive the rows whose key every source
holds; the first component is the self index. -/
def OutOk (excl : Bool) (srcs : List Src) : Nat → List Int → List (Nat × List Cell) → Prop
  | _, [], out => out = []
  | r, k :: ks, out =>
    if excl = true ∧ ¬ (∀ s ∈ srcs, k ∈ s.col) then OutOk excl srcs (r + 1) ks out
    else ∃ cells rest, out = (r, cells) :: rest ∧ All2 (fun s c => CellOk s k c) srcs cells ∧
      OutOk excl srcs (r + 1) ks rest

/-- The source columns as `validateOrder` accepts them. -/
def SrcOk (s : Src) : Prop :=
  match s.kind with
  | .single => NS s.col.length (col s.col) ∧ Grouped s.col.length (col s.col)
  | .slice => ∃ rs : List (Int × Nat), s.col = expand rs ∧ (rs.map Prod.fst).Nodup ∧
      (∀ p ∈ rs, 0 < p.2) ∧ NS (rs.map Prod.fst).length (col (rs.map Prod.fst))
  | .array => True

/-! ## Proofs -/

/-- `extend` never moves on a list without equal neighbours. -/
theorem extend_id (n : Nat) (a : Nat → Int) (q : Int) (h : ∀ i, i + 1 < n → a i ≠ a (i + 1)) :
    ∀ fuel pos, extend n a q fuel pos = pos
  | 0, _ => rfl
  | fuel + 1, pos => by
    simp only [extend]
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact h pos h1 (by rw [h2, h3])

theorem nodup_neighbours {l : List Int} (h : l.Nodup) :
    ∀ i, i + 1 < l.length → col l i ≠ col l (i + 1) := by
  intro i hi heq
  have h1 : col l i = l[i] := by simp [col, List.getD, show i < l.length by omega]
  have h2 : col l (i + 1) = l[i + 1] := by simp [col, List.getD, hi]
  rw [h1, h2] at heq
  exact List.pairwise_iff_getElem.mp h i (i + 1) (by omega) hi (by omega) heq

/-- The per-source invariant for the coming keys. -/
def SrcInv (s : Src) (cur : Nat) (k : Int) : Prop :=
  match s.kind with
  | .single => Inv s.col.length (col s.col) k cur
  | .slice => Inv (sVals s.col).length (col (sVals s.col)) k cur
  | .array => True

/-- `find_spec` exposes only the spec; the last-row property for a grouped column. -/
theorem find_last_grouped {n : Nat} {a : Nat → Int} (hg : Grouped n a) {q : Int} {pos p : Nat}
    (hp : (find n a q pos).2 = some p) : ∀ j, p < j → j < n → a j ≠ q := by
  obtain ⟨-, e2, e3⟩ := extend_spec n a q n (advance n a q n pos) (by omega)
  simp only [find] at hp
  by_cases hm : advance n a q n pos < n ∧ a (advance n a q n pos) = q
  · obtain ⟨e3a, e3b, -, e3d⟩ := e3 hm
    generalize he : extend n a q n (advance n a q n pos) = e at e3a e3b e3d hp
    rw [if_pos ⟨e3a, e3b⟩] at hp
    injection hp with hp
    subst hp
    intro j hj hjn hjq
    by_cases hj1 : j = e + 1
    · subst hj1; exact e3d hjn hjq
    · have := hg e (e + 1) j (by omega) (by omega) hjn (by rw [e3b, hjq])
      exact e3d (by omega) (by rw [this, e3b])
  · rw [e2 hm, if_neg hm] at hp
    cases hp

theorem single_step {s : Src} (hk : s.kind = .single) (hs : SrcOk s) {k : Int} (hk0 : 0 ≤ k)
    {cur : Nat} (hinv : SrcInv s cur k) (fresh : Bool) :
    (findS fresh s k cur).2 = decide (k ∈ s.col) ∧ CellOk s k (fillS fresh s k (findS fresh s k cur).1) ∧
      ∀ k', k ≤ k' → SrcInv s (findS fresh s k cur).1 k' := by
  simp only [SrcOk, hk] at hs
  simp only [SrcInv, hk] at hinv
  obtain ⟨hns, hg⟩ := hs
  have hok : Ok s.col.length (col s.col) k := ok_of_sorted_nonneg hns hk0
  obtain ⟨hspec, hnext⟩ := find_spec hok hinv
  have hlast := @find_last_grouped _ _ hg k cur
  have hr : (find s.col.length (col s.col) k cur).2 =
      if (find s.col.length (col s.col) k cur).1 < s.col.length ∧
        col s.col (find s.col.length (col s.col) k cur).1 = k
      then some (find s.col.length (col s.col) k cur).1 else none := rfl
  rw [hr] at hspec hlast
  have hfs : findS fresh s k cur = ((find s.col.length (col s.col) k cur).1,
      decide ((find s.col.length (col s.col) k cur).1 < s.col.length ∧
        col s.col (find s.col.length (col s.col) k cur).1 = k)) := by
    simp only [findS, hk]
  rw [hfs]
  simp only [fillS, SrcInv, hk]
  generalize (find s.col.length (col s.col) k cur).1 = p at hspec hnext hlast ⊢
  refine ⟨?_, ?_, fun k' hk' => hnext k' hk'⟩
  · by_cases hm : p < s.col.length ∧ col s.col p = k
    · simp only [hm, decide_true]
      exact (decide_eq_true (mem_iff_col.mpr ⟨p, hm.1, hm.2⟩)).symm
    · rw [if_neg hm] at hspec
      simp only [hm, decide_false]
      symm
      simp only [decide_eq_false_iff_not]
      intro hmem
      obtain ⟨i, hi, hik⟩ := mem_iff_col.mp hmem
      exact hspec i hi hik
  · by_cases hm : p < s.col.length ∧ col s.col p = k
    · rw [if_pos hm]
      refine ⟨hk, Or.inr ⟨by omega, by omega, by simpa using hm.2, fun j hj hjn => ?_⟩⟩
      rw [if_pos hm] at hlast
      exact hlast rfl j (by simpa using hj) hjn
    · rw [if_neg hm]
      refine ⟨hk, Or.inl ⟨rfl, fun hmem => ?_⟩⟩
      rw [if_neg hm] at hspec
      obtain ⟨i, hi, hik⟩ := mem_iff_col.mp hmem
      exact hspec i hi hik

theorem getD_eq_col (l : List Int) (i : Nat) : l.getD i 0 = col l i := rfl

theorem col_append_left (l1 l2 : List Int) {i : Nat} (h : i < l1.length) :
    col (l1 ++ l2) i = col l1 i := by
  simp [col, List.getD, List.getElem?_append_left h]

theorem col_append_right (l1 l2 : List Int) {i : Nat} (h : l1.length ≤ i) :
    col (l1 ++ l2) i = col l2 (i - l1.length) := by
  simp [col, List.getD, List.getElem?_append_right h]

theorem expand_append (r1 r2 : List (Int × Nat)) : expand (r1 ++ r2) = expand r1 ++ expand r2 := by
  induction r1 with
  | nil => rfl
  | cons p r ih => obtain ⟨v, c⟩ := p; simp [expand, ih]

theorem length_expand_take (rs : List (Int × Nat)) (p : Nat) :
    (expand (rs.take p)).length = ((rs.map Prod.snd).take p).sum := by
  induction rs generalizing p with
  | nil => simp [expand]
  | cons x r ih =>
    obtain ⟨v, c⟩ := x
    cases p with
    | zero => simp [expand]
    | succ p => simp [expand, ih, List.sum_cons]

theorem not_mem_col {l : List Int} {k : Int} (h : k ∉ l) (j : Nat) (hj : j < l.length) :
    col l j ≠ k := fun e => h (mem_iff_col.mpr ⟨j, hj, e⟩)

theorem mem_expand_of_mem {v : Int} {c : Nat} (hc : 0 < c) :
    ∀ {rs : List (Int × Nat)}, (v, c) ∈ rs → v ∈ expand rs
  | [], h => by simp at h
  | (w, d) :: rs, h => by
    simp only [List.mem_cons] at h
    simp only [expand, List.mem_append, List.mem_replicate]
    rcases h with h | h
    · cases h; left; exact ⟨by omega, rfl⟩
    · right; exact mem_expand_of_mem hc h

theorem slice_step {s : Src} (hk : s.kind = .slice) (hs : SrcOk s) {k : Int} (hk0 : 0 ≤ k)
    {cur : Nat} (hinv : SrcInv s cur k) (fresh : Bool) :
    (findS fresh s k cur).2 = decide (k ∈ s.col) ∧ CellOk s k (fillS fresh s k (findS fresh s k cur).1) ∧
      ∀ k', k ≤ k' → SrcInv s (findS fresh s k cur).1 k' := by
  simp only [SrcOk, hk] at hs
  simp only [SrcInv, hk] at hinv
  obtain ⟨rs, hcol, hnd, hpos, hns⟩ := hs
  have hvc : valueCounts s.col = rs := by rw [hcol]; exact valueCounts_expand rs hnd hpos
  have hvals : sVals s.col = rs.map Prod.fst := by simp [sVals, hvc]
  have hcnts : sCnts s.col = rs.map Prod.snd := by simp [sCnts, hvc]
  rw [hvals] at hinv
  have hok : Ok (rs.map Prod.fst).length (col (rs.map Prod.fst)) k := ok_of_sorted_nonneg hns hk0
  obtain ⟨hspec, hnext⟩ := find_spec hok hinv
  have hext := extend_id (rs.map Prod.fst).length (col (rs.map Prod.fst)) k (nodup_neighbours hnd)
  have hfind1 : (find (rs.map Prod.fst).length (col (rs.map Prod.fst)) k cur).1 =
      advance (rs.map Prod.fst).length (col (rs.map Prod.fst)) k (rs.map Prod.fst).length cur := by
    simp only [find]; rw [hext]
  have hr : (find (rs.map Prod.fst).length (col (rs.map Prod.fst)) k cur).2 =
      if (find (rs.map Prod.fst).length (col (rs.map Prod.fst)) k cur).1 < (rs.map Prod.fst).length ∧
        col (rs.map Prod.fst) (find (rs.map Prod.fst).length (col (rs.map Prod.fst)) k cur).1 = k
      then some (find (rs.map Prod.fst).length (col (rs.map Prod.fst)) k cur).1 else none := rfl
  rw [hr, hfind1] at hspec
  rw [hfind1] at hnext
  have hmemk : k ∈ s.col ↔ k ∈ rs.map Prod.fst := by
    constructor
    · intro h; rw [hcol] at h; exact mem_expand h
    · intro h
      obtain ⟨⟨v, c⟩, hm, hv⟩ := List.mem_map.mp h
      simp only at hv
      rw [hcol, ← hv]
      exact mem_expand_of_mem (hpos (v, c) hm) hm
  have hfs : findS fresh s k cur =
      (advance (rs.map Prod.fst).length (col (rs.map Prod.fst)) k (rs.map Prod.fst).length cur,
       decide (advance (rs.map Prod.fst).length (col (rs.map Prod.fst)) k (rs.map Prod.fst).length cur
          < (rs.map Prod.fst).length ∧
        col (rs.map Prod.fst) (advance (rs.map Prod.fst).length (col (rs.map Prod.fst)) k
          (rs.map Prod.fst).length cur) = k)) := by
    simp only [findS, hk, hvals]
  rw [hfs]
  simp only [fillS, SrcInv, hk, hvals, hcnts]
  generalize advance (rs.map Prod.fst).length (col (rs.map Prod.fst)) k (rs.map Prod.fst).length cur = p
    at hspec hnext ⊢
  refine ⟨?_, ?_, fun k' hk' => hnext k' hk'⟩
  · by_cases hm : p < (rs.map Prod.fst).length ∧ col (rs.map Prod.fst) p = k
    · simp only [hm, decide_true]
      exact (decide_eq_true (hmemk.mpr (mem_iff_col.mpr ⟨p, hm.1, hm.2⟩))).symm
    · rw [if_neg hm] at hspec
      simp only [hm, decide_false]
      symm
      simp only [decide_eq_false_iff_not]
      intro hmem
      obtain ⟨i, hi, hik⟩ := mem_iff_col.mp (hmemk.mp hmem)
      exact hspec i hi hik
  · by_cases hm : p < (rs.map Prod.fst).length ∧ col (rs.map Prod.fst) p = k
    · rw [if_pos hm]
      refine ⟨hk, Or.inr ?_⟩
      have hpl : p < rs.length := by simpa using hm.1
      have hsplit : rs.take p ++ rs[p] :: rs.drop (p + 1) = rs := by
        rw [← List.drop_eq_getElem_cons hpl, List.take_append_drop]
      have hvp : rs[p].1 = k := by
        have := hm.2
        simp [col, List.getD, hpl] at this
        exact this
      have hcp : (rs.map Prod.snd).getD p 0 = rs[p].2 := by simp [List.getD, hpl]
      rw [hcp]
      have hnd' : ((rs.take p).map Prod.fst ++ rs[p].1 :: (rs.drop (p + 1)).map Prod.fst).Nodup := by
        have := hnd
        rw [← hsplit, List.map_append, List.map_cons] at this
        exact this
      obtain ⟨-, hnd2, hdisj⟩ := List.nodup_append.mp hnd'
      have hpre : k ∉ expand (rs.take p) := fun h =>
        hdisj k (mem_expand h) k (by rw [← hvp]; simp) rfl
      have hpost : k ∉ expand (rs.drop (p + 1)) := fun h => by
        have h1 := (List.nodup_cons.mp hnd2).1
        rw [hvp] at h1
        exact h1 (mem_expand h)
      have hcol' : s.col = expand (rs.take p) ++ (List.replicate rs[p].2 k ++ expand (rs.drop (p + 1))) := by
        rw [hcol]
        conv => lhs; rw [← hsplit]
        rw [expand_append]
        simp only [expand]
        rw [hvp]
      have hlen : (expand (rs.take p)).length = ((rs.map Prod.snd).take p).sum :=
        length_expand_take rs p
      rw [← hlen]
      have hcpos : 0 < rs[p].2 := hpos rs[p] (List.getElem_mem hpl)
      have hn : s.col.length = (expand (rs.take p)).length + rs[p].2 + (expand (rs.drop (p + 1))).length := by
        rw [hcol']; simp; omega
      refine ⟨by omega, by omega, by omega, fun j hj => ?_⟩
      rw [hcol']
      by_cases hj1 : j < (expand (rs.take p)).length
      · rw [col_append_left _ _ hj1]
        constructor
        · intro h; exact absurd h (not_mem_col hpre j hj1)
        · intro h; omega
      · rw [col_append_right _ _ (by omega)]
        by_cases hj2 : j - (expand (rs.take p)).length < rs[p].2
        · rw [col_append_left _ _ (by simpa using hj2)]
          have : col (List.replicate rs[p].2 k) (j - (expand (rs.take p)).length) = k := by
            simp [col, List.getD, hj2]
          rw [this]
          constructor
          · intro _; omega
          · intro _; rfl
        · rw [col_append_right _ _ (by simpa using (Nat.le_of_not_lt hj2))]
          simp only [List.length_replicate]
          constructor
          · intro h
            exact absurd h (not_mem_col hpost _ (by omega))
          · intro h; omega
    · rw [if_neg hm]
      refine ⟨hk, Or.inl ⟨rfl, rfl, fun hmem => ?_⟩⟩
      rw [if_neg hm] at hspec
      obtain ⟨i, hi, hik⟩ := mem_iff_col.mp (hmemk.mp hmem)
      exact hspec i hi hik

theorem rowsFrom_filter (k : Int) : ∀ (i : Nat) (l : List Int), 0 ≤ k → k ∉ l.filter (0 ≤ ·) →
    rowsFrom k i l = []
  | _, [], _, _ => rfl
  | i, x :: xs, hk, h => by
    have hx : x ≠ k := by
      intro e; apply h; subst e; simp [List.filter, hk]
    have hxs : k ∉ xs.filter (0 ≤ ·) := by
      intro e; apply h
      by_cases h0 : 0 ≤ x
      · simp [List.filter, h0, e]
      · simp [List.filter, h0, e]
    simp [rowsFrom, hx, rowsFrom_filter k (i + 1) xs hk hxs]

theorem array_step {s : Src} (hk : s.kind = .array) {k : Int} (hk0 : 0 ≤ k) (cur : Nat) :
    (findS true s k cur).2 = decide (k ∈ s.col) ∧ CellOk s k (fillS true s k (findS true s k cur).1) ∧
      ∀ k', SrcInv s (findS true s k cur).1 k' := by
  have hmem : (k ∈ s.col.filter (0 ≤ ·)) ↔ k ∈ s.col := by
    simp [List.mem_filter, hk0]
  have hf : findS true s k cur = (cur, (s.col.filter (0 ≤ ·)).contains k) := by
    simp [findS, hk, arrayIdx, preFind]
  rw [hf]
  simp only [fillS, SrcInv, hk, arrayIdx, preFind, if_true]
  by_cases h : k ∈ s.col.filter (0 ≤ ·)
  · have hc : (s.col.filter (0 ≤ ·)).contains k = true := List.contains_iff_mem.mpr h
    rw [hc]
    refine ⟨by simp [hmem.mp h], ?_, fun _ => trivial⟩
    simp only [if_true, CellOk, hk, and_self]
  · have hc : (s.col.filter (0 ≤ ·)).contains k = false := by
      cases h' : (s.col.filter (0 ≤ ·)).contains k
      · rfl
      · exact absurd (List.contains_iff_mem.mp h') h
    rw [hc]
    refine ⟨(decide_eq_false (fun e => h (hmem.mpr e))).symm, ?_, fun _ => trivial⟩
    simp only [Bool.false_eq_true, if_false, CellOk, hk, true_and, rowsOf]
    rw [rowsFrom_filter k 0 s.col hk0 h]

theorem src_step {s : Src} (hs : SrcOk s) {k : Int} (hk0 : 0 ≤ k) {cur : Nat} (hinv : SrcInv s cur k) :
    (findS true s k cur).2 = decide (k ∈ s.col) ∧ CellOk s k (fillS true s k (findS true s k cur).1) ∧
      ∀ k', k ≤ k' → SrcInv s (findS true s k cur).1 k' := by
  cases hk : s.kind with
  | single => exact single_step hk hs hk0 hinv true
  | slice => exact slice_step hk hs hk0 hinv true
  | array =>
    obtain ⟨h1, h2, h3⟩ := array_step hk hk0 cur
    exact ⟨h1, h2, fun k' _ => h3 k'⟩

theorem srcInv_zero (s : Src) (k : Int) : SrcInv s 0 k := by
  unfold SrcInv
  cases s.kind <;> simp [inv_zero]

/-- The row step on every source at once. -/
theorem all_step : ∀ (srcs : List Src) (curs : List Nat) (k : Int), 0 ≤ k → (∀ s ∈ srcs, SrcOk s) →
    All2 (fun s c => SrcInv s c k) srcs curs →
    let fs := List.zipWith (fun s c => findS true s k c) srcs curs
    (fs.all Prod.snd = decide (∀ s ∈ srcs, k ∈ s.col)) ∧
    All2 (fun s c => CellOk s k c) srcs
      (List.zipWith (fun s c => fillS true s k c) srcs (fs.map Prod.fst)) ∧
    (∀ k', k ≤ k' → All2 (fun s c => SrcInv s c k') srcs (fs.map Prod.fst))
  | [], [], _, _, _, _ => ⟨by simp, All2.nil, fun _ _ => All2.nil⟩
  | s :: ss, c :: cs, k, hk, hok, hf => by
    cases hf with
    | cons h1 h2 =>
    obtain ⟨a1, a2, a3⟩ := src_step (hok s (by simp)) hk h1
    obtain ⟨b1, b2, b3⟩ := all_step ss cs k hk (fun s' h => hok s' (by simp [h])) h2
    simp only [List.zipWith_cons_cons, List.all_cons, List.map_cons] at *
    refine ⟨?_, All2.cons a2 b2, fun k' hk' => All2.cons (a3 k' hk') (b3 k' hk')⟩
    rw [a1, b1]
    by_cases hs : k ∈ s.col
    · by_cases hss : ∀ s' ∈ ss, k ∈ s'.col
      · simp [hs, hss]
      · simp [hs, hss]
    · simp [hs]

/-- **The fixed index builder is correct** on the first DF (`fresh`), for non-negative,
non-decreasing keys and source columns as `validateOrder` accepts them. -/
theorem mat_spec (excl : Bool) (srcs : List Src) (hok : ∀ s ∈ srcs, SrcOk s) :
    ∀ (ks : List Int) (r : Nat) (curs : List Nat), ks.Pairwise (· ≤ ·) → (∀ k ∈ ks, 0 ≤ k) →
      (∀ k ∈ ks, All2 (fun s c => SrcInv s c k) srcs curs) →
      OutOk excl srcs r ks (mat true excl srcs r ks curs)
  | [], _, _, _, _, _ => rfl
  | k :: ks, r, curs, hsort, hk, hinv => by
    obtain ⟨hle, hsort'⟩ := List.pairwise_cons.mp hsort
    obtain ⟨a1, a2, a3⟩ := all_step srcs curs k (hk k (by simp)) hok (hinv k (by simp))
    have hrest := mat_spec excl srcs hok ks (r + 1)
      ((List.zipWith (fun s c => findS true s k c) srcs curs).map Prod.fst) hsort'
      (fun k' h => hk k' (by simp [h])) (fun k' h => a3 k' (hle k' h))
    simp only [OutOk, mat, matRow]
    by_cases hx : excl = true ∧ ¬ (∀ s ∈ srcs, k ∈ s.col)
    · rw [if_pos hx]
      have : ((!excl) || (List.zipWith (fun s c => findS true s k c) srcs curs).all Prod.snd) = false := by
        rw [a1]; simp [hx.1, hx.2]
      rw [if_neg (by rw [this]; simp)]
      exact hrest
    · rw [if_neg hx]
      have : ((!excl) || (List.zipWith (fun s c => findS true s k c) srcs curs).all Prod.snd) = true := by
        rw [a1]
        by_cases he : excl = true
        · have : ∀ s ∈ srcs, k ∈ s.col := Classical.byContradiction fun h => hx ⟨he, h⟩
          rw [he]
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
          exact this
        · simp [he]
      rw [if_pos this]
      exact ⟨_, _, rfl, a2, hrest⟩

theorem forall₂_zero (srcs : List Src) (k : Int) :
    All2 (fun s c => SrcInv s c k) srcs (srcs.map fun _ => 0) := by
  induction srcs with
  | nil => exact All2.nil
  | cons s ss ih => exact All2.cons (srcInv_zero s k) ih

theorem materialize_spec (excl : Bool) (srcs : List Src) (hok : ∀ s ∈ srcs, SrcOk s)
    (keys : List Int) (hsort : keys.Pairwise (· ≤ ·)) (hk : ∀ k ∈ keys, 0 ≤ k) :
    OutOk excl srcs 0 keys (materialize true excl srcs keys) :=
  mat_spec excl srcs hok keys 0 _ hsort hk (fun k _ => forall₂_zero srcs k)

/-- `counter` mode: the keys are the row numbers of the first table. -/
theorem materialize_counter (excl : Bool) (srcs : List Src) (hok : ∀ s ∈ srcs, SrcOk s) (n : Nat) :
    OutOk excl srcs 0 ((List.range n).map (fun i : Nat => (i : Int)))
      (materialize true excl srcs ((List.range n).map (fun i : Nat => (i : Int)))) := by
  apply materialize_spec excl srcs hok
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h => by omega) (List.pairwise_lt_range (n := n))
  · intro k hk; simp at hk; obtain ⟨i, -, rfl⟩ := hk; omega

/-! ## A1: `ArrayBuilder::reset` -/

/-- After `reset`, the array builder finds nothing, whatever the column. -/
theorem array_reset_empty (s : Src) (hk : s.kind = .array) (k : Int) (cur : Nat) :
    (findS false s k cur).2 = false ∧ fillS false s k cur = .array [] := by
  simp [findS, fillS, hk, arrayIdx, arrayReset]

/-- `MatchedBCCollisionsSparseMulti` / `ExclusiveMulti` (BCId, CollisionIds): BCs 0..3, the
collisions' `bcId` = `[0, 0, 2, 3]`. First DF: the right lists; every later DF: `[]` for
every BC (Sparse), no row at all (Exclusive). -/
theorem array_df2 :
    let srcs := [Src.mk .array [0, 0, 2, 3]]
    let keys : List Int := [0, 1, 2, 3]
    materialize true false srcs keys =
      [(0, [.array [0, 1]]), (1, [.array []]), (2, [.array [2]]), (3, [.array [3]])] ∧
    materialize false false srcs keys =
      [(0, [.array []]), (1, [.array []]), (2, [.array []]), (3, [.array []])] ∧
    materialize true true srcs keys = [(0, [.array [0, 1]]), (2, [.array [2]]), (3, [.array [3]])] ∧
    materialize false true srcs keys = [] := by decide

/-! ## A2: `SliceBuilder` and a value in separate blocks -/

/-- Column `[-1, 4, 4, -1, 8]`: `value_counts` = `[(-1, 2), (4, 2), (8, 1)]`; key 4 gets
`[2, 3]` (should be `[1, 2]`), key 8 `[4, 4]` (right). -/
theorem slice_neg_blocks :
    valueCounts [-1, 4, 4, -1, 8] = [(-1, 2), (4, 2), (8, 1)] ∧
    materialize true false [Src.mk .slice [-1, 4, 4, -1, 8]] [4, 8] =
      [(0, [.slice 2 3]), (1, [.slice 4 4])] := by decide

/-- The fix: the first row `≥ k` by the row cursor (which stays there), the last by
scanning on. Returns the new cursor and the cell. -/
def sliceFix (l : List Int) (k : Int) (cur : Nat) : Nat × Cell :=
  let p := advance l.length (col l) k l.length cur
  if p < l.length ∧ col l p = k then (p, .slice p (extend l.length (col l) k l.length p))
  else (p, .slice (-1) (-1))

/-- Rows before the cursor are smaller than the key. -/
def Below (a : Nat → Int) (q : Int) (pos : Nat) : Prop := ∀ i < pos, a i < q

/-- **The fixed slice builder is correct** for a non-negative sorted column with one block
per value (`validateOrder`), `-1` rows anywhere (in one block), key `≥ 0`. -/
theorem sliceFix_spec {l : List Int} (hns : NS l.length (col l)) (hg : Grouped l.length (col l))
    {k : Int} (hk : 0 ≤ k) {cur : Nat} (hb : Below (col l) k cur) :
    CellOk ⟨.slice, l⟩ k (sliceFix l k cur).2 ∧ ∀ k', k ≤ k' → Below (col l) k' (sliceFix l k cur).1 := by
  obtain ⟨h1, h2, h3, h4⟩ := advance_spec l.length (col l) k l.length cur (by omega)
  have hbelow : ∀ i < advance l.length (col l) k l.length cur, col l i < k := fun i hi => by
    by_cases hic : i < cur
    · exact hb i hic
    · exact h2 i (by omega) hi
  simp only [sliceFix]
  by_cases hm : advance l.length (col l) k l.length cur < l.length ∧
      col l (advance l.length (col l) k l.length cur) = k
  · simp only [if_pos hm]
    refine ⟨⟨rfl, Or.inr ?_⟩, fun k' hk' i hi => by have := hbelow i hi; omega⟩
    dsimp only
    generalize hp : advance l.length (col l) k l.length cur = p at hm hbelow ⊢
    obtain ⟨e1, -, e3⟩ := extend_spec l.length (col l) k l.length p (by omega)
    obtain ⟨e3a, e3b, e3c, e3d⟩ := e3 hm
    refine ⟨by omega, by omega, by omega, fun j hj => ⟨fun hjk => ?_, fun ⟨ha, hb'⟩ => ?_⟩⟩
    · refine ⟨?_, ?_⟩
      · have : ¬ j < p := fun h => by have := hbelow j h; omega
        omega
      · refine Classical.byContradiction fun hc => ?_
        have hc' : extend l.length (col l) k l.length p < j := by omega
        by_cases hj1 : j = extend l.length (col l) k l.length p + 1
        · subst hj1; exact e3d hj hjk
        · have := hg (extend l.length (col l) k l.length p) (extend l.length (col l) k l.length p + 1) j
            (by omega) (by omega) hj (by rw [e3b, hjk])
          exact e3d (by omega) (by rw [this, e3b])
    · exact e3c j (by simpa using ha) (by simpa using hb')
  · simp only [if_neg hm]
    refine ⟨⟨rfl, Or.inl ⟨rfl, rfl, fun hmem => ?_⟩⟩, fun k' hk' i hi => by have := hbelow i hi; omega⟩
    obtain ⟨j, hj, hjk⟩ := mem_iff_col.mp hmem
    change j < l.length at hj
    change col l j = k at hjk
    by_cases hjp : j < advance l.length (col l) k l.length cur
    · have := hbelow j hjp; omega
    · have hpn : advance l.length (col l) k l.length cur < l.length := by omega
      have hge := h3 hpn
      have hne : col l (advance l.length (col l) k l.length cur) ≠ k := fun e => hm ⟨hpn, e⟩
      have := hns (advance l.length (col l) k l.length cur) j (by omega) hj (by omega) (by omega)
      omega

/-- The fix on the A2 column: `[1, 2]` for 4, `[4, 4]` for 8. -/
theorem sliceFix_neg_blocks :
    (sliceFix [-1, 4, 4, -1, 8] 4 0).2 = .slice 1 2 ∧
    (sliceFix [-1, 4, 4, -1, 8] 8 (sliceFix [-1, 4, 4, -1, 8] 4 0).1).2 = .slice 4 4 := by decide

/-- A key of `-1` (a first-table row without a Key row) matches the `-1` rows of a Single
source: `[-1, -1, 3]`, keys `[-1, 3]` give rows 1 and 2. -/
theorem neg_key_matches :
    materialize true true [Src.mk .single [-1, -1, 3]] [-1, 3] = [(0, [.single 1]), (1, [.single 2])] := by
  decide

end IndexBuild
