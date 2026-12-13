import DplLean.Slicing

/-!
# aalkin's slicing PRs against the dev slicing spec

Two open pull requests of AliceO2Group/AliceO2 rework the slicing of `Slicing` (remote/dev
e0117406d359). Heads analysed (2026-12-13):

* **#16281** "DPL Analysis: Slicing optimization pass 1", head
  9aec8575152d7b07b2e3a4468aa96aa935ace6a9 (26 commits, merge base d67c8b0a9c2a).
* **#15867** "DPL Analysis: detach table slicing from the analysis tasks", head
  f6944f8dc25ccb12d437d9864c043db6a05fa76e (11 commits, merge base a8a2a4569481).

Line numbers below are those of the PR heads (`unchecked: pending` in `citations.json`).

## #16281

What changes for slicing (row sets), file by file:

* `ArrowTableSlicingCache.cxx:240-305` + `ASoA.h:1728-1767` (`sliceCacheKey`,
  `getSliceInfoFor`, `getSliceInfoUnsortedFor`): `sliceByCached` no longer builds an `Entry`
  and searches the entry list on every call; the position is remembered under the key
  `uniqueId<T>() << 32 | node.hash` (`knownPosition`/`rememberPosition`, forgotten in
  `setCaches`, :114-115). `memo_agrees`: same positions as dev for every sequence of lookups,
  **provided** the key determines the entry (the `(uniqueId<T>, node.hash)` → `(matcher, key
  name)` map has no crc32 collision among the pairs used). `memo_collision` (`decide`): with
  a collision the second column gets the first one's cache entry.
  `GroupedCombinations.h:165-176`: the `SliceInfoPtr`s are looked up once per `setTables`
  (per DF) instead of per slice: the same spans, as the cache is only rebuilt in
  `preProcessing`, before the process function.
* `GroupSlicer.h:216-222`: an empty group (`count == 0`) returns an empty selection without
  the two `lower_bound`s and without moving `starts[index]`. `gs16281_eq`: the same slices as
  dev for every slice function with `count = 0 → offset = 0`, which `sorted_spec` gives.
  `GroupSlicer.h:251-255`: `slice({offset, count})` instead of `rawSlice(offset, offset +
  count - 1)`: the same range (`Slicing.rawSlice_count`).
* `GroupSlicer.h:168-197` (SmallGroups): no copy of the group when there is no filter, and a
  selection as long as the table is taken as selecting every row. `smallGroups16281_eq`:
  equal to dev when the table's selection is strictly increasing and inside the table (what
  gandiva selections are); `smallGroups16281_dup` (`decide`): not without that precondition.
  B2 (`Slicing.smallgroups_empty_filter`) is unchanged: `smallGroups16281_B2`.
* `ASoA.h:1628-1631, :1655-1676, :1801-1819` (`unsortedSliceRange`): an empty unsorted slice
  gets an empty range. The selected rows are the same (none); what differs is
  `tableSize()` (0 instead of the table's size) and that no index bindings are copied
  (`t.tableSize() != 0` guards them). `emptyUnsorted_range` (`decide`). Code that only
  iterates the slice cannot see it; code that calls `rawIteratorAt`/`iteratorAt` or
  `tableSize()` on an empty `PresliceUnsorted` slice can (the PR comment at :1623-1627 says
  so).
* `ASoA.h:1694-1712` (`prepareFilteredSlice`): `size == 0` skips `sliceSelection`; it returns
  no row either way (`filteredEmpty_eq`).
* B1 (`groups[-1]`) is unchanged: `SliceInfoUnsortedPtr::getSliceFor` is not touched.

**Verdict #16281**: for every table, key, sorted or unsorted cache, `-1`, empty tables, the
selected rows of every slice are the same as dev's (`pr16281_rows`), under the two
preconditions above (no crc32 collision of `(T, column)`; selections strictly increasing and
inside the table). Observable differences that are not row sets: `tableSize()` and the
bindings of empty unsorted slices.

## #15867

Slicing moves to `internal-dpl-aod-slicer-N` devices (`AODSliceHelpers.cxx:26-65`,
`AnalysisSupportHelpers.cxx:191-246`), one per provider of sliced tables. For each
requested `(table, key, sorted)` it publishes a slice-info table (`SliceInfo::makeSorted` /
`makeUnsorted`, ArrowTableSlicingCache.cxx:172-231) under the matcher `(origin,
hash(description + "/" + key), version)` (`inputForEntry` :96-118,
`matcherForMatcherAndKey` :125-133); the task's `preProcessing` (ArrowSupport.cxx:767-792)
clears its cache every DF and only views the received tables (`readSorted` /
`readUnsorted`, :233-257).

* sorted: `makeSorted` runs the same `validateOrder` + `fillSorted` as dev's
  `updateCacheEntry`; `sorted15867_eq`: `getSliceFor` through the table = dev, every `v`,
  empty tables included.
* unsorted: a counting sort (counts, `inclusive_scan` offsets, rows placed in row order)
  into a `list<int64>` column; `getSliceFor` (:154-160) checks `value < 0`.
  `unsorted15867_spec`: for `v ≥ 0` the slice is the rows holding `v` in row order, i.e.
  `= dev` (`Slicing.unsorted_spec`); for `v < 0` it is empty, where dev reads `groups[-1]`
  (`unsorted15867_neg`: **#15867 fixes B1**).
* **P1, sorted and unsorted requests for the same (table, key) collide**: the matcher of a
  slice-info table does not contain the layout (`sorted` is only metadata, :115); requests of
  different devices are merged by matcher (`DataSpecUtils::updateInputList`, dev
  DataSpecUtils.cxx:803-817, `InputSpec::operator==` compares matcher and lifetime only,
  InputSpec.cxx:93-96; ArrowSupport.cxx:676-682), keeping one `sorted` flag; the slicer makes
  one table with that layout (`Sliceable`, AODSliceHelpers.cxx:37-48) and every consumer
  reads it with its own reader. `layout_mismatch` (`decide`): task A `Preslice<McParticles>`
  on `mcCollisionId` (sorted), task B `PresliceUnsorted<McParticles>` on the same column
  (O2Physics has both: e.g. PWGCF/EbyEFluctuations/Tasks/v0ptHadPiKaProt.cxx:244 and
  PWGHF/HFC/Tasks/taskCorrelationsEfficiencies.cxx:163); whichever flag survives, one task
  reads a table of the other layout (`readSorted` on the 1-column unsorted table:
  `column(1)` out of range; `readUnsorted` on the sorted table: an `Int64Array` cast to
  `ListArray`) — undefined behaviour, where dev gives both tasks their right slices.
  `layouts_agree`: when every request of a matcher has the same layout, every consumer gets
  dev's slices.

**Verdict #15867**: equivalent to dev's slicing spec for every table, key (incl. `-1`, where
it is *better*: B1 fixed), empty tables and multiple DFs (each DF's slice-info table is made
from that DF's table and the consumer's cache is cleared every DF), **provided no (table,
key) is sliced sorted by one device and unsorted by another**. First difference: P1.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace SlicingPR
open Slicing DPL

/-! ## #16281: the remembered cache positions -/

/-- A `sliceByCached` request: `uniqueId<T>()` and `node.hash` (both `uint32_t`). -/
structure Req where
  ty : Nat
  hash : Nat
  deriving DecidableEq, Repr

/-- `sliceCacheKey` (ASoA.h:1728-1733): `uniqueId<T>() << 32 | node.hash`. -/
def key (r : Req) : Nat := r.ty * 2 ^ 32 + r.hash

theorem key_inj {r r' : Req} (h1 : r.hash < 2 ^ 32) (h2 : r'.hash < 2 ^ 32) (h : key r = key r') :
    r = r' := by
  simp only [key] at h
  have : r.ty = r'.ty := by omega
  have : r.hash = r'.hash := by omega
  cases r; cases r'; simp_all

/-- dev: `getCacheFor(Entry{"", matcher(T, node.name), node.name})`: a search of the entry
list (`std::ranges::find`, ArrowTableSlicingCache.cxx:221-228 on dev). `none`: the throw. -/
def devPos (entries : List Nat) (entryOf : Req → Nat) (r : Req) : Option Nat :=
  entries.findIdx? (· = entryOf r)

/-- #16281: `getSliceInfoFor` (ASoA.h:1739-1752): the remembered position if any, else
`locateSorted` and remember it (not for `node.hash == 0`). -/
def prPos (entries : List Nat) (entryOf : Req → Nat) (memo : List (Nat × Nat)) (r : Req) :
    Option Nat × List (Nat × Nat) :=
  if r.hash = 0 then (devPos entries entryOf r, memo)
  else
    match memo.find? (fun p => p.1 = key r) with
    | some (_, p) => (some p, memo)
    | none =>
      match devPos entries entryOf r with
      | some p => (some p, memo ++ [(key r, p)])
      | none => (none, memo)

/-- A sequence of lookups in one device (between two `setCaches`). -/
def prRun (entries : List Nat) (entryOf : Req → Nat) : List (Nat × Nat) → List Req → List (Option Nat)
  | _, [] => []
  | memo, r :: rs =>
    (prPos entries entryOf memo r).1 :: prRun entries entryOf (prPos entries entryOf memo r).2 rs

def MemoOk (entries : List Nat) (entryOf : Req → Nat) (memo : List (Nat × Nat)) : Prop :=
  ∀ k p, (k, p) ∈ memo → ∃ r, key r = k ∧ devPos entries entryOf r = some p

theorem prPos_ok (entries : List Nat) (entryOf : Req → Nat)
    (hcoll : ∀ r r', key r = key r' → entryOf r = entryOf r') {memo : List (Nat × Nat)}
    (hm : MemoOk entries entryOf memo) (r : Req) :
    (prPos entries entryOf memo r).1 = devPos entries entryOf r ∧
      MemoOk entries entryOf (prPos entries entryOf memo r).2 := by
  unfold prPos
  by_cases h0 : r.hash = 0
  · rw [if_pos h0]; exact ⟨rfl, hm⟩
  · rw [if_neg h0]
    cases hf : memo.find? (fun p => p.1 = key r) with
    | some q =>
      obtain ⟨k, p⟩ := q
      have hk : k = key r := by simpa using List.find?_some hf
      have hmem := List.mem_of_find?_eq_some hf
      obtain ⟨r', hr', hp⟩ := hm k p hmem
      refine ⟨?_, hm⟩
      simp only
      rw [← hp]
      simp only [devPos, hcoll r' r (by rw [hr', hk])]
    | none =>
      cases hd : devPos entries entryOf r with
      | some p =>
        refine ⟨rfl, fun k q hkq => ?_⟩
        rcases List.mem_append.mp hkq with h | h
        · exact hm k q h
        · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨r, rfl, hd⟩
      | none => exact ⟨rfl, hm⟩

/-- **The remembered positions are dev's**, for any sequence of lookups, when the key
determines the entry (no crc32 collision of `(T, column)` among the pairs used). -/
theorem memo_agrees (entries : List Nat) (entryOf : Req → Nat)
    (hcoll : ∀ r r', key r = key r' → entryOf r = entryOf r') :
    ∀ (rs : List Req) (memo : List (Nat × Nat)), MemoOk entries entryOf memo →
      prRun entries entryOf memo rs = rs.map (devPos entries entryOf)
  | [], _, _ => rfl
  | r :: rs, memo, hm => by
    obtain ⟨h1, h2⟩ := prPos_ok entries entryOf hcoll hm r
    simp only [prRun, List.map_cons, h1]
    rw [memo_agrees entries entryOf hcoll rs _ h2]

/-- With a collision (two columns of one table type with the same `node.hash`, entries 0
and 1), the second lookup returns the first column's position. -/
theorem memo_collision :
    let entryOf : Req → Nat := fun r => if r.ty = 5 ∧ r.hash = 9 then 0 else 1
    -- both requests have key 5·2³² + 9, but stand for different columns (entries 0 and 1)
    prRun [0, 1] entryOf [] [⟨5, 9⟩, ⟨5, 9⟩] = [some 0, some 0] ∧
    devPos [0, 1] (fun _ => 1) ⟨5, 9⟩ = some 1 := by decide

/-! ## #16281: `GroupSlicer` -/

/-- `GroupSlicer.h:202-235` on #16281: `count == 0` returns an empty selection and leaves
`starts[index]`. -/
def gs16281 (slice : Int → Nat × Nat) : List Nat → List Nat → List (List Nat)
  | _, [] => []
  | rest, g :: gs =>
    let oc := slice (g : Int)
    if oc.2 = 0 then [] :: gs16281 slice rest gs
    else
      let start := rest.dropWhile (· < oc.1)
      start.takeWhile (· < oc.1 + oc.2) :: gs16281 slice (start.dropWhile (· < oc.1 + oc.2)) gs

theorem gs16281_eq (slice : Int → Nat × Nat) (hz : ∀ v, (slice v).2 = 0 → (slice v).1 = 0) :
    ∀ (rest gs : List Nat), gs16281 slice rest gs = gsFiltered slice rest gs
  | _, [] => rfl
  | rest, g :: gs => by
    simp only [gs16281, gsFiltered]
    by_cases hc : (slice (g : Int)).2 = 0
    · rw [if_pos hc, hz _ hc, hc]
      simp only [Nat.add_zero, dropWhile_of_all 0 rest (fun x _ => Nat.zero_le x),
        gs16281_eq slice hz rest gs]
      congr 1
      cases rest with
      | nil => rfl
      | cons x xs => simp [List.takeWhile]
    · rw [if_neg hc, gs16281_eq slice hz]

/-- The sorted cache satisfies the premise: so #16281's slices of a filtered sorted associated
table are dev's, and (`Slicing.groupSlicer_sorted_spec`) the spec. -/
theorem gs16281_sorted {n : Nat} {a : Nat → Int} (hv : Valid n a) (rest gs : List Nat) :
    gs16281 (sortedSlice n a) rest gs = gsFiltered (sortedSlice n a) rest gs :=
  gs16281_eq _ (fun v => (sorted_spec hv v).2.1) rest gs

/-- `GroupSlicer.h:168-197` on #16281 (SmallGroups, `applyFilters`): intersect only if the
selection is non-empty and shorter or longer than the table. -/
def smallGroups16281 (grp : List Nat) (sel : Option (List Nat)) (N : Nat) : List Nat :=
  if span sel ≠ [] ∧ (span sel).length ≠ N then grp.filter (· ∈ span sel) else grp

theorem full_selection {l : List Nat} {N : Nat} (hs : l.Pairwise (· < ·)) (hlt : ∀ x ∈ l, x < N)
    (hlen : l.length = N) : ∀ x < N, x ∈ l := by
  intro x hx
  refine Classical.byContradiction fun hn => ?_
  have hnd : l.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  have hsub : l ⊆ (List.range N).erase x := by
    intro y hy
    have hyx : y ≠ x := fun e => hn (e ▸ hy)
    rw [List.mem_erase_of_ne hyx]
    exact List.mem_range.mpr (hlt y hy)
  have := hnd.length_le_of_subset hsub
  rw [List.length_erase_of_mem (List.mem_range.mpr hx), List.length_range] at this
  omega

/-- **SmallGroups on #16281 = dev** for a strictly increasing selection inside the table
(gandiva selections are), and a group inside the table. -/
theorem smallGroups16281_eq (grp : List Nat) (sel : Option (List Nat)) (N : Nat)
    (hs : (span sel).Pairwise (· < ·)) (hlt : ∀ x ∈ span sel, x < N) (hg : ∀ x ∈ grp, x < N) :
    smallGroups16281 grp sel N = smallGroupsDev grp sel := by
  unfold smallGroups16281 smallGroupsDev
  by_cases he : span sel = []
  · rw [if_neg (fun h => h.1 he), if_pos he]
  · rw [if_neg he]
    by_cases hl : (span sel).length = N
    · rw [if_neg (fun h => h.2 hl)]
      symm
      apply List.filter_eq_self.mpr
      intro x hx
      simpa using full_selection hs hlt hl x (hg x hx)
    · rw [if_pos ⟨he, hl⟩]

/-- Without the precondition (a selection with a repeated row, as long as the table) they
differ. -/
theorem smallGroups16281_dup :
    smallGroups16281 [0, 1] (some [0, 0]) 2 = [0, 1] ∧ smallGroupsDev [0, 1] (some [0, 0]) = [0] := by
  decide

/-- B2 is unchanged on #16281. -/
theorem smallGroups16281_B2 :
    smallGroups16281 [0, 1] (some []) 3 = [0, 1] ∧ smallGroupsSpec [0, 1] (some []) = [] := by decide

/-! ## #16281: empty slices -/

/-- A slice as the table sees it: the row range of its `ArrowTableRef` (`tableSize()`), and
the selected rows. -/
structure View where
  range : Nat × Nat
  rows : List Nat
  deriving DecidableEq, Repr

/-- dev `doSliceByHelper` (ASoA.h:1544-1565): the whole table, the group as selection. -/
def unsortedViewDev (N : Nat) (grp : List Nat) : View := ⟨(0, N), grp⟩

/-- #16281 (`unsortedSliceRange`, ASoA.h:1628-1631): an empty range when the group is empty. -/
def unsortedView16281 (N : Nat) (grp : List Nat) : View :=
  ⟨if grp = [] then (0, 0) else (0, N), grp⟩

theorem unsortedView_rows (N : Nat) (grp : List Nat) :
    (unsortedView16281 N grp).rows = (unsortedViewDev N grp).rows := rfl

/-- The range differs exactly for empty groups: `tableSize()` 0 instead of `N`. -/
theorem emptyUnsorted_range :
    (unsortedView16281 5 []).range = (0, 0) ∧ (unsortedViewDev 5 []).range = (0, 5) ∧
    (unsortedView16281 5 [1, 3]).range = (unsortedViewDev 5 [1, 3]).range := by decide

/-- `prepareFilteredSlice` (#16281 ASoA.h:1694-1712): `size == 0` skips `sliceSelection`,
which gives no row anyway. -/
theorem filteredEmpty_eq (sel : List Nat) (o : Nat) : sliceSel sel o 0 = [] := by
  unfold sliceSel
  cases h : sel.dropWhile (· < o) with
  | nil => rfl
  | cons x xs =>
    have : ¬ x < o := by
      have := List.head_dropWhile_not (fun y => decide (y < o)) (l := sel) (by rw [h]; simp)
      simp [h] at this
      omega
    simp [List.takeWhile, this]

/-- **#16281 gives dev's rows**: filtered sorted grouping (any slice function of the sorted
cache), SmallGroups (selection strictly increasing inside the table), unsorted `sliceBy`
(same rows), `rawSlice` vs `slice` (same range). -/
theorem pr16281_rows {n : Nat} {a : Nat → Int} (hv : Valid n a) (rest gs : List Nat)
    (grp : List Nat) (sel : Option (List Nat)) (N : Nat)
    (hs : (span sel).Pairwise (· < ·)) (hlt : ∀ x ∈ span sel, x < N) (hg : ∀ x ∈ grp, x < N) :
    gs16281 (sortedSlice n a) rest gs = gsFiltered (sortedSlice n a) rest gs ∧
    smallGroups16281 grp sel N = smallGroupsDev grp sel ∧
    (unsortedView16281 N grp).rows = (unsortedViewDev N grp).rows :=
  ⟨gs16281_sorted hv rest gs, smallGroups16281_eq grp sel N hs hlt hg, rfl⟩

/-! ## #15867: slice-info tables -/

/-- `SliceInfo::makeSorted` (:172-185): one `(fOffset, fSize)` row per value `0..maxValue`;
an empty table for an empty source. -/
def makeSorted (n : Nat) (a : Nat → Int) : List (Nat × Nat) :=
  if n = 0 then []
  else (List.range (lastNN a n + 1).toNat).map (fun v => ((scRun a n).off v, (scRun a n).sz v))

/-- `readSorted` (:233-244) and `SliceInfoPtr::getSliceFor` (:145-152). -/
def sorted15867 (tbl : List (Nat × Nat)) (v : Int) : Nat × Nat :=
  if v < 0 ∨ tbl.length ≤ v.toNat then (0, 0) else tbl.getD v.toNat (0, 0)

/-- **Sorted slice-info tables give dev's slices**, every value, empty tables included. -/
theorem sorted15867_eq (n : Nat) (a : Nat → Int) (v : Int) :
    sorted15867 (makeSorted n a) v = sortedSlice n a v := by
  unfold sorted15867 makeSorted sortedSlice
  by_cases hn : n = 0
  · subst hn; simp [lastNN]
  · rw [if_neg hn]
    simp only [List.length_map, List.length_range]
    by_cases hc : v < 0 ∨ (lastNN a n + 1).toNat ≤ v.toNat
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
      have : v.toNat < (lastNN a n + 1).toNat := by omega
      simp [List.getD, this]

/-! ## #15867: the counting sort of `makeUnsorted` (:187-231) -/

/-- Rows `< r` holding `v`. -/
def cnt (a : Nat → Int) (r : Nat) (v : Nat) : Nat := (rowsUpTo a r (v : Int)).length

/-- `counts.size()`: the largest non-negative value + 1 (`counts.resize(v + 1)`). -/
def vsize (a : Nat → Int) : Nat → Nat
  | 0 => 0
  | r + 1 => if 0 ≤ a r then max (vsize a r) ((a r).toNat + 1) else vsize a r

/-- `offsets` = 0 followed by the `inclusive_scan` of the counts. -/
def offs (a : Nat → Int) (n : Nat) : Nat → Nat
  | 0 => 0
  | v + 1 => offs a n v + cnt a n v

/-- The second pass: `rows[counts[v]++] = row`, `counts` starting as the offsets. -/
def fillRun (a : Nat → Int) (n : Nat) : Nat → (Nat → Nat) × (Nat → Nat)
  | 0 => (offs a n, fun _ => 0)
  | r + 1 =>
    let st := fillRun a n r
    if 0 ≤ a r then
      (upd st.1 (a r).toNat (st.1 (a r).toNat + 1), upd st.2 (st.1 (a r).toNat) r)
    else st

/-- `SliceInfoUnsortedPtr::getSliceFor` (:154-160): `{}` for `value < 0` or past the end,
else `rows[offsets[v], offsets[v+1])`. -/
def unsorted15867 (a : Nat → Int) (n : Nat) (v : Int) : List Nat :=
  if v < 0 ∨ vsize a n ≤ v.toNat then []
  else (List.range (cnt a n v.toNat)).map (fun i => (fillRun a n n).2 (offs a n v.toNat + i))

theorem cnt_succ (a : Nat → Int) (r v : Nat) :
    cnt a (r + 1) v = cnt a r v + (if a r = (v : Int) then 1 else 0) := by
  simp only [cnt, rowsUpTo, List.length_append]
  split <;> simp

theorem cnt_mono (a : Nat → Int) (v : Nat) : ∀ {r s : Nat}, r ≤ s → cnt a r v ≤ cnt a s v := by
  intro r s h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [cnt_succ]; omega

theorem offs_mono (a : Nat → Int) (n : Nat) : ∀ {u v : Nat}, u ≤ v → offs a n u ≤ offs a n v := by
  intro u v h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [offs]; omega

theorem getD_append_left (l : List Nat) (x : Nat) {i : Nat} (h : i < l.length) :
    (l ++ [x]).getD i 0 = l.getD i 0 := by
  simp [List.getD, List.getElem?_append_left h]

theorem fill_inv (a : Nat → Int) (n : Nat) : ∀ r, r ≤ n →
    ∀ v : Nat, (fillRun a n r).1 v = offs a n v + cnt a r v ∧
      ∀ i < cnt a r v, (fillRun a n r).2 (offs a n v + i) = (rowsUpTo a r (v : Int)).getD i 0
  | 0, _, v => ⟨by simp [fillRun, cnt, rowsUpTo], fun i hi => by simp [cnt, rowsUpTo] at hi⟩
  | r + 1, hr, v => by
    have ih := fill_inv a n r (by omega)
    simp only [fillRun]
    by_cases h0 : 0 ≤ a r
    · rw [if_pos h0]
      dsimp only
      have hu0 : ((a r).toNat : Int) = a r := Int.toNat_of_nonneg h0
      obtain ⟨hp0, -⟩ := ih (a r).toNat
      -- the cell written is inside group (a r).toNat, after its filled part
      have hlt : cnt a r (a r).toNat < cnt a n (a r).toNat := by
        have := cnt_mono a (a r).toNat (show r + 1 ≤ n from hr)
        rw [cnt_succ, if_pos hu0.symm] at this; omega
      by_cases hv : v = (a r).toNat
      · subst hv
        obtain ⟨hp, hrows⟩ := ih (a r).toNat
        refine ⟨by simp only [upd_same]; rw [hp, cnt_succ, if_pos hu0.symm] <;> omega, fun i hi => ?_⟩
        rw [cnt_succ, if_pos hu0.symm] at hi
        simp only [rowsUpTo, if_pos hu0.symm]
        by_cases hic : i < cnt a r (a r).toNat
        · rw [upd_ne _ _ (by rw [hp]; omega), hrows i hic]
          exact (getD_append_left _ r (by simpa [cnt] using hic)).symm
        · have hi' : i = cnt a r (a r).toNat := by omega
          subst hi'
          rw [hp, upd_same]
          simp [List.getD, cnt]
      · obtain ⟨hp, hrows⟩ := ih v
        have hne : a r ≠ (v : Int) := fun e => hv (by omega)
        refine ⟨by rw [upd_ne _ _ hv, hp, cnt_succ, if_neg hne] <;> omega, fun i hi => ?_⟩
        rw [cnt_succ, if_neg hne] at hi
        simp only [rowsUpTo, if_neg hne, List.append_nil]
        rw [upd_ne _ _ ?_, hrows i hi]
        rw [hp0]
        -- disjoint groups
        rcases Nat.lt_or_gt_of_ne hv with hlt' | hgt
        · have h1 := offs_mono a n (show v + 1 ≤ (a r).toNat from hlt')
          have h2 := cnt_mono a v (show r ≤ n by omega)
          simp only [offs] at h1
          omega
        · have h1 := offs_mono a n (show (a r).toNat + 1 ≤ v from hgt)
          simp only [offs] at h1
          omega
    · rw [if_neg h0]
      obtain ⟨hp, hrows⟩ := ih v
      have hne : a r ≠ (v : Int) := fun e => by omega
      refine ⟨by rw [hp, cnt_succ, if_neg hne] <;> omega, fun i hi => ?_⟩
      rw [cnt_succ, if_neg hne] at hi
      simp only [rowsUpTo, if_neg hne, List.append_nil]
      exact hrows i hi

theorem vsize_gt (a : Nat → Int) : ∀ r, ∀ j < r, 0 ≤ a j → (a j).toNat < vsize a r
  | 0, j, hj, _ => by omega
  | r + 1, j, hj, hj0 => by
    simp only [vsize]
    by_cases h0 : 0 ≤ a r
    · rw [if_pos h0]
      by_cases hjr : j = r
      · subst hjr; omega
      · have := vsize_gt a r j (by omega) hj0; omega
    · rw [if_neg h0]
      by_cases hjr : j = r
      · subst hjr; omega
      · exact vsize_gt a r j (by omega) hj0

theorem map_getD_range (l : List Nat) : (List.range l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD, show i < l.length by simpa using h1]

/-- **Unsorted slice-info tables give the rows holding `v`**, in row order, for `v ≥ 0`
(= dev, `Slicing.unsorted_spec`), and nothing for `v < 0`. -/
theorem unsorted15867_spec (a : Nat → Int) (n : Nat) (v : Int) :
    unsorted15867 a n v = if v < 0 then [] else rowsUpTo a n v := by
  unfold unsorted15867
  by_cases hneg : v < 0
  · rw [if_pos (Or.inl hneg), if_pos hneg]
  · rw [if_neg hneg]
    have hv0 : 0 ≤ v := by omega
    have hu0 : ((v.toNat : Nat) : Int) = v := Int.toNat_of_nonneg hv0
    by_cases hbig : vsize a n ≤ v.toNat
    · rw [if_pos (Or.inr hbig)]
      symm
      apply rowsUpTo_neg
      intro j hj hja
      have := vsize_gt a n j hj (by omega)
      rw [hja] at this; omega
    · rw [if_neg (by omega)]
      obtain ⟨-, hrows⟩ := fill_inv a n n (Nat.le_refl _) v.toNat
      have : (List.range (cnt a n v.toNat)).map (fun i => (fillRun a n n).2 (offs a n v.toNat + i)) =
          (List.range (cnt a n v.toNat)).map (fun i => (rowsUpTo a n (v.toNat : Int)).getD i 0) :=
        List.map_congr_left (fun i hi => hrows i (List.mem_range.mp hi))
      rw [this, hu0]
      have hl : cnt a n v.toNat = (rowsUpTo a n v).length := by simp [cnt, hu0]
      rw [hl]
      exact map_getD_range _

/-- dev and #15867 agree on every `v ≥ 0`. -/
theorem unsorted15867_eq_dev (a : Nat → Int) (n : Nat) (v : Int) (h0 : 0 ≤ v) :
    some (unsorted15867 a n v) = unsortedSlice (ucRun a n) v := by
  rw [unsorted15867_spec, if_neg (by omega), unsorted_spec n a v h0]

/-- **#15867 fixes B1**: column `[0, 1, 0]`, value `-1`: empty, where dev reads `groups[-1]`. -/
theorem unsorted15867_neg :
    unsorted15867 (IndexFind.col [0, 1, 0]) 3 (-1) = [] ∧
    unsortedSlice (ucRun (IndexFind.col [0, 1, 0]) 3) (-1) = none ∧
    unsorted15867 (IndexFind.col [0, 1, 0]) 3 0 = [0, 2] := by decide

/-! ## #15867: one slice-info table per matcher -/

inductive Layout
  | sorted
  | unsorted
  deriving DecidableEq, Repr

/-- A device's request: the matcher of the slice-info table (origin, `hash(description/key)`,
version) and the layout its cache reads (`sorted` metadata). -/
structure SReq where
  m : Nat
  lay : Layout
  deriving DecidableEq, Repr

/-- The layout the slicer makes for matcher `m`: one of the merged requests' flags (which one
depends on `std::sort` + `std::unique` of the merged metadata, DataSpecUtils.cxx:803-817). -/
def Chosen (reqs : List SReq) (m : Nat) (l : Layout) : Prop := ∃ r ∈ reqs, r.m = m ∧ r.lay = l

/-- What a consumer gets: its slices if the table has the layout it reads, else undefined
behaviour (`none`). -/
def consume (made wanted : Layout) (good : List Nat) : Option (List Nat) :=
  if made = wanted then some good else none

/-- **All requests of a matcher agree → every consumer gets its slices** (= dev's local cache,
by `sorted15867_eq` / `unsorted15867_eq_dev`). -/
theorem layouts_agree (reqs : List SReq) (hagree : ∀ r ∈ reqs, ∀ r' ∈ reqs, r.m = r'.m → r.lay = r'.lay)
    (r : SReq) (hr : r ∈ reqs) (l : Layout) (hl : Chosen reqs r.m l) (good : List Nat) :
    consume l r.lay good = some good := by
  obtain ⟨r', hr', hm, hlay⟩ := hl
  rw [← hlay, hagree r' hr' r hr hm]
  simp [consume]

/-- **P1**: task A slices `McParticles` by `mcCollisionId` with a `Preslice` (sorted), task B
with a `PresliceUnsorted` (same matcher 7): whichever layout the slicer makes, one of them reads
the other layout. -/
theorem layout_mismatch :
    let reqs := [SReq.mk 7 .sorted, SReq.mk 7 .unsorted]
    (∀ l, Chosen reqs 7 l → ∃ r ∈ reqs, consume l r.lay [0, 2] = none) ∧
    Chosen reqs 7 .sorted ∧ Chosen reqs 7 .unsorted := by
  refine ⟨fun l _ => ?_, ⟨_, List.mem_cons_self, rfl, rfl⟩, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩⟩
  cases l
  · exact ⟨SReq.mk 7 .unsorted, by simp, by decide⟩
  · exact ⟨SReq.mk 7 .sorted, by simp, by decide⟩

end SlicingPR
