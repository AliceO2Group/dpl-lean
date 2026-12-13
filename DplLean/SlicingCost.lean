import DplLean.SlicingPR

/-!
# Cost of index building and slicing: dev, #16281, #15867, old/fixed/galloping searches

The style of `Cost`: the operations are instrumented to count what they do, and the counts
are stated as functions of the sizes and proved; constants are not modelled. Sizes:
`N` rows of the sliced/source table, `K` distinct index values, `V` = largest value + 1,
`S` slice calls, `T` devices slicing the same table, `C` chunks, `n` rows of a builder's
source column, `K0` keys (rows of the index table's first table).

What is counted (and nothing else):

| count | what | C++ |
|---|---|---|
| probes | reads of the key column by a cursor search | `valueAt` in `find`/`fill` |
| cmps | value comparisons of `std::find` | `ArrayBuilder::find`, `updateCacheEntryUnsorted` |
| adds | additions of `SliceBuilder::fill`'s count loop | IndexBuilderHelpers.cxx dev :212-214 |
| rows | rows read by a cache build | the chunk loops of `updateCacheEntry`/`makeSorted` |
| cells | vector cells set by `resize` (zero fill) | `offsets.resize`, `counts.resize` |
| entries | `Entry` objects built / compared in a cache lookup | `getCacheFor(Entry{...})` |

**Not modelled**: time, constants (an `Entry` comparison compares a matcher and a
`std::string`; a probe through `ChunkedArrayIterator` is a pointer comparison and a load),
caches and branch prediction, allocator behaviour, Arrow's `value_counts` hash kernel, the
serialisation and transport of #15867's slice-info tables through shared memory and the
extra device and its scheduling, `std::sort` of `valuesUnsorted` (`O(K log K)`), the
`O(log)` of `std::lower_bound` beyond its count bound.

## Results

* **Index builder searches** (one source of `n` rows, `K0` non-decreasing keys):
  - fixed linear search (aeaf24271700): `run_probes_le`: a whole DF costs at most
    `n + 3·K0` probes (the cursor passes each row once). A single key `d` rows ahead costs
    `d + 3` (`find_probes`): a far jump is linear in the distance.
  - the old binary search: `O(log n)` per key, but wrong (`IndexFind.old_misses`).
  - **galloping** (probe `pos`, `pos+1`, `pos+3`, `pos+7`, … then binary search in the last
    gap): `gallop_eq`: the same cursor as the linear `advance` whenever the column is sorted
    from the cursor on (a sorted column; `-1` rows only in front); at most
    `2j + 2` probes with `2^j ≤ 2d + 1`, i.e. `O(log d)` for a jump of `d` rows.
    **But not with `-1` rows after the cursor**, which `validateOrder` allows:
    `gallop_misses` (`decide`): column `[0, 0, 7, -1, -1, -1, -1, 9]`, keys `[3, 7]`:
    galloping for 3 jumps over row 2 (it probes row 3, a `-1`, and goes on), so 7 is
    then not found; the linear search finds row 2. Galloping is a drop-in replacement only
    for columns without `-1` rows between non-negative ones.
  - `SliceBuilder::fill` adds the counts of all values before the one found: for keys
    `0..K-1` all present, `K(K-1)/2` additions per DF (`slice_fill_adds`); the `sliceFix`
    of `IndexBuild` needs none (`O(1)` per row besides the cursor).
  - `ArrayBuilder::find` is a `std::find` over `mValues`, which holds **every** non-negative
    row (with repetitions): a key no row holds costs `|mValues|` comparisons, and
    `fill` repeats the search (`array_find_cmps`): up to `2·n` per key, `2·K0·n` per DF.
* **Slicing caches**:
  - dev unsorted cache: one `std::find` in `valuesUnsorted` per row; for a column of `m`
    blocks of the values `0..K-1` (`N = m·K`) exactly `K(K-1)/2 + (m-1)·K(K+1)/2`
    comparisons per DF and per device (`unsorted_dev_cmps`), i.e. `Θ(N·K)`.
    #15867's counting sort reads `2N` rows and fills `2V + 1` cells, no comparison
    (`unsorted15867_cost`), once per DF for all devices.
  - sorted cache (dev and #15867 share the code): `validateOrder` + backward scan + forward
    pass ≤ `3N` rows and `2V` cells per DF. dev pays it in each of the `T` devices that
    slice the table, #15867 once plus `2` span reads per device:
    `sorted_cost_15867_le` (`T ≥ 2`, `3N + 2V ≥ 4`: #15867 ≤ dev) and
    `sorted_cost_15867_one` (`T = 1`: #15867 does strictly more, before transport costs).
* **Per slice call**: `getSliceFor` is `O(1)` everywhere. The cache lookup of
  `sliceByCached`: dev builds one `Entry` and compares up to `p + 1` entries per call
  (`p` = its position); #16281 builds and compares them once per `(table, column)` and
  then compares `q + 1 ≤ M` integers (`M` remembered keys), and `GroupedCombinations`
  looks up once per DF: `lookup_cost` (over `S` calls: `S` vs `1` `Entry` builds,
  `S(p+1)` vs `p + 1` entry comparisons, plus `(S-1)(q+1)` integer comparisons).
* **Per group** (`GroupSlicer`): #16281 does no `lower_bound` and no selection copy for an
  empty group, and no copy of a `SmallGroups` group without filter (or with a full one):
  `group_cost_le` (componentwise ≤ dev).
* **Chunks**: a read through the fixed `ChunkedArrayIterator` moves over at most the chunks
  between the last read and this one (`Chunked.moves_fix`); a forward pass over a column
  of `C` chunks moves `C - 1` times in total.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace SlicingCost
open IndexFind

/-! ## Index builder: the fixed linear search -/

/-- Probes of the fixed `SingleBuilder::find`: one per row passed by each loop, plus the
failing test of each loop and the final test. -/
def findProbes (n : Nat) (a : Nat → Int) (q : Int) (pos : Nat) : Nat :=
  (find n a q pos).1 - pos + 3

/-- A whole DF: the probes of every lookup. -/
def runProbes (n : Nat) (a : Nat → Int) : Nat → List Int → Nat
  | _, [] => 0
  | pos, q :: qs => findProbes n a q pos + runProbes n a (find n a q pos).1 qs

/-- **A DF costs at most `n + 3·K0` probes.** -/
theorem run_probes_le (n : Nat) (a : Nat → Int) :
    ∀ (qs : List Int) (pos : Nat), pos ≤ n → runProbes n a pos qs + pos ≤ n + 3 * qs.length
  | [], pos, h => by simp [runProbes]; omega
  | q :: qs, pos, h => by
    obtain ⟨h1, h2⟩ := find_le n a q pos h
    have ih := run_probes_le n a qs (find n a q pos).1 h2
    simp only [runProbes, findProbes, List.length_cons]
    omega

/-- One key `d` rows ahead: `d + 3` probes, whatever the distance (`d` = rows passed). -/
theorem find_probes (n : Nat) (a : Nat → Int) (q : Int) (pos : Nat) :
    findProbes n a q pos = ((find n a q pos).1 - pos) + 3 := rfl

/-! ## Galloping -/

/-- The exponential phase: probe `pos + 2^j - 1` for `j = 0, 1, 2, …` while it is a row
smaller than `q`; returns the last `j`. -/
def gj (n : Nat) (a : Nat → Int) (q : Int) (pos : Nat) : Nat → Nat → Nat
  | 0, j => j
  | f + 1, j => if pos + 2 ^ j ≤ n ∧ a (pos + 2 ^ j - 1) < q then gj n a q pos f (j + 1) else j

/-- `std::lower_bound` on `[lo, hi)`: the index and the number of probes. -/
def lb (a : Nat → Int) (q : Int) : Nat → Nat → Nat → Nat × Nat
  | 0, lo, _ => (lo, 0)
  | f + 1, lo, hi =>
    if lo < hi then
      if a ((lo + hi) / 2) < q then
        let r := lb a q f ((lo + hi) / 2 + 1) hi
        (r.1, r.2 + 1)
      else
        let r := lb a q f lo ((lo + hi) / 2)
        (r.1, r.2 + 1)
    else (lo, 0)

/-- Galloping from `pos`: the new cursor and the number of probes. -/
def gallop (n : Nat) (a : Nat → Int) (q : Int) (pos : Nat) : Nat × Nat :=
  let j := gj n a q pos (n + 1) 0
  let lo := pos + 2 ^ j / 2
  let hi := min (pos + 2 ^ j) n
  let r := lb a q (hi - lo + 1) lo hi
  (r.1, j + 1 + r.2)

theorem gj_spec (n : Nat) (a : Nat → Int) (q : Int) (pos : Nat) :
    ∀ f j, n + 1 ≤ f + j →
      (∀ k < j, pos + 2 ^ k ≤ n ∧ a (pos + 2 ^ k - 1) < q) →
      let j' := gj n a q pos f j
      j ≤ j' ∧ (∀ k < j', pos + 2 ^ k ≤ n ∧ a (pos + 2 ^ k - 1) < q) ∧
        ¬ (pos + 2 ^ j' ≤ n ∧ a (pos + 2 ^ j' - 1) < q)
  | 0, j, hf, hk => by
    simp only [gj]
    refine ⟨Nat.le_refl _, hk, fun ⟨h, _⟩ => ?_⟩
    have : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  | f + 1, j, hf, hk => by
    simp only [gj]
    by_cases hc : pos + 2 ^ j ≤ n ∧ a (pos + 2 ^ j - 1) < q
    · rw [if_pos hc]
      obtain ⟨h1, h2, h3⟩ := gj_spec n a q pos f (j + 1) (by omega) (fun k hk' => by
        by_cases hkj : k < j
        · exact hk k hkj
        · have : k = j := by omega
          subst this; exact hc)
      exact ⟨by omega, h2, h3⟩
    · rw [if_neg hc]
      exact ⟨Nat.le_refl _, hk, hc⟩

/-- `lower_bound` finds the boundary `t` of a predicate that holds exactly below `t`. -/
theorem lb_spec (a : Nat → Int) (q : Int) (t : Nat) :
    ∀ f lo hi, hi - lo < f → lo ≤ t → t ≤ hi → (∀ i, lo ≤ i → i < hi → (a i < q ↔ i < t)) →
      (lb a q f lo hi).1 = t ∧ (lo < hi → 2 ^ (lb a q f lo hi).2 ≤ 2 * (hi - lo)) ∧
        (hi ≤ lo → (lb a q f lo hi).2 = 0)
  | 0, lo, hi, hf, _, _, _ => by omega
  | f + 1, lo, hi, hf, hlo, hhi, hP => by
    simp only [lb]
    by_cases hlh : lo < hi
    · rw [if_pos hlh]
      have hm1 : lo ≤ (lo + hi) / 2 := by omega
      have hm2 : (lo + hi) / 2 < hi := by omega
      by_cases hmid : a ((lo + hi) / 2) < q
      · rw [if_pos hmid]
        have ht : (lo + hi) / 2 < t := (hP _ hm1 hm2).mp hmid
        obtain ⟨e1, e2, e3⟩ := lb_spec a q t f ((lo + hi) / 2 + 1) hi (by omega) (by omega) hhi
          (fun i h1 h2 => hP i (by omega) h2)
        refine ⟨e1, fun _ => ?_, fun h => absurd hlh (by omega)⟩
        by_cases hlt : (lo + hi) / 2 + 1 < hi
        · have := e2 hlt
          rw [Nat.pow_succ]; omega
        · rw [e3 (by omega)]; simp; omega
      · rw [if_neg hmid]
        have ht : t ≤ (lo + hi) / 2 := by
          refine Classical.byContradiction fun h => hmid ((hP _ hm1 hm2).mpr (by omega))
        obtain ⟨e1, e2, e3⟩ := lb_spec a q t f lo ((lo + hi) / 2) (by omega) hlo ht
          (fun i h1 h2 => hP i h1 (by omega))
        refine ⟨e1, fun _ => ?_, fun h => absurd hlh (by omega)⟩
        by_cases hlt : lo < (lo + hi) / 2
        · have := e2 hlt
          rw [Nat.pow_succ]; omega
        · rw [e3 (by omega)]; simp; omega
    · rw [if_neg hlh]
      exact ⟨by omega, fun h => absurd h hlh, fun _ => rfl⟩

/-- Below the result of `advance`, every row is smaller; at it, the row is not (or the end);
for a column sorted from `pos` on, every later row is not smaller either. -/
theorem advance_char {n : Nat} {a : Nat → Int} {q : Int} {pos : Nat}
    (hs : ∀ i j, pos ≤ i → i ≤ j → j < n → a i ≤ a j) :
    ∀ i, pos ≤ i → ((i < n ∧ a i < q) ↔ i < advance n a q n pos) := by
  obtain ⟨h1, h2, h3, h4⟩ := advance_spec n a q n pos (by omega)
  intro i hi
  constructor
  · rintro ⟨hin, hiq⟩
    refine Classical.byContradiction fun hc => ?_
    have hpn : advance n a q n pos < n := by omega
    have := h3 hpn
    have := hs (advance n a q n pos) i (by omega) (by omega) hin
    omega
  · intro h
    have hn : advance n a q n pos ≤ n := by
      by_cases hp : pos ≤ n
      · omega
      · have : advance n a q n pos = pos := by
          have : n - pos = 0 := by omega
          cases hn' : n with
          | zero => simp [advance]
          | succ m => simp only [advance]; rw [if_neg (by omega)]
        omega
    exact ⟨by omega, h2 i hi h⟩

/-- **Galloping gives the cursor of the linear search** when the column is sorted from the
cursor on, and costs `O(log d)` probes for a jump of `d` rows. -/
theorem gallop_eq {n : Nat} {a : Nat → Int} {q : Int} {pos : Nat} (hpn : pos ≤ n)
    (hs : ∀ i j, pos ≤ i → i ≤ j → j < n → a i ≤ a j) :
    (gallop n a q pos).1 = advance n a q n pos ∧
    ∃ j, (gallop n a q pos).2 ≤ 2 * j + 2 ∧ 2 ^ j ≤ 2 * (advance n a q n pos - pos) + 1 := by
  have hc := advance_char (q := q) hs
  generalize ht : advance n a q n pos = t at hc ⊢
  obtain ⟨-, hk, hstop⟩ := gj_spec n a q pos (n + 1) 0 (by omega) (fun k hk => by omega)
  generalize hj : gj n a q pos (n + 1) 0 = j at hk hstop
  have htp : pos ≤ t := by
    rw [← ht]; exact (advance_spec n a q n pos (by omega)).1
  have htn : t ≤ n := by
    rw [← ht]
    have := (advance_spec n a q n pos (by omega)).2.2.2
    omega
  -- lower end: the last successful probe
  have hlo : pos + 2 ^ j / 2 ≤ t := by
    cases j with
    | zero => simp; exact htp
    | succ k =>
      have hpk := hk k (by omega)
      have := (hc (pos + 2 ^ k - 1) (by have := Nat.one_le_two_pow (n := k); omega)).mp
        ⟨by have := Nat.one_le_two_pow (n := k); omega, hpk.2⟩
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
      omega
  have hhi : t ≤ min (pos + 2 ^ j) n := by
    by_cases hin : pos + 2 ^ j ≤ n
    · have hnot : ¬ a (pos + 2 ^ j - 1) < q := fun h => hstop ⟨hin, h⟩
      have : ¬ (pos + 2 ^ j - 1 < t) := fun h => by
        have := (hc (pos + 2 ^ j - 1) (by have := Nat.one_le_two_pow (n := j); omega)).mpr h
        exact hnot this.2
      have := Nat.one_le_two_pow (n := j)
      omega
    · omega
  have hP : ∀ i, pos + 2 ^ j / 2 ≤ i → i < min (pos + 2 ^ j) n → (a i < q ↔ i < t) := by
    intro i h1 h2
    have := hc i (by omega)
    have hin : i < n := by omega
    constructor
    · intro h; exact this.mp ⟨hin, h⟩
    · intro h; exact (this.mpr h).2
  obtain ⟨e1, e2, e3⟩ := lb_spec a q t (min (pos + 2 ^ j) n - (pos + 2 ^ j / 2) + 1)
    (pos + 2 ^ j / 2) (min (pos + 2 ^ j) n) (by omega) hlo hhi hP
  simp only [gallop, hj]
  refine ⟨e1, j, ?_, ?_⟩
  · -- the binary search probes at most j times
    by_cases hlh : pos + 2 ^ j / 2 < min (pos + 2 ^ j) n
    · have hb := e2 hlh
      have hw : min (pos + 2 ^ j) n - (pos + 2 ^ j / 2) ≤ 2 ^ j - 2 ^ j / 2 := by omega
      have hpow : 2 * (2 ^ j - 2 ^ j / 2) ≤ 2 ^ j + 1 := by omega
      have : 2 ^ (lb a q (min (pos + 2 ^ j) n - (pos + 2 ^ j / 2) + 1) (pos + 2 ^ j / 2) (min (pos + 2 ^ j) n)).2
          ≤ 2 ^ j + 1 := by omega
      have hle : (lb a q (min (pos + 2 ^ j) n - (pos + 2 ^ j / 2) + 1) (pos + 2 ^ j / 2) (min (pos + 2 ^ j) n)).2 ≤ j + 1 := by
        refine Classical.byContradiction fun hgt => ?_
        have h1 : 2 ^ (j + 2) ≤ 2 ^ (lb a q (min (pos + 2 ^ j) n - (pos + 2 ^ j / 2) + 1) (pos + 2 ^ j / 2) (min (pos + 2 ^ j) n)).2 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ, Nat.pow_succ] at h1
        have := Nat.one_le_two_pow (n := j)
        omega
      omega
    · rw [e3 (by omega)]; omega
  · -- 2^j ≤ 2 (t - pos) + 1
    cases j with
    | zero => simp
    | succ k =>
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)] at hlo
      rw [Nat.pow_succ]
      omega

/-- The galloping variant of `SingleBuilder::find` and a sequence of lookups. -/
def findG (n : Nat) (a : Nat → Int) (q : Int) (pos : Nat) : Nat × Option Nat :=
  let p := extend n a q n (gallop n a q pos).1
  (p, if p < n ∧ a p = q then some p else none)

def runG (n : Nat) (a : Nat → Int) : Nat → List Int → List (Option Nat)
  | _, [] => []
  | pos, q :: qs => (findG n a q pos).2 :: runG n a (findG n a q pos).1 qs

/-- **Galloping is wrong with `-1` rows after the cursor**: `[0, 0, 7, -1, -1, -1, -1, 9]`
(accepted by `validateOrder`), keys 3 then 7: the linear search finds 7 in row 2, galloping
(probes rows 0, 1, 3 (`-1`), 7, then binary search in 4..7) has moved past it. -/
theorem gallop_misses :
    let c := col [0, 0, 7, -1, -1, -1, -1, 9]
    run 8 c 0 [3, 7] = [none, some 2] ∧ runG 8 c 0 [3, 7] = [none, none] ∧
    (gallop 8 c 3 0).1 = 7 ∧ advance 8 c 3 8 0 = 2 := by decide

/-- On the sorted column `0..63`, a jump of 50 rows: 51 probes for the linear advance, 12 for
galloping. -/
theorem gallop_far :
    let c : Nat → Int := fun i => (i : Int)
    advance 64 c 50 64 0 = 50 ∧ gallop 64 c 50 0 = (50, 12) := by decide

/-! ## `SliceBuilder::fill` and `ArrayBuilder::find` -/

/-- `fill` adds `mCounts[0..mValuePos)`: `mValuePos` additions. -/
def fillAdds (cur : Nat) : Nat := cur

theorem sum_range_twice : ∀ m : Nat, 2 * (List.range m).sum = m * (m - 1)
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.sum_append, List.sum_singleton, Nat.mul_add, sum_range_twice m]
    cases m with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel, Nat.succ_sub_one, Nat.add_mul, Nat.mul_add]; omega

/-- Keys `0..K-1`, all present among `K` distinct values `0..K-1`: the key `r` is found at
`mValuePos = r`, so a DF costs `K(K-1)/2` additions. -/
theorem slice_fill_adds (K : Nat) :
    2 * ((List.range K).map fillAdds).sum = K * (K - 1) := by
  have : (List.range K).map fillAdds = List.range K :=
    (List.map_congr_left (fun x _ => rfl)).trans (List.map_id _)
  rw [this]
  exact sum_range_twice K

/-- `std::find` comparisons: up to and including the match, or the whole list. -/
def findCmps (l : List Int) (v : Int) : Nat :=
  match l with
  | [] => 0
  | x :: xs => if x = v then 1 else 1 + findCmps xs v

theorem findCmps_absent (v : Int) : ∀ (l : List Int), v ∉ l → findCmps l v = l.length
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x ≠ v := fun e => h (by simp [e])
    simp [findCmps, hx, findCmps_absent v xs (fun e => h (by simp [e]))]
    omega

/-- `ArrayBuilder::find` + `fill` for a key no row holds: two full scans of `mValues`, which
has one entry per non-negative row. -/
theorem array_find_cmps (col : List Int) (k : Int) (h : k ∉ col) :
    2 * findCmps (col.filter (0 ≤ ·)) k = 2 * (col.filter (0 ≤ ·)).length := by
  rw [findCmps_absent k _ (fun e => h (List.mem_filter.mp e).1)]

/-! ## The unsorted cache: dev's `std::find` vs #15867's counting sort -/

/-- dev `updateCacheEntryUnsorted`: `std::find` comparisons, row by row, from the values
seen so far. -/
def ucCmps : List Int → List Int → Nat
  | _, [] => 0
  | vals, x :: xs =>
    if 0 ≤ x then findCmps vals x + ucCmps (if x ∈ vals then vals else vals ++ [x]) xs
    else ucCmps vals xs

def ints (s k : Nat) : List Int := (List.range' s k).map (fun i : Nat => (i : Int))

theorem ints_succ (s k : Nat) : ints s (k + 1) = (s : Int) :: ints (s + 1) k := by
  simp [ints, List.range'_succ]

theorem mem_ints {s k : Nat} {v : Int} : v ∈ ints s k ↔ (s : Int) ≤ v ∧ v < s + k := by
  simp only [ints, List.mem_map, List.mem_range']
  constructor
  · rintro ⟨i, ⟨j, hj, rfl⟩, rfl⟩; omega
  · intro h; exact ⟨v.toNat, ⟨v.toNat - s, by omega, by omega⟩, by omega⟩

theorem findCmps_ints (s k : Nat) (v : Nat) (h1 : s ≤ v) (h2 : v < s + k) :
    findCmps (ints s k) (v : Int) = v - s + 1 := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [ints_succ]
    simp only [findCmps]
    by_cases hv : v = s
    · subst hv; simp
    · rw [if_neg (by omega), ih (s + 1) (by omega) (by omega)]; omega

theorem ints_append (s k : Nat) : ints s k ++ [((s + k : Nat) : Int)] = ints s (k + 1) := by
  simp [ints, List.range'_concat]

/-- The first block `0..K-1`: value `v` is new and scans the `v` values before it. -/
theorem ucCmps_first (K : Nat) : ∀ j, j ≤ K → ∀ rest,
    ucCmps (ints 0 j) (ints j (K - j) ++ rest) = ((List.range' j (K - j)).sum) + ucCmps (ints 0 K) rest := by
  intro j hj rest
  induction h : K - j generalizing j with
  | zero =>
    have : j = K := by omega
    subst this; simp [ints]
  | succ d ih =>
    rw [ints_succ]
    simp only [List.cons_append, ucCmps]
    rw [if_pos (by omega)]
    have hnot : ((j : Nat) : Int) ∉ ints 0 j := fun hm => by have := mem_ints.mp hm; omega
    rw [if_neg hnot, findCmps_absent _ _ hnot]
    have := ints_append 0 j
    simp only [Nat.zero_add] at this
    rw [this, ih (j + 1) (by omega) (by omega)]
    simp only [ints, List.length_map, List.length_range', List.range'_succ, List.sum_cons]
    omega

/-- A later block: value `v` is found after `v + 1` comparisons. -/
theorem ucCmps_later (K : Nat) : ∀ j, j ≤ K → ∀ rest,
    ucCmps (ints 0 K) (ints j (K - j) ++ rest) = ((List.range' (j + 1) (K - j)).sum) + ucCmps (ints 0 K) rest := by
  intro j hj rest
  induction h : K - j generalizing j with
  | zero => simp [ints]
  | succ d ih =>
    rw [ints_succ]
    simp only [List.cons_append, ucCmps]
    rw [if_pos (by omega)]
    have hin : ((j : Nat) : Int) ∈ ints 0 K := mem_ints.mpr ⟨by omega, by omega⟩
    rw [if_pos hin, findCmps_ints 0 K j (by omega) (by omega), ih (j + 1) (by omega) (by omega)]
    simp only [List.range'_succ, List.sum_cons]
    omega

theorem sum_range'_twice (s : Nat) : ∀ k, 2 * (List.range' s k).sum + k = k * k + 2 * (s * k)
  | 0 => by simp
  | k + 1 => by
    have ih := sum_range'_twice (s + 1) k
    rw [List.range'_succ, List.sum_cons]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at ih ⊢
    omega

/-- The column of `m` blocks `0..K-1` (`N = m·K` rows). -/
def blocks (K : Nat) : Nat → List Int
  | 0 => []
  | m + 1 => blocks K m ++ ints 0 K

theorem ucCmps_blocks_later (K : Nat) : ∀ m, ucCmps (ints 0 K) (List.flatten (List.replicate m (ints 0 K))) =
    m * (List.range' 1 K).sum
  | 0 => by simp [ucCmps]
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons]
    have := ucCmps_later K 0 (Nat.zero_le _) (List.flatten (List.replicate m (ints 0 K)))
    simp only [Nat.sub_zero, Nat.zero_add] at this
    rw [this, ucCmps_blocks_later K m, Nat.succ_mul]
    omega

/-- **dev's unsorted cache on `m + 1` blocks of `0..K-1`**: `K(K-1)/2 + m·K(K+1)/2`
`std::find` comparisons (stated as `2·cmps + K = K² + m·(K² + K)`, to stay in `Nat`):
`Θ(N·K)` for `N = (m + 1)·K`. -/
theorem unsorted_dev_cmps (K m : Nat) :
    2 * ucCmps [] (ints 0 K ++ List.flatten (List.replicate m (ints 0 K))) + K =
      K * K + m * (K * K + K) := by
  have h1 := ucCmps_first K 0 (Nat.zero_le _) (List.flatten (List.replicate m (ints 0 K)))
  simp only [Nat.sub_zero] at h1
  have e0 : ints 0 0 = [] := rfl
  rw [e0] at h1
  rw [h1, ucCmps_blocks_later]
  have s0 := sum_range'_twice 0 K
  have s1 := sum_range'_twice 1 K
  generalize (List.range' 0 K).sum = A at s0 ⊢
  generalize (List.range' 1 K).sum = B at s1 ⊢
  have hB : 2 * B = K * K + K := by
    simp only [Nat.one_mul] at s1; omega
  have hA : 2 * A + K = K * K := by simpa using s0
  have : 2 * (m * B) = m * (K * K + K) := by
    rw [← hB, Nat.mul_left_comm]
  rw [Nat.mul_add]
  omega

/-- #15867's `makeUnsorted` (:187-231): two passes over the `N` rows, `counts` (`V` cells),
`offsets` (`V + 1`), and one write per non-negative row; no comparison. -/
structure UCost where
  rows : Nat
  cells : Nat
  writes : Nat
  cmps : Nat
  deriving DecidableEq, Repr

def unsorted15867Cost (N V Nnn : Nat) : UCost := ⟨2 * N, 2 * V + 1, Nnn, 0⟩

theorem unsorted15867_cost (N V Nnn : Nat) :
    (unsorted15867Cost N V Nnn).cmps = 0 ∧ (unsorted15867Cost N V Nnn).rows = 2 * N ∧
    (unsorted15867Cost N V Nnn).cells = 2 * V + 1 := ⟨rfl, rfl, rfl⟩

/-- Example: 8 blocks of 16 values (`N = 128`): dev 1072 comparisons (+128 row reads),
#15867 0 comparisons, 256 row reads, 33 cells, 128 writes. -/
theorem unsorted_example :
    2 * ucCmps [] (ints 0 16 ++ List.flatten (List.replicate 7 (ints 0 16))) + 16 = 2 * 1072 + 16 := by
  rw [unsorted_dev_cmps]

/-! ## The sorted cache: per device (dev) or once (#15867) -/

/-- One sorted cache build: `validateOrder` (`N` rows), the backward scan for `maxValue`
(`≤ N`), the forward pass (`N`), and `2V` cells of `resize`. -/
def sortedBuild (N V : Nat) : Nat := 3 * N + 2 * V

/-- dev: each of the `T` devices slicing the table builds its own cache. -/
def sortedDev (T N V : Nat) : Nat := T * sortedBuild N V

/-- #15867: one slicer builds it; each device reads two spans (`readSorted`). Not counted:
serialising, sending and receiving the table. -/
def sorted15867 (T N V : Nat) : Nat := sortedBuild N V + 2 * T

theorem sorted_cost_15867_le (T N V : Nat) (hT : 2 ≤ T) (hW : 4 ≤ sortedBuild N V) :
    sorted15867 T N V ≤ sortedDev T N V := by
  unfold sorted15867 sortedDev
  generalize sortedBuild N V = W at hW ⊢
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 2 := ⟨T - 2, by omega⟩
  rw [Nat.add_mul]
  have : 4 * T' ≤ T' * W := by rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left T' hW
  omega

theorem sorted_cost_15867_one (N V : Nat) : sortedDev 1 N V < sorted15867 1 N V := by
  unfold sortedDev sorted15867; omega

/-! ## Per slice call: the cache lookup of `sliceByCached` -/

structure LCost where
  entryBuilds : Nat
  entryCmps : Nat
  intCmps : Nat
  deriving DecidableEq, Repr

/-- dev: every call builds an `Entry` and finds it at position `p` (`p + 1` comparisons). -/
def lookupDev (S p : Nat) : LCost := ⟨S, S * (p + 1), 0⟩

/-- #16281: the first call as dev, then `q + 1` integer comparisons in the remembered keys. -/
def lookup16281 (S p q : Nat) : LCost :=
  if S = 0 then ⟨0, 0, 0⟩ else ⟨1, p + 1, (S - 1) * (q + 1)⟩

theorem lookup_cost (S p q : Nat) :
    (lookup16281 S p q).entryBuilds ≤ (lookupDev S p).entryBuilds ∧
    (lookup16281 S p q).entryCmps ≤ (lookupDev S p).entryCmps ∧
    (lookup16281 S p q).intCmps = (S - 1) * (q + 1) := by
  unfold lookup16281 lookupDev
  by_cases hS : S = 0
  · subst hS; simp
  · rw [if_neg hS]
    refine ⟨by simp; omega, ?_, rfl⟩
    show p + 1 ≤ S * (p + 1)
    exact Nat.le_mul_of_pos_left _ (by omega)

/-! ## Per group: `GroupSlicer` -/

/-- Per group and associated table: `lower_bound` calls, selection rows copied, allocations
of a selection vector. -/
structure GCost where
  lbs : Nat
  copied : Nat
  allocs : Nat
  deriving DecidableEq, Repr

def GCost.le (x y : GCost) : Prop := x.lbs ≤ y.lbs ∧ x.copied ≤ y.copied ∧ x.allocs ≤ y.allocs

/-- dev, filtered sorted table (GroupSlicer.h:217-231): two `lower_bound`s, the slice of the
selection copied (`c'` rows, one allocation if any). -/
def groupDevSorted (c' : Nat) : GCost := ⟨2, c', if c' = 0 then 0 else 1⟩

/-- #16281: nothing for an empty group (`count == 0`). -/
def group16281Sorted (count c' : Nat) : GCost := if count = 0 then ⟨0, 0, 0⟩ else groupDevSorted c'

/-- dev, SmallGroups (GroupSlicer.h:183-196): the group is copied or intersected into a new
selection. -/
def groupDevSmall (g : Nat) : GCost := ⟨0, g, if g = 0 then 0 else 1⟩

/-- #16281: no copy without filter (or with a full one); otherwise as dev. -/
def group16281Small (filtered : Bool) (g : Nat) : GCost := if filtered then groupDevSmall g else ⟨0, 0, 0⟩

theorem group_cost_le (count c' g : Nat) (filtered : Bool) :
    (group16281Sorted count c').le (groupDevSorted c') ∧ (group16281Small filtered g).le (groupDevSmall g) := by
  unfold group16281Sorted group16281Small GCost.le
  constructor
  · by_cases h : count = 0
    · rw [if_pos h]; simp
    · rw [if_neg h]; omega
  · cases filtered
    · simp
    · simp

end SlicingCost
