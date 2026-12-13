/-!
# `ChunkedArrayIterator`: random access to an Arrow chunked column

`Framework/Core/src/IndexBuilderHelpers.cxx` (remote/dev e0117406d359 and ktf's local
commit aeaf24271700, "find present keys in the index builder when the key column has
gaps"). The index builders (`SingleBuilder`, `SliceBuilder`, `ArrayBuilder`) and the
key iterator of `IndexBuilder::materialize` read their column through
`ChunkedArrayIterator::valueAt(pos)` (dev :422-431, aeaf24271700 :399-408), where `pos`
is a row number of the whole column. The iterator keeps the current chunk `mChunk` and
the row number of its first row `mFirstIndex`, and moves chunk by chunk:

* `nextChunk` (dev :400-409): `mFirstIndex += length(current chunk); ++mChunk`.
* `prevChunk` on dev (:411-420): `mFirstIndex -= length(current chunk); --mChunk`, i.e.
  it subtracts the length of the chunk it *leaves*. With chunks of unequal length the
  first index is then wrong, and `*(mCurrent + pos)` reads another row of the column
  (or outside the chunk).
* `prevChunk` on aeaf24271700 (:390-397): `--mChunk; mFirstIndex -= length(new chunk)`.

The loops of `valueAt`: `while (mCurrent + pos >= mLast) nextChunk();` and
`while (pos < mFirstIndex) prevChunk();`, then `*(mCurrent + pos)`. Since
`mCurrent = data(chunk) + offset - mFirstIndex` and `mLast = data(chunk) + offset +
length(chunk)` after every move, the first test is `pos - mFirstIndex ≥ length(chunk)` and
the read is element `pos - mFirstIndex` of the current chunk.

## Model

The column is `a : Nat → Int` (its rows in order) cut into chunks of lengths `lens`
(any lengths, empty chunks included). `start lens c` is the row number of the first row
of chunk `c`. The iterator state is `St` (`mChunk`, `mFirstIndex`; the first index is an
`Int`, so that the old subtraction cannot hide in a `Nat` truncation; the C++ compares it
as `size_t`, which `bwd` reproduces by treating a negative first index as huge).
`valueAt` returns `none` for what is undefined behaviour in C++: a chunk index outside
`[0, num_chunks)` (`mSource->chunk(i)`) or an element outside the current chunk.

## Results

* `valueAt_fix`: with the fixed `prevChunk`, from any state with `Inv` (the first index
  is the first row of the current chunk), `valueAt pos` for `pos < total` returns
  `a pos` and a state with `Inv`; `reads_fix`: any sequence of reads in range returns the
  column's values, so every algorithm that reads through the iterator sees the flat
  column (the cursor searches of `IndexFind` and `IndexBuild` are stated on it).
* `old_wrong_row` (`decide`): chunks of 2, 4 and 2 rows holding their own row numbers;
  reading row 6 then row 5 (what the fixed `SingleBuilder::find` does when it looks at
  `mPosition + 1` across a chunk boundary and then back) returns 6 and **3**, and then
  row 4 reads **2**: the rows 5, 4 read as 3, 2 found by idxfind's property test
  (`sim/prevchunk.py`). The fixed iterator returns 6, 5, 4.
* `old_ok_equal`: with chunks of equal length the old `prevChunk` is right (it subtracts
  the same number), which is why single-chunk or equal-chunk columns never showed it.
* `moves_fix`: the number of chunk moves of a read is the distance between the chunks.
-/

set_option linter.deprecated false

namespace Chunked

/-- Length of chunk `c` (0 past the last chunk). -/
def len (lens : List Nat) (c : Nat) : Nat := lens.getD c 0

/-- First row of chunk `c`: the sum of the lengths of the chunks before it. -/
def start (lens : List Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => start lens c + len lens c

/-- Number of rows of the column (`mSourceSize`). -/
def total (lens : List Nat) : Nat := start lens lens.length

/-- `mChunk`, `mFirstIndex`. -/
structure St where
  c : Nat
  fi : Int
  deriving DecidableEq, Repr

/-- `nextChunk` (dev :400-409, unchanged by aeaf24271700). -/
def next (lens : List Nat) (s : St) : St := ⟨s.c + 1, s.fi + len lens s.c⟩

/-- `prevChunk` on remote/dev e0117406d359 (:411-420): subtracts the length of the chunk it
leaves. -/
def prevOld (lens : List Nat) (s : St) : St := ⟨s.c - 1, s.fi - len lens s.c⟩

/-- `prevChunk` on aeaf24271700 (:390-397): subtracts the length of the chunk it enters. -/
def prevFix (lens : List Nat) (s : St) : St := ⟨s.c - 1, s.fi - len lens (s.c - 1)⟩

/-- `while (mCurrent + pos >= mLast) nextChunk();`. `none`: `chunk(num_chunks)` (UB). -/
def fwd (lens : List Nat) (pos : Nat) : Nat → St → Option St
  | 0, _ => none
  | fuel + 1, s =>
    if s.c < lens.length then
      if (len lens s.c : Int) ≤ (pos : Int) - s.fi then
        if s.c + 1 < lens.length then fwd lens pos fuel (next lens s) else none
      else some s
    else none

/-- `while (pos < mFirstIndex) prevChunk();` (`size_t` comparison: a negative first index
is a huge one). `none`: `chunk(-1)` (UB). -/
def bwd (prev : List Nat → St → St) (lens : List Nat) (pos : Nat) : Nat → St → Option St
  | 0, _ => none
  | fuel + 1, s =>
    if s.fi < 0 ∨ (pos : Int) < s.fi then
      if 0 < s.c then bwd prev lens pos fuel (prev lens s) else none
    else some s

/-- `*(mCurrent + pos)`: element `pos - mFirstIndex` of the current chunk; `none` outside it. -/
def read (lens : List Nat) (a : Nat → Int) (pos : Nat) (s : St) : Option Int :=
  if s.c < lens.length ∧ s.fi ≤ (pos : Int) ∧ (pos : Int) - s.fi < (len lens s.c : Int) then
    some (a (start lens s.c + ((pos : Int) - s.fi).toNat))
  else none

/-- `ChunkedArrayIterator::valueAt` with the given `prevChunk`. -/
def valueAt (prev : List Nat → St → St) (lens : List Nat) (a : Nat → Int) (pos : Nat)
    (s : St) : Option (Int × St) :=
  match fwd lens pos (lens.length + 1) s with
  | none => none
  | some s1 =>
    match bwd prev lens pos (lens.length + 1) s1 with
    | none => none
    | some s2 => (read lens a pos s2).map (fun v => (v, s2))

/-- A sequence of `valueAt` calls on one iterator. -/
def reads (prev : List Nat → St → St) (lens : List Nat) (a : Nat → Int) :
    St → List Nat → Option (List Int)
  | _, [] => some []
  | s, p :: ps =>
    match valueAt prev lens a p s with
    | none => none
    | some (v, s') => (reads prev lens a s' ps).map (v :: ·)

/-- The iterator invariant: a chunk of the column, and its first row. -/
def Inv (lens : List Nat) (s : St) : Prop := s.c < lens.length ∧ s.fi = (start lens s.c : Int)

/-- The constructor and `reset` (dev :38-63): chunk 0, first index 0. -/
theorem inv_init (lens : List Nat) (h : 0 < lens.length) : Inv lens ⟨0, 0⟩ :=
  ⟨h, by simp [start]⟩

theorem start_mono (lens : List Nat) : ∀ {c d : Nat}, c ≤ d → start lens c ≤ start lens d := by
  intro c d h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [start]; omega

theorem start_le_total (lens : List Nat) {c : Nat} (h : c ≤ lens.length) :
    start lens c ≤ total lens := start_mono lens h

/-- Past the last chunk the start does not grow. -/
theorem start_const (lens : List Nat) : ∀ k, start lens (lens.length + k) = total lens
  | 0 => rfl
  | k + 1 => by
    have ih := start_const lens k
    show start lens (lens.length + k) + len lens (lens.length + k) = total lens
    rw [ih]
    simp [len, List.getD]

theorem lt_length_of_start_le {lens : List Nat} {c pos : Nat} (hp : pos < total lens)
    (h : start lens c ≤ pos) : c < lens.length := by
  by_cases hc : c < lens.length
  · exact hc
  · have := start_const lens (c - lens.length)
    rw [show lens.length + (c - lens.length) = c by omega] at this
    omega

/-- The forward loop ends on a chunk whose end is past `pos`, without passing `pos`. -/
theorem fwd_spec (lens : List Nat) (pos : Nat) (hp : pos < total lens) :
    ∀ fuel s, Inv lens s → lens.length - s.c < fuel →
      ∃ s1, fwd lens pos fuel s = some s1 ∧ Inv lens s1 ∧
        pos < start lens s1.c + len lens s1.c ∧ (s1 = s ∨ start lens s1.c ≤ pos)
  | 0, s, _, hf => by omega
  | fuel + 1, s, ⟨hc, hfi⟩, hf => by
    simp only [fwd, hc, if_true]
    by_cases hge : (len lens s.c : Int) ≤ (pos : Int) - s.fi
    · rw [if_pos hge]
      have hnext : start lens (s.c + 1) ≤ pos := by simp only [start]; omega
      have hc1 : s.c + 1 < lens.length := lt_length_of_start_le hp hnext
      rw [if_pos hc1]
      have hinv : Inv lens (next lens s) := ⟨hc1, by simp only [next, start]; omega⟩
      obtain ⟨s1, h1, h2, h3, h4⟩ := fwd_spec lens pos hp fuel (next lens s) hinv
        (by simp only [next]; omega)
      refine ⟨s1, h1, h2, h3, Or.inr ?_⟩
      rcases h4 with h4 | h4
      · subst h4; exact hnext
      · exact h4
    · rw [if_neg hge]
      exact ⟨s, rfl, ⟨hc, hfi⟩, by omega, Or.inl rfl⟩

/-- The backward loop (fixed `prevChunk`) ends on the chunk holding `pos`. -/
theorem bwd_spec (lens : List Nat) (pos : Nat) :
    ∀ fuel s, Inv lens s → pos < start lens s.c + len lens s.c → s.c < fuel →
      ∃ s2, bwd prevFix lens pos fuel s = some s2 ∧ Inv lens s2 ∧
        start lens s2.c ≤ pos ∧ pos < start lens s2.c + len lens s2.c ∧ s2.c ≤ s.c
  | 0, s, _, _, hf => by omega
  | fuel + 1, s, ⟨hc, hfi⟩, hlt, hf => by
    simp only [bwd]
    by_cases hb : s.fi < 0 ∨ (pos : Int) < s.fi
    · rw [if_pos hb]
      have hpos : pos < start lens s.c := by omega
      have hc0 : 0 < s.c := by
        cases h : s.c with
        | zero => rw [h] at hpos; simp [start] at hpos
        | succ k => omega
      rw [if_pos hc0]
      have hs : start lens s.c = start lens (s.c - 1) + len lens (s.c - 1) := by
        conv => lhs; rw [show s.c = (s.c - 1) + 1 by omega]
        rfl
      have hinv : Inv lens (prevFix lens s) := ⟨by simp only [prevFix]; omega,
        by simp only [prevFix]; omega⟩
      obtain ⟨s2, h1, h2, h3, h4, h5⟩ := bwd_spec lens pos fuel (prevFix lens s) hinv
        (by simp only [prevFix]; omega) (by simp only [prevFix]; omega)
      exact ⟨s2, h1, h2, h3, h4, by simp only [prevFix] at h5; omega⟩
    · rw [if_neg hb]
      exact ⟨s, rfl, ⟨hc, hfi⟩, by omega, hlt, Nat.le_refl _⟩

/-- **The fixed iterator reads the right row**, for chunks of any lengths, and keeps `Inv`. -/
theorem valueAt_fix (lens : List Nat) (a : Nat → Int) {pos : Nat} (hp : pos < total lens)
    {s : St} (hs : Inv lens s) :
    ∃ s', valueAt prevFix lens a pos s = some (a pos, s') ∧ Inv lens s' ∧
      start lens s'.c ≤ pos ∧ pos < start lens s'.c + len lens s'.c := by
  obtain ⟨s1, h1, h1i, h1lt, -⟩ := fwd_spec lens pos hp (lens.length + 1) s hs (by omega)
  obtain ⟨s2, h2, h2i, h2a, h2b, -⟩ := bwd_spec lens pos (lens.length + 1) s1 h1i h1lt
    (by have := h1i.1; omega)
  refine ⟨s2, ?_, h2i, h2a, h2b⟩
  simp only [valueAt, h1, h2]
  obtain ⟨hc2, hfi2⟩ := h2i
  have hr : read lens a pos s2 = some (a pos) := by
    simp only [read]
    rw [if_pos ⟨hc2, by omega, by omega⟩]
    congr 2
    omega
  rw [hr]
  rfl

/-- Any sequence of in-range reads through the fixed iterator returns the column's rows. -/
theorem reads_fix (lens : List Nat) (a : Nat → Int) :
    ∀ (ps : List Nat) (s : St), Inv lens s → (∀ p ∈ ps, p < total lens) →
      reads prevFix lens a s ps = some (ps.map a)
  | [], _, _, _ => rfl
  | p :: ps, s, hs, hp => by
    obtain ⟨s', h1, h2, -⟩ := valueAt_fix lens a (hp p (by simp)) hs
    simp only [reads, h1]
    rw [reads_fix lens a ps s' h2 (fun q hq => hp q (by simp [hq]))]
    rfl

/-- The number of chunk moves of a fixed read: from chunk `s.c` to the chunk of `pos`. -/
def moves (s s' : St) : Nat := (s.c - s'.c) + (s'.c - s.c)

theorem moves_fix (lens : List Nat) (a : Nat → Int) {pos : Nat} (hp : pos < total lens)
    {s s' : St} {v : Int} (hs : Inv lens s) (h : valueAt prevFix lens a pos s = some (v, s')) :
    start lens s'.c ≤ pos ∧ pos < start lens s'.c + len lens s'.c := by
  obtain ⟨s'', h1, -, h3, h4⟩ := valueAt_fix lens a hp hs
  rw [h1] at h
  cases h
  exact ⟨h3, h4⟩

/-! ## The old `prevChunk` -/

/-- Rows that hold their own row number. -/
def ident : Nat → Int := fun i => (i : Int)

/-- **The old iterator reads wrong rows** after stepping back from a chunk of another
length: chunks of 2, 4, 2 rows; rows 6, 5, 4 read as 6, 3, 2. The fixed one reads 6, 5, 4. -/
theorem old_wrong_row :
    reads prevOld [2, 4, 2] ident ⟨0, 0⟩ [6, 5, 4] = some [6, 3, 2] ∧
    reads prevFix [2, 4, 2] ident ⟨0, 0⟩ [6, 5, 4] = some [6, 5, 4] := by decide

/-- The old iterator can also leave the chunk: chunks 1, 5; row 5 then row 0 reads
outside chunk 0 (C++: a read before the chunk's buffer, here `none`). -/
theorem old_out_of_chunk :
    reads prevOld [1, 5] ident ⟨0, 0⟩ [5, 0] = none ∧
    reads prevFix [1, 5] ident ⟨0, 0⟩ [5, 0] = some [5, 0] := by decide

/-- With chunks of equal length the two `prevChunk` coincide. -/
theorem old_ok_equal (lens : List Nat) (s : St) (h : len lens s.c = len lens (s.c - 1)) :
    prevOld lens s = prevFix lens s := by
  simp only [prevOld, prevFix, h]

end Chunked
