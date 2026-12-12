import DplLean.Cost

/-!
# Fix for regression 2 of #16330: geometric per-cell slack

**Status.** Folded into #16330 together with arenafix1 and merged as 0d267ec5d787:
`sappend` is `SlotArena::appendToInput` on `dev` (0d267ec5d787 SlotArena.cxx:45-76),
`sprepare`/`scold` are `prepareAppend` + `AppendRef::finish` (0d267ec5d787
SlotArena.cxx:78-95; the relocation's reserve goes through arenafix1's `grow`, which
changes only the capacity, not the layout modelled here). `ArenaCurrent` combines this file with
the capacity hint of `CostFix1` and restates the guarantees for the merged code.

`SlotArena::appendToInput` on d02b8fc3be05 relocates a cell to the tail whenever another
cell was appended after it, so interleaved arrivals cost `≥ K·P(P−1)` moves per timeslice
(`Cost.reloc_lower`, `Cost.relocLB_interleaved`). The fix (O2 session arenafix2) gives
each cell a capacity:

* `InputCell` gets `capacity ≥ count`; `[offset + count, offset + capacity)` is the cell's
  slack (null pointers), which no other cell uses.
* `appendToInput(i, src)`, `s = src.size()`:
  1. an empty cell restarts at the tail with capacity 0;
  2. if `count + s ≤ capacity`, the messages are moved into the slack;
  3. else, if the cell's extent ends at the tail (`offset + capacity == size()`), its
     slack is dropped (`resize(offset + count)`), the messages are `insert`ed at the end,
     and the capacity becomes `count + s` (the common, in-order path: as before, one move
     per message and geometric growth);
  4. else the cell is relocated to the tail with capacity `2·(count + s)`: one
     `resize(size() + 2·(count + s))`, `count` moves of the old messages, `s` moves of
     the new ones; the rest is the new slack.
* `prepareAppend` (the cold paths: expiration, `consumeExistingInputsForTimeslice`) drops
  the slack of a cell whose extent ends at the tail, and otherwise relocates as before
  with no slack; `AppendRef::finish` sets `capacity = count`.
* `clearInput`, `dropInput`, `clear` are unchanged: they read only `offset`/`count`, and
  an empty cell's capacity is never read (step 1 resets it).

This file proves:
* `sappend_spec`, `scold_spec`, `sdropInput_spec`, `sclearInput_spec`, `sclear_inv`,
  `sconsumeAll_inv`: every operation keeps `SInv`: the `Arena.lean` invariant
  (`Arena.Inv` of the arena without capacities: cells are whole header/payload groups and
  do not overlap) plus `Ext` (each non-empty cell's extent `[off, off + cap)` lies in the
  buffer, holds the cell, and extents do not overlap). `lookups_total`: so every lookup of
  a part a cell holds succeeds (`Arena.lookup_total`). Appends read back the old messages
  then the new ones, and every other cell reads the same.
* `fix2_run_inv`: along any timeslice of whole-group appends the invariant holds.
* `fix2_moves_le`: **from the arena `consumeAll` leaves, with any initial capacity, any
  timeslice of appends in any arrival order makes at most `17·N` moves for `N` messages**,
  and the buffer, holes and slack included, is at most `4·N` long (`len ≤ 4N`), its
  capacity at most `max(cap0, 8N)`. The constant counts every element the buffer creates
  (nulls of the slack included) as a move. `fix2_interleaved`: K × P interleaved costs
  ≤ `34·K·P` moves, against `≥ K·P(P−1)` before the fix.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace DPL.CostFix2

open DPL.Arena DPL.Cost

structure SCell where
  off : Nat
  cnt : Nat
  cap : Nat
  deriving DecidableEq, Repr

/-- `SlotArena` with per-cell capacities. -/
structure SArena where
  n : Nat
  len : Nat
  buf : Nat → Msg
  cell : Nat → SCell

/-- Forget the capacities: the `Arena` of `Arena.lean`. -/
def SArena.base (a : SArena) : Arena :=
  ⟨a.n, a.len, a.buf, fun k => ⟨(a.cell k).off, (a.cell k).cnt⟩⟩

@[simp] theorem base_n (a : SArena) : a.base.n = a.n := rfl
@[simp] theorem base_len (a : SArena) : a.base.len = a.len := rfl
@[simp] theorem base_buf (a : SArena) : a.base.buf = a.buf := rfl
@[simp] theorem base_cell (a : SArena) (k : Nat) : a.base.cell k = ⟨(a.cell k).off, (a.cell k).cnt⟩ := rfl

def sfresh (n : Nat) : SArena := ⟨n, 0, fun _ => .null, fun _ => ⟨0, 0, 0⟩⟩

def upd (a : SArena) (i : Nat) (c : SCell) : Nat → SCell := fun k => if k = i then c else a.cell k

/-- The cell `appendToInput` works with: an empty cell restarts at the tail. -/
def start (a : SArena) (i : Nat) : SCell := if (a.cell i).cnt = 0 then ⟨a.len, 0, 0⟩ else a.cell i

/-- Relocate cell `i` to the tail with capacity `newCap`, then put `ms` after its
messages. The old range keeps moved-from nulls. -/
def reloc (a : SArena) (i : Nat) (ms : List Msg) (newCap : Nat) : SArena :=
  { a with
    len := a.len + newCap
    buf := fun j =>
      if a.len ≤ j then
        (if j < a.len + (a.cell i).cnt then a.buf ((a.cell i).off + (j - a.len))
         else ms.getD (j - a.len - (a.cell i).cnt) .null)
      else if (a.cell i).off ≤ j ∧ j < (a.cell i).off + (a.cell i).cnt then .null else a.buf j
    cell := upd a i ⟨a.len, (a.cell i).cnt + ms.length, newCap⟩ }

/-- `SlotArena::appendToInput(i, src)` with the fix. -/
def sappend (a : SArena) (i : Nat) (ms : List Msg) : SArena :=
  let c := start a i
  let s := ms.length
  if s = 0 then a
  else if c.cnt + s ≤ c.cap then
    { a with
      buf := fun j => if c.off + c.cnt ≤ j ∧ j < c.off + c.cnt + s then ms.getD (j - (c.off + c.cnt)) .null else a.buf j
      cell := upd a i ⟨c.off, c.cnt + s, c.cap⟩ }
  else if c.off + c.cap = a.len then
    { a with
      len := c.off + c.cnt + s
      buf := fun j => if c.off + c.cnt ≤ j then ms.getD (j - (c.off + c.cnt)) .null else a.buf j
      cell := upd a i ⟨c.off, c.cnt + s, c.cnt + s⟩ }
  else reloc a i ms (2 * (c.cnt + s))

/-! ## The invariant -/

def WFAll (a : SArena) : Prop := ∀ i, i < a.n → WF (cellView a.base i) = true

def Ext (a : SArena) : Prop :=
  (∀ i, i < a.n → 0 < (a.cell i).cnt → (a.cell i).cnt ≤ (a.cell i).cap ∧ (a.cell i).off + (a.cell i).cap ≤ a.len) ∧
  (∀ i k, i < a.n → k < a.n → i ≠ k → 0 < (a.cell i).cnt → 0 < (a.cell k).cnt →
     (a.cell i).off + (a.cell i).cap ≤ (a.cell k).off ∨ (a.cell k).off + (a.cell k).cap ≤ (a.cell i).off)

def SInv (a : SArena) : Prop := WFAll a ∧ Ext a

theorem SInv.base {a : SArena} (h : SInv a) : Inv a.base := by
  obtain ⟨hw, hb, hd⟩ := h
  refine ⟨fun i hi => ⟨fun h0 => ?_, hw i hi⟩, fun i k hi hk hik h1 h2 => ?_⟩
  · simp only [base_cell, base_len] at h0 ⊢
    have := hb i hi h0; omega
  · simp only [base_cell] at h1 h2 ⊢
    have := hb i hi h1; have := hb k hk h2
    rcases hd i k hi hk hik h1 h2 with x | x <;> omega

/-- Every lookup of a part a cell holds succeeds (`Arena.lookup_total`). -/
theorem lookups_total {a : SArena} (h : SInv a) {i p : Nat} (hi : i < a.n)
    (hp : p < nparts (cellView a.base i)) :
    (∃ sp si, getHeader (cellView a.base i) p = .ok (.hdr sp si)) ∧
    ∃ m, getPayload (cellView a.base i) p = .ok m :=
  lookup_total h.base hi hp

theorem sfresh_inv (n : Nat) : SInv (sfresh n) := by
  refine ⟨fun i _ => ?_, fun i _ h => ?_, fun i k _ _ _ h => ?_⟩
  · simp [sfresh, cellView, view, WF, SArena.base]
  · simp [sfresh] at h
  · simp [sfresh] at h

/-! ## Views -/

theorem view_eq_of {b : Arena} {c : Cell} {l : List Msg} (hl : l.length = c.cnt)
    (h : ∀ j, j < c.cnt → b.buf (c.off + j) = l.getD j .null) : view b c = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro j h1 h2
    simp only [view, List.getElem_map, List.getElem_range]
    rw [h j (by simpa using h1), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

theorem getD_view_append (a : Arena) (c : Cell) (ms : List Msg) (j : Nat) :
    (view a c ++ ms).getD j .null = if j < c.cnt then a.buf (c.off + j) else ms.getD (j - c.cnt) .null := by
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i hj
    rw [List.getElem?_append_left (by simpa using hj)]
    simp [view, hj]
  · rename_i hj
    rw [List.getElem?_append_right (by simp; omega)]
    simp [List.getD_eq_getElem?_getD]

theorem cellView_eq (a : SArena) (i : Nat) :
    cellView a.base i = view a.base ⟨(a.cell i).off, (a.cell i).cnt⟩ := rfl

/-- Frame: a step that changes only cell `i` and the buffer inside `i`'s extent (or past
the old end), keeps `SInv` provided the new cell `i` is well placed, and leaves the other
cells reading the same. -/
theorem step_inv {a b : SArena} (h : SInv a) {i : Nat} (hi : i < a.n)
    (hn : b.n = a.n)
    (hcell : ∀ k, k ≠ i → b.cell k = a.cell k)
    (hbuf : ∀ j, j < a.len →
      ((a.cell i).cnt = 0 ∨ j < (a.cell i).off ∨ (a.cell i).off + (a.cell i).cap ≤ j) → b.buf j = a.buf j)
    (hlen : ∀ k, k < a.n → k ≠ i → 0 < (a.cell k).cnt → (a.cell k).off + (a.cell k).cap ≤ b.len)
    (hnew : 0 < (b.cell i).cnt → (b.cell i).cnt ≤ (b.cell i).cap ∧ (b.cell i).off + (b.cell i).cap ≤ b.len)
    (hdisj : ∀ k, k < a.n → k ≠ i → 0 < (a.cell k).cnt → 0 < (b.cell i).cnt →
      (a.cell k).off + (a.cell k).cap ≤ (b.cell i).off ∨ (b.cell i).off + (b.cell i).cap ≤ (a.cell k).off)
    (hwf : WF (cellView b.base i) = true) :
    SInv b ∧ ∀ k, k < a.n → k ≠ i → cellView b.base k = cellView a.base k := by
  obtain ⟨hw, hb, hd⟩ := h
  have hsame : ∀ k, k < a.n → k ≠ i → cellView b.base k = cellView a.base k := by
    intro k hk hki
    rw [cellView_eq, cellView_eq, hcell k hki]
    apply view_congr rfl
    intro j hj
    simp only [base_buf] at hj ⊢
    have hk0 : 0 < (a.cell k).cnt := by omega
    have := hb k hk hk0
    apply hbuf _ (by omega)
    by_cases hi0 : (a.cell i).cnt = 0
    · exact Or.inl hi0
    · right
      rcases hd k i hk hi hki hk0 (by omega) with x | x
      · left; omega
      · right; omega
  refine ⟨⟨fun k hk => ?_, fun k hk hk0 => ?_, fun k l hk hl hkl hk0 hl0 => ?_⟩, hsame⟩
  · rw [hn] at hk
    by_cases e : k = i
    · subst e; exact hwf
    · rw [hsame k hk e]; exact hw k hk
  · rw [hn] at hk
    by_cases e : k = i
    · subst e; exact hnew hk0
    · rw [hcell k e] at hk0 ⊢
      exact ⟨(hb k hk hk0).1, hlen k hk e hk0⟩
  · rw [hn] at hk hl
    by_cases ek : k = i
    · subst ek
      have el : l ≠ k := fun x => hkl x.symm
      rw [hcell l el] at hl0 ⊢
      rcases hdisj l hl el hl0 hk0 with x | x
      · exact Or.inr x
      · exact Or.inl x
    by_cases el : l = i
    · subst el
      rw [hcell k ek] at hk0 ⊢
      exact hdisj k hk ek hk0 hl0
    rw [hcell k ek] at hk0 ⊢; rw [hcell l el] at hl0 ⊢
    exact hd k l hk hl hkl hk0 hl0

/-- What `sappend` guarantees. -/
theorem sappend_spec {a : SArena} (h : SInv a) {i : Nat} (hi : i < a.n) {ms : List Msg}
    (hms : WF ms = true) :
    SInv (sappend a i ms) ∧ cellView (sappend a i ms).base i = cellView a.base i ++ ms ∧
      ∀ k, k < a.n → k ≠ i → cellView (sappend a i ms).base k = cellView a.base k := by
  have hb := h.2.1
  have hd := h.2.2
  have hwi : WF (cellView a.base i) = true := h.1 i hi
  by_cases hs : ms.length = 0
  · have : ms = [] := List.eq_nil_of_length_eq_zero hs
    subst this
    have e : sappend a i [] = a := by simp [sappend]
    rw [e]; exact ⟨h, by simp, fun _ _ _ => rfl⟩
  -- the generic shape of the new cell i's view
  have target : ∀ (b : SArena) (off : Nat), (∀ j, j < (a.cell i).cnt + ms.length →
      b.buf (off + j) = if j < (a.cell i).cnt then a.buf ((a.cell i).off + j)
        else ms.getD (j - (a.cell i).cnt) .null) →
      view b.base ⟨off, (a.cell i).cnt + ms.length⟩ = cellView a.base i ++ ms := by
    intro b off hbj
    apply view_eq_of (by simp [cellView_eq])
    intro j hj
    rw [cellView_eq, getD_view_append]
    exact hbj j hj
  -- the other cells end before cell i's extent when that extent ends at the tail
  have before : ∀ k, k < a.n → k ≠ i → 0 < (a.cell k).cnt → 0 < (a.cell i).cnt →
      (a.cell i).off + (a.cell i).cap = a.len → (a.cell k).off + (a.cell k).cap ≤ (a.cell i).off := by
    intro k hk hki hk0 hi0 ht
    have := hb k hk hk0; have := hb i hi hi0
    rcases hd k i hk hi hki hk0 hi0 with x | x
    · exact x
    · omega
  have hwf' : WF (cellView a.base i ++ ms) = true := WF_append _ _ hwi hms
  -- a step described by its fields
  have finish : ∀ (off cap : Nat) (bf : Nat → Msg),
      (sappend a i ms).n = a.n →
      (∀ k, (sappend a i ms).cell k = if k = i then ⟨off, (a.cell i).cnt + ms.length, cap⟩ else a.cell k) →
      (∀ j, (sappend a i ms).buf j = bf j) →
      (∀ j, j < (a.cell i).cnt + ms.length →
        bf (off + j) = if j < (a.cell i).cnt then a.buf ((a.cell i).off + j)
          else ms.getD (j - (a.cell i).cnt) .null) →
      (∀ j, j < a.len →
        ((a.cell i).cnt = 0 ∨ j < (a.cell i).off ∨ (a.cell i).off + (a.cell i).cap ≤ j) → bf j = a.buf j) →
      (∀ k, k < a.n → k ≠ i → 0 < (a.cell k).cnt → (a.cell k).off + (a.cell k).cap ≤ (sappend a i ms).len) →
      ((a.cell i).cnt + ms.length ≤ cap ∧ off + cap ≤ (sappend a i ms).len) →
      (∀ k, k < a.n → k ≠ i → 0 < (a.cell k).cnt →
        (a.cell k).off + (a.cell k).cap ≤ off ∨ off + cap ≤ (a.cell k).off) →
      SInv (sappend a i ms) ∧ cellView (sappend a i ms).base i = cellView a.base i ++ ms ∧
        ∀ k, k < a.n → k ≠ i → cellView (sappend a i ms).base k = cellView a.base k := by
    intro off cap bf eN eC eB hnew hold hlen hcap hdis
    have hv : cellView (sappend a i ms).base i = cellView a.base i ++ ms := by
      rw [cellView_eq, eC i, if_pos rfl]
      apply target
      intro j hj; rw [eB]; exact hnew j hj
    have := step_inv (b := sappend a i ms) h hi eN
      (fun k hk => by rw [eC k, if_neg hk])
      (fun j hj hj' => by rw [eB]; exact hold j hj hj')
      hlen
      (fun _ => by rw [eC i, if_pos rfl]; exact hcap)
      (fun k hk hki hk0 _ => by rw [eC i, if_pos rfl]; exact hdis k hk hki hk0)
      (by rw [hv]; exact hwf')
    exact ⟨this.1, hv, this.2⟩
  by_cases h0 : (a.cell i).cnt = 0
  · -- first arrival: restart at the tail, grow there
    have hst : start a i = ⟨a.len, 0, 0⟩ := by simp [start, h0]
    have e : sappend a i ms =
        { a with
          len := a.len + 0 + ms.length
          buf := fun j => if a.len + 0 ≤ j then ms.getD (j - (a.len + 0)) .null else a.buf j
          cell := upd a i ⟨a.len, 0 + ms.length, 0 + ms.length⟩ } := by
      simp only [sappend, hst, if_neg hs]
      rw [if_neg (by omega), if_pos (by omega)]
    apply finish a.len ((a.cell i).cnt + ms.length)
      (fun j => if a.len + 0 ≤ j then ms.getD (j - (a.len + 0)) .null else a.buf j)
      (by rw [e]) (fun k => by rw [e]; simp only [upd, h0]) (fun j => by rw [e])
    · intro j hj; simp [h0]
    · intro j hj _; rw [if_neg (by omega)]
    · intro k hk hki hk0; have := hb k hk hk0; rw [e]; simp only; omega
    · rw [e]; simp only; omega
    · intro k hk hki hk0; have := hb k hk hk0; left; omega
  have hst : start a i = a.cell i := by simp [start, h0]
  have hi0 : 0 < (a.cell i).cnt := by omega
  have hbi := hb i hi hi0
  by_cases hfit : (a.cell i).cnt + ms.length ≤ (a.cell i).cap
  · -- into the slack
    have e : sappend a i ms =
        { a with
          buf := fun j => if (a.cell i).off + (a.cell i).cnt ≤ j ∧ j < (a.cell i).off + (a.cell i).cnt + ms.length
            then ms.getD (j - ((a.cell i).off + (a.cell i).cnt)) .null else a.buf j
          cell := upd a i ⟨(a.cell i).off, (a.cell i).cnt + ms.length, (a.cell i).cap⟩ } := by
      simp only [sappend, hst, if_neg hs, if_pos hfit]
    apply finish (a.cell i).off (a.cell i).cap
      (fun j => if (a.cell i).off + (a.cell i).cnt ≤ j ∧ j < (a.cell i).off + (a.cell i).cnt + ms.length
            then ms.getD (j - ((a.cell i).off + (a.cell i).cnt)) .null else a.buf j)
      (by rw [e]) (fun k => by rw [e]; rfl) (fun j => by rw [e])
    · intro j hj
      by_cases hjc : j < (a.cell i).cnt
      · rw [if_neg (by omega), if_pos hjc]
      · rw [if_pos (by omega), if_neg hjc]; congr 1; omega
    · intro j hj hj'; rw [if_neg (by omega)]
    · intro k hk hki hk0; rw [e]; exact (hb k hk hk0).2
    · rw [e]; exact ⟨hfit, hbi.2⟩
    · intro k hk hki hk0
      rcases hd k i hk hi hki hk0 hi0 with x | x
      · exact Or.inl x
      · exact Or.inr x
  by_cases ht : (a.cell i).off + (a.cell i).cap = a.len
  · -- the extent ends at the tail: grow it in place
    have e : sappend a i ms =
        { a with
          len := (a.cell i).off + (a.cell i).cnt + ms.length
          buf := fun j => if (a.cell i).off + (a.cell i).cnt ≤ j then ms.getD (j - ((a.cell i).off + (a.cell i).cnt)) .null else a.buf j
          cell := upd a i ⟨(a.cell i).off, (a.cell i).cnt + ms.length, (a.cell i).cnt + ms.length⟩ } := by
      simp only [sappend, hst, if_neg hs, if_neg hfit, if_pos ht]
    apply finish (a.cell i).off ((a.cell i).cnt + ms.length)
      (fun j => if (a.cell i).off + (a.cell i).cnt ≤ j then ms.getD (j - ((a.cell i).off + (a.cell i).cnt)) .null else a.buf j)
      (by rw [e]) (fun k => by rw [e]; rfl) (fun j => by rw [e])
    · intro j hj
      by_cases hjc : j < (a.cell i).cnt
      · rw [if_neg (by omega), if_pos hjc]
      · rw [if_pos (by omega), if_neg hjc]; congr 1; omega
    · intro j hj hj'; rw [if_neg (by omega)]
    · intro k hk hki hk0; have := before k hk hki hk0 hi0 ht; rw [e]; simp only; omega
    · rw [e]; simp only; omega
    · intro k hk hki hk0; have := before k hk hki hk0 hi0 ht; left; exact this
  · -- relocate with slack
    have e : sappend a i ms = reloc a i ms (2 * ((a.cell i).cnt + ms.length)) := by
      simp only [sappend, hst, if_neg hs, if_neg hfit, if_neg ht]
    apply finish a.len (2 * ((a.cell i).cnt + ms.length)) (reloc a i ms (2 * ((a.cell i).cnt + ms.length))).buf
      (by rw [e]; rfl) (fun k => by rw [e]; rfl) (fun j => by rw [e])
    · intro j hj
      simp only [reloc]
      rw [if_pos (by omega)]
      by_cases hjc : j < (a.cell i).cnt
      · rw [if_pos (by omega), if_pos hjc]; congr 1; omega
      · rw [if_neg (by omega), if_neg hjc]; congr 1; omega
    · intro j hj hj'
      simp only [reloc]
      rw [if_neg (by omega), if_neg (by omega)]
    · intro k hk hki hk0; have := hb k hk hk0; rw [e]; simp only [reloc]; omega
    · rw [e]; simp only [reloc]; omega
    · intro k hk hki hk0; have := hb k hk hk0; left; omega

/-! ## The cold paths and the other operations -/

/-- `SlotArena::prepareAppend(i)` with the fix: an empty cell restarts at the tail; a cell
whose extent ends at the tail drops its slack (`messages.resize(offset + count)`);
otherwise the cell is relocated as before, with no slack. -/
def sprepare (a : SArena) (i : Nat) : SArena :=
  if (a.cell i).cnt = 0 then { a with cell := upd a i ⟨a.len, 0, 0⟩ }
  else if (a.cell i).off + (a.cell i).cap = a.len then
    { a with len := (a.cell i).off + (a.cell i).cnt
             cell := upd a i ⟨(a.cell i).off, (a.cell i).cnt, (a.cell i).cnt⟩ }
  else reloc a i [] (a.cell i).cnt

/-- `prepareAppend` + `push_back`s + `AppendRef::finish` (which sets `capacity = count`):
after `sprepare` the cell ends at the tail with no slack, so this is `sappend`. -/
def scold (a : SArena) (i : Nat) (ms : List Msg) : SArena := sappend (sprepare a i) i ms

theorem sprepare_spec {a : SArena} (h : SInv a) {i : Nat} (hi : i < a.n) :
    (sprepare a i).n = a.n ∧ SInv (sprepare a i) ∧ cellView (sprepare a i).base i = cellView a.base i ∧
      ∀ k, k < a.n → k ≠ i → cellView (sprepare a i).base k = cellView a.base k := by
  have hb := h.2.1
  have hd := h.2.2
  by_cases h0 : (a.cell i).cnt = 0
  · have e : sprepare a i = { a with cell := upd a i ⟨a.len, 0, 0⟩ } := by simp [sprepare, h0]
    have hv : cellView (sprepare a i).base i = cellView a.base i := by
      rw [cellView_eq, cellView_eq, e]; simp [upd, view, h0]
    have := step_inv (b := sprepare a i) h hi (by rw [e])
      (fun k hk => by rw [e]; simp [upd, hk])
      (fun j _ _ => by rw [e])
      (fun k hk _ hk0 => by rw [e]; exact (hb k hk hk0).2)
      (fun h1 => by rw [e] at h1 ⊢; simp [upd] at h1)
      (fun k _ _ _ h1 => by rw [e] at h1 ⊢; simp [upd] at h1)
      (by rw [hv]; exact h.1 i hi)
    exact ⟨by rw [e], this.1, hv, this.2⟩
  have hi0 : 0 < (a.cell i).cnt := by omega
  have hbi := hb i hi hi0
  by_cases ht : (a.cell i).off + (a.cell i).cap = a.len
  · have e : sprepare a i = { a with len := (a.cell i).off + (a.cell i).cnt
                                     cell := upd a i ⟨(a.cell i).off, (a.cell i).cnt, (a.cell i).cnt⟩ } := by
      simp [sprepare, h0, ht]
    have before : ∀ k, k < a.n → k ≠ i → 0 < (a.cell k).cnt → (a.cell k).off + (a.cell k).cap ≤ (a.cell i).off := by
      intro k hk hki hk0
      have := hb k hk hk0
      rcases hd k i hk hi hki hk0 hi0 with x | x
      · exact x
      · omega
    have hv : cellView (sprepare a i).base i = cellView a.base i := by
      rw [cellView_eq, cellView_eq, e]; simp only [upd, ite_true]
      apply view_congr (by rfl); intro j _; rfl
    have := step_inv (b := sprepare a i) h hi (by rw [e])
      (fun k hk => by rw [e]; simp [upd, hk])
      (fun j _ _ => by rw [e])
      (fun k hk hki hk0 => by have := before k hk hki hk0; rw [e]; simp only; omega)
      (fun _ => by rw [e]; simp [upd])
      (fun k hk hki hk0 _ => by have := before k hk hki hk0; rw [e]; simp [upd]; omega)
      (by rw [hv]; exact h.1 i hi)
    exact ⟨by rw [e], this.1, hv, this.2⟩
  · have e : sprepare a i = reloc a i [] (a.cell i).cnt := by simp [sprepare, h0, ht]
    have hv : cellView (sprepare a i).base i = cellView a.base i := by
      rw [cellView_eq, cellView_eq, e]
      simp only [reloc, upd, ite_true, List.length_nil, Nat.add_zero]
      apply view_congr (by rfl)
      intro j hj
      simp only [base_buf] at hj ⊢
      rw [if_pos (by omega), if_pos (by omega)]; congr 1; omega
    have := step_inv (b := sprepare a i) h hi (by rw [e]; rfl)
      (fun k hk => by rw [e]; simp [reloc, upd, hk])
      (fun j hj hj' => by rw [e]; simp only [reloc]; rw [if_neg (by omega), if_neg (by omega)])
      (fun k hk hki hk0 => by have := hb k hk hk0; rw [e]; simp only [reloc]; omega)
      (fun _ => by rw [e]; simp [reloc, upd])
      (fun k hk hki hk0 _ => by have := hb k hk hk0; rw [e]; simp [reloc, upd]; omega)
      (by rw [hv]; exact h.1 i hi)
    exact ⟨by rw [e]; rfl, this.1, hv, this.2⟩

/-- The cold append (expiration handlers, `consumeExistingInputsForTimeslice`). -/
theorem scold_spec {a : SArena} (h : SInv a) {i : Nat} (hi : i < a.n) {ms : List Msg}
    (hms : WF ms = true) :
    SInv (scold a i ms) ∧ cellView (scold a i ms).base i = cellView a.base i ++ ms ∧
      ∀ k, k < a.n → k ≠ i → cellView (scold a i ms).base k = cellView a.base k := by
  obtain ⟨hn, h1, hv, ho⟩ := sprepare_spec h hi
  obtain ⟨h2, hv2, ho2⟩ := sappend_spec h1 (by rw [hn]; exact hi) hms
  refine ⟨h2, by unfold scold; rw [hv2, hv], fun k hk hki => ?_⟩
  unfold scold; rw [ho2 k (by rw [hn]; exact hk) hki, ho k hk hki]

/-- `SlotArena::dropInput(i)`, unchanged: the capacity is left as it is. -/
def sdropInput (a : SArena) (i : Nat) : SArena :=
  { a with buf := fun j => if (a.cell i).off ≤ j ∧ j < (a.cell i).off + (a.cell i).cnt then .null else a.buf j
           cell := upd a i ⟨(a.cell i).off, 0, (a.cell i).cap⟩ }

theorem sdropInput_spec {a : SArena} (h : SInv a) {i : Nat} (hi : i < a.n) :
    SInv (sdropInput a i) ∧ cellView (sdropInput a i).base i = [] ∧
      ∀ k, k < a.n → k ≠ i → cellView (sdropInput a i).base k = cellView a.base k := by
  have hb := h.2.1
  have hv : cellView (sdropInput a i).base i = [] := by
    rw [cellView_eq]; simp [sdropInput, upd, view]
  have := step_inv (b := sdropInput a i) h hi rfl
    (fun k hk => by simp [sdropInput, upd, hk])
    (fun j hj hj' => by
      simp only [sdropInput]
      by_cases hi0 : (a.cell i).cnt = 0
      · rw [if_neg (by omega)]
      · have := hb i hi (by omega)
        rw [if_neg (by omega)])
    (fun k hk _ hk0 => (hb k hk hk0).2)
    (fun h1 => by simp [sdropInput, upd] at h1)
    (fun _ _ _ _ h1 => by simp [sdropInput, upd] at h1)
    (by rw [hv]; simp [WF])
  exact ⟨this.1, hv, this.2⟩

/-- `SlotArena::clearInput(i)`, unchanged: it erases `[offset, offset + count)` and shifts
the later cells by `count`. The cleared cell's slack is left behind as a hole. -/
def sclearInput (a : SArena) (i : Nat) : SArena :=
  let c := a.cell i
  if c.cnt = 0 then a
  else
    { a with len := a.len - c.cnt
             buf := fun j => if j < c.off then a.buf j else a.buf (j + c.cnt)
             cell := fun k =>
               if k = i then ⟨0, 0, c.cap⟩
               else if 0 < (a.cell k).cnt ∧ c.off < (a.cell k).off then
                 ⟨(a.cell k).off - c.cnt, (a.cell k).cnt, (a.cell k).cap⟩
               else a.cell k }

theorem sclearInput_base (a : SArena) (i : Nat) : (sclearInput a i).base = clearInput a.base i := by
  by_cases h0 : (a.cell i).cnt = 0
  · simp [sclearInput, clearInput, h0]
  · simp only [sclearInput, clearInput, base_cell, h0, if_false, SArena.base]
    congr 1
    funext k
    by_cases e : k = i
    · simp [e]
    · by_cases c : 0 < (a.cell k).cnt ∧ (a.cell i).off < (a.cell k).off
      · simp [e, c]
      · simp [e, c]

theorem sclearInput_spec {a : SArena} (h : SInv a) {i : Nat} (hi : i < a.n) :
    SInv (sclearInput a i) ∧ cellView (sclearInput a i).base i = [] := by
  have hc := clearInput_inv h.base (i := i) (by simpa using hi)
  rw [← sclearInput_base] at hc
  refine ⟨⟨fun k hk => (hc.1.1 k hk).2, ?_⟩, hc.2⟩
  have hb := h.2.1
  have hd := h.2.2
  by_cases h0 : (a.cell i).cnt = 0
  · have e : sclearInput a i = a := by simp [sclearInput, h0]
    rw [e]; exact h.2
  have hbi := hb i hi (by omega)
  have cellE : ∀ k, (sclearInput a i).cell k =
      if k = i then ⟨0, 0, (a.cell i).cap⟩
      else if 0 < (a.cell k).cnt ∧ (a.cell i).off < (a.cell k).off then
        ⟨(a.cell k).off - (a.cell i).cnt, (a.cell k).cnt, (a.cell k).cap⟩ else a.cell k := by
    intro k; simp [sclearInput, h0]
  have lenE : (sclearInput a i).len = a.len - (a.cell i).cnt := by simp [sclearInput, h0]
  have nE : (sclearInput a i).n = a.n := by simp [sclearInput, h0]
  -- a non-empty cell other than i is wholly before i's extent, or wholly after it
  have side : ∀ k, k < a.n → k ≠ i → 0 < (a.cell k).cnt →
      ((a.cell k).off + (a.cell k).cap ≤ (a.cell i).off ∧ ¬ (a.cell i).off < (a.cell k).off) ∨
      ((a.cell i).off < (a.cell k).off ∧ (a.cell i).off + (a.cell i).cap ≤ (a.cell k).off) := by
    intro k hk hki hk0
    have := hb k hk hk0
    rcases hd k i hk hi hki hk0 (by omega) with x | x
    · exact Or.inl ⟨x, by omega⟩
    · exact Or.inr ⟨by omega, x⟩
  refine ⟨fun k hk hk0 => ?_, fun k l hk hl hkl hk0 hl0 => ?_⟩
  · rw [nE] at hk
    rw [cellE] at hk0 ⊢; rw [lenE]
    by_cases e : k = i
    · simp [e] at hk0
    simp only [e, if_false] at hk0 ⊢
    have hk0' : 0 < (a.cell k).cnt := by split at hk0 <;> simp_all
    have := hb k hk hk0'
    rcases side k hk e hk0' with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · rw [if_neg (by omega)]; omega
    · rw [if_pos ⟨hk0', x1⟩]; simp; omega
  · rw [nE] at hk hl
    rw [cellE] at hk0 hl0 ⊢
    rw [cellE]
    by_cases ek : k = i
    · simp [ek] at hk0
    by_cases el : l = i
    · simp [el] at hl0
    simp only [ek, el, if_false] at hk0 hl0 ⊢
    have hk0' : 0 < (a.cell k).cnt := by split at hk0 <;> simp_all
    have hl0' : 0 < (a.cell l).cnt := by split at hl0 <;> simp_all
    have dd := hd k l hk hl hkl hk0' hl0'
    have := hb k hk hk0'; have := hb l hl hl0'
    rcases side k hk ek hk0' with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;>
      rcases side l hl el hl0' with ⟨y1, y2⟩ | ⟨y1, y2⟩
    · rw [if_neg (by omega), if_neg (by omega)]; exact dd
    · rw [if_neg (by omega), if_pos ⟨hl0', y1⟩]; simp; omega
    · rw [if_pos ⟨hk0', x1⟩, if_neg (by omega)]; simp; omega
    · rw [if_pos ⟨hk0', x1⟩, if_pos ⟨hl0', y1⟩]; simp; omega

/-- `SlotArena::clear()`, unchanged: capacities of the (now empty) cells are left. -/
def sclear (a : SArena) : SArena := ⟨a.n, 0, fun _ => .null, fun k => ⟨0, 0, (a.cell k).cap⟩⟩

theorem sclear_inv (a : SArena) : SInv (sclear a) := by
  refine ⟨fun i _ => ?_, fun i _ h => ?_, fun i k _ _ _ h => ?_⟩
  · simp [sclear, cellView, view, WF, SArena.base]
  · simp [sclear] at h
  · simp [sclear] at h

/-- `consumeAllInputsForTimeslice`: the caller gets the arena; the slot keeps a moved-from
arena `resize`d to `n` inputs, i.e. fresh cells. -/
def sconsumeAll (a : SArena) : SArena × SArena := (a, sfresh a.n)

theorem sconsumeAll_inv {a : SArena} (h : SInv a) : SInv (sconsumeAll a).1 ∧ SInv (sconsumeAll a).2 :=
  ⟨h, sfresh_inv a.n⟩

/-! ## Cost -/

/-- `messages.resize(size() + d)` (libc++ `vector::resize` → `__recommend`, i.e.
`max(2·cap, size + d)` when it does not fit): `d` elements created (counted as moves),
plus the relocation of the `len` present ones when it reallocates. -/
def grow (v : Vec) (d : Nat) : Vec × Cost :=
  if v.len + d ≤ v.cap then (⟨v.len + d, v.cap⟩, { moves := d })
  else (⟨v.len + d, max (2 * v.cap) (v.len + d)⟩, { alloc := 1, moves := v.len + d })

theorem grow_len (v : Vec) (d : Nat) : (grow v d).1.len = v.len + d := by
  unfold grow; split <;> rfl

theorem grow_pot (v : Vec) (d : Nat) (h : v.len ≤ v.cap) :
    (grow v d).2.moves + v.len + v.cap ≤ (grow v d).1.len + (grow v d).1.cap := by
  unfold grow; split
  · simp; omega
  · simp only; rcases Nat.le_total (2 * v.cap) (v.len + d) with h' | h' <;>
      simp [Nat.max_def, h'] <;> omega

theorem grow_good (v : Vec) (d : Nat) (h : v.len ≤ v.cap) : (grow v d).1.len ≤ (grow v d).1.cap := by
  unfold grow; split
  · simp; omega
  · simp only; omega

theorem grow_capb (v : Vec) (d c0 M : Nat) (h : v.cap ≤ max c0 (2 * M)) (hM : M ≤ v.len + d) :
    (grow v d).1.cap ≤ max c0 (2 * (grow v d).1.len) := by
  unfold grow; split
  · simp only; rcases Nat.le_total c0 (2 * M) with h' | h' <;>
      rcases Nat.le_total c0 (2 * (v.len + d)) with h'' | h'' <;> simp [Nat.max_def, h', h''] at h ⊢ <;> omega
  · simp only; rcases Nat.le_total c0 (2 * (v.len + d)) with h'' | h'' <;>
      rcases Nat.le_total (2 * v.cap) (v.len + d) with h' | h' <;> simp [Nat.max_def, h', h''] <;> omega

/-- The cost of `appendToInput(i, src)` with the fix, `|src| = s`, on a buffer of
capacity `capv`: into the slack, `s` moves; growing at the tail, `resize(offset + count)`
(drops the slack, no move) then `insert(end, …)` of the `s` messages (libc++: one
reallocation to `__recommend(size + s)` if they do not fit, `__insert_with_size`), so `grow`
by `s`; relocating, `resize` by `2·(count + s)`, `count` moves of the old messages and `s`
of the new. -/
def sappendCost (a : SArena) (capv : Nat) (i s : Nat) : Vec × Cost :=
  let c := start a i
  let v : Vec := ⟨a.len, capv⟩
  if s = 0 then (v, {})
  else if c.cnt + s ≤ c.cap then (v, { moves := s })
  else if c.off + c.cap = a.len then
    ((grow ⟨c.off + c.cnt, capv⟩ s).1, (grow ⟨c.off + c.cnt, capv⟩ s).2 + { moves := 0 })
  else ((grow v (2 * (c.cnt + s))).1, (grow v (2 * (c.cnt + s))).2 + { moves := c.cnt + s })

/-- One relay: `mMutex` once, then `appendToInput`. -/
def sappendC (st : SArena × Nat) (x : Nat × List Msg) : (SArena × Nat) × Cost :=
  ((sappend st.1 x.1 x.2, (sappendCost st.1 st.2 x.1 x.2.length).1.cap),
   (sappendCost st.1 st.2 x.1 x.2.length).2 + { mutex := 1 })

theorem sappendC_result (st : SArena × Nat) (x : Nat × List Msg) :
    (sappendC st x).1.1 = sappend st.1 x.1 x.2 := rfl

def sumK (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => sumK f K + f K

theorem sumK_upd (f g : Nat → Nat) (i : Nat) (hfg : ∀ j, j ≠ i → g j = f j) :
    ∀ K, i < K → sumK g K + f i = sumK f K + g i
  | 0, h => by omega
  | K + 1, h => by
    simp only [sumK]
    by_cases e : i = K
    · subst e
      have : sumK g i = sumK f i := by
        clear h
        have : ∀ m, m ≤ i → sumK g m = sumK f m := by
          intro m hm; induction m with
          | zero => rfl
          | succ m ih => simp only [sumK]; rw [ih (by omega), hfg m (by omega)]
        exact this i (Nat.le_refl _)
      omega
    · have := sumK_upd f g i hfg K (by omega)
      rw [hfg K (fun x => e x.symm)]; omega

theorem sumK_le (f g : Nat → Nat) (h : ∀ j, f j ≤ 2 * g j) : ∀ K, sumK f K ≤ 2 * sumK g K
  | 0 => Nat.le_refl _
  | K + 1 => by simp only [sumK]; have := sumK_le f g h K; have := h K; omega

def cnt (a : SArena) (j : Nat) : Nat := (a.cell j).cnt

/-- Capacity a non-empty cell holds. -/
def ecap (a : SArena) (j : Nat) : Nat := if (a.cell j).cnt = 0 then 0 else (a.cell j).cap

/-- The cost invariant: the vector is not over-full, its capacity is what growth from
`cap0` gives, the buffer is at most twice the capacity held by the cells, and each cell
holds at most twice its count. -/
structure CInv (K cap0 : Nat) (st : SArena × Nat) : Prop where
  vgood : st.1.len ≤ st.2
  vcap : st.2 ≤ max cap0 (2 * st.1.len)
  lenb : st.1.len ≤ 2 * sumK (ecap st.1) K
  ecapb : ∀ j, ecap st.1 j ≤ 2 * cnt st.1 j
  cntb : ∀ j, (st.1.cell j).cnt ≤ (st.1.cell j).cap

theorem grow_zero (v : Vec) (h : v.len ≤ v.cap) : grow v 0 = (v, { moves := 0 }) := by
  simp [grow, h]

/-- The arithmetic of one append, whatever its case: `d` elements added to the buffer,
`x` explicit moves. -/
theorem step_arith (K cap0 : Nat) (a b : SArena) (capv i s L0 g x : Nat) (hi : i < K)
    (h : CInv K cap0 (a, capv))
    (hcell : ∀ k, k ≠ i → b.cell k = a.cell k) (hcnt : (b.cell i).cnt = (a.cell i).cnt + s) (hs : 0 < s)
    (hL0 : L0 ≤ a.len) (hlen : b.len = L0 + g) (hge : a.len ≤ b.len)
    (hcapb : (b.cell i).cap ≤ 2 * (b.cell i).cnt) (hcntb : (b.cell i).cnt ≤ (b.cell i).cap)
    (hgrow : b.len + 2 * ecap a i ≤ a.len + 2 * (b.cell i).cap) (hx : x + 2 * a.len ≤ 2 * L0 + g + s) :
    (grow ⟨L0, capv⟩ g).2.moves + x + 2 * a.len + capv ≤ 2 * b.len + (grow ⟨L0, capv⟩ g).1.cap + s ∧
    sumK (cnt b) K = sumK (cnt a) K + s ∧ CInv K cap0 (b, (grow ⟨L0, capv⟩ g).1.cap) := by
  obtain ⟨hvg, hvc, hlb, heb, hcn⟩ := h
  have hvg' : L0 ≤ capv := Nat.le_trans hL0 hvg
  have gp := grow_pot ⟨L0, capv⟩ g hvg'
  have gg := grow_good ⟨L0, capv⟩ g hvg'
  have gc := grow_capb ⟨L0, capv⟩ g cap0 a.len hvc (by simp only; omega)
  have gl := grow_len ⟨L0, capv⟩ g
  simp only at gp gg gc gl
  rw [gl, ← hlen] at gc gg
  have oc : ∀ k, k ≠ i → cnt b k = cnt a k := fun k hk => by simp [cnt, hcell k hk]
  have oe : ∀ k, k ≠ i → ecap b k = ecap a k := fun k hk => by simp [ecap, hcell k hk]
  have sc := sumK_upd _ _ i oc K hi
  have se := sumK_upd _ _ i oe K hi
  have hbi : ecap b i = (b.cell i).cap := by simp [ecap]; omega
  rw [hbi] at se
  have hci : cnt b i = cnt a i + s := by simp [cnt, hcnt]
  have hlb' : a.len ≤ 2 * sumK (ecap a) K := hlb
  refine ⟨by omega, by omega, ⟨gg, gc, by show b.len ≤ 2 * sumK (ecap b) K; omega, fun j => ?_, fun j => ?_⟩⟩
  · by_cases ej : j = i
    · subst ej; rw [hbi]; simp only [cnt]; exact hcapb
    · rw [oe j ej, oc j ej]; exact heb j
  · by_cases ej : j = i
    · subst ej; exact hcntb
    · rw [hcell j ej]; exact hcn j

theorem sappendC_step (K cap0 : Nat) (st : SArena × Nat) (i : Nat) (ms : List Msg) (hi : i < K)
    (h : CInv K cap0 st) :
    (sappendC st (i, ms)).2.moves + 2 * st.1.len + st.2 ≤
      2 * (sappendC st (i, ms)).1.1.len + (sappendC st (i, ms)).1.2 + ms.length ∧
    sumK (cnt (sappendC st (i, ms)).1.1) K = sumK (cnt st.1) K + ms.length ∧
    CInv K cap0 (sappendC st (i, ms)).1 := by
  obtain ⟨a, capv⟩ := st
  have hvg : a.len ≤ capv := h.vgood
  simp only [sappendC, Cost.add_moves]
  by_cases hs0 : ms.length = 0
  · have : ms = [] := List.eq_nil_of_length_eq_zero hs0
    subst this
    have e1 : sappend a i [] = a := by simp [sappend]
    simp [sappendCost, e1]
    exact h
  -- every case is `grow d` plus `x` explicit moves
  suffices H : ∃ L0 g x, sappendCost a capv i ms.length =
      ((grow ⟨L0, capv⟩ g).1, (grow ⟨L0, capv⟩ g).2 + { moves := x }) ∧
      (∀ k, k ≠ i → (sappend a i ms).cell k = a.cell k) ∧
      ((sappend a i ms).cell i).cnt = (a.cell i).cnt + ms.length ∧
      L0 ≤ a.len ∧ (sappend a i ms).len = L0 + g ∧ a.len ≤ (sappend a i ms).len ∧
      ((sappend a i ms).cell i).cap ≤ 2 * ((sappend a i ms).cell i).cnt ∧
      ((sappend a i ms).cell i).cnt ≤ ((sappend a i ms).cell i).cap ∧
      (sappend a i ms).len + 2 * ecap a i ≤ a.len + 2 * ((sappend a i ms).cell i).cap ∧
      x + 2 * a.len ≤ 2 * L0 + g + ms.length by
    obtain ⟨L0, g, x, ec, hc, hn, hL0, hl, hge, hcb, hcb2, hg, hx⟩ := H
    rw [ec]
    have := step_arith K cap0 a (sappend a i ms) capv i ms.length L0 g x hi h hc hn (by omega) hL0 hl hge hcb hcb2 hg hx
    simp only [Cost.add_moves]
    exact ⟨by omega, this.2.1, this.2.2⟩
  by_cases h0 : (a.cell i).cnt = 0
  · have hst : start a i = ⟨a.len, 0, 0⟩ := by simp [start, h0]
    have e : sappend a i ms =
        { a with
          len := a.len + 0 + ms.length
          buf := fun j => if a.len + 0 ≤ j then ms.getD (j - (a.len + 0)) .null else a.buf j
          cell := upd a i ⟨a.len, 0 + ms.length, 0 + ms.length⟩ } := by
      simp only [sappend, hst, if_neg hs0]
      rw [if_neg (by omega), if_pos (by omega)]
    refine ⟨a.len, ms.length, 0, ?_, ?_⟩
    · simp only [sappendCost, hst, if_neg hs0]; rw [if_neg (by omega), if_pos (by omega)]; simp
    · have hec : ecap a i = 0 := by simp [ecap, h0]
      rw [hec]
      refine ⟨fun k hk => by rw [e]; simp [upd, hk], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [e]) <;> (try simp [upd]) <;> omega
  have hst : start a i = a.cell i := by simp [start, h0]
  have hec : ecap a i = (a.cell i).cap := by simp [ecap, h0]
  by_cases hfit : (a.cell i).cnt + ms.length ≤ (a.cell i).cap
  · have e : sappend a i ms =
        { a with
          buf := fun j => if (a.cell i).off + (a.cell i).cnt ≤ j ∧ j < (a.cell i).off + (a.cell i).cnt + ms.length
            then ms.getD (j - ((a.cell i).off + (a.cell i).cnt)) .null else a.buf j
          cell := upd a i ⟨(a.cell i).off, (a.cell i).cnt + ms.length, (a.cell i).cap⟩ } := by
      simp only [sappend, hst, if_neg hs0, if_pos hfit]
    have hcb : (a.cell i).cap ≤ 2 * (a.cell i).cnt := by have := h.ecapb i; simp [ecap, cnt, h0] at this; exact this
    refine ⟨a.len, 0, ms.length, ?_, ?_⟩
    · simp only [sappendCost, hst, if_neg hs0, if_pos hfit, grow_zero ⟨a.len, capv⟩ hvg]
      simp
    · rw [hec]
      refine ⟨fun k hk => by rw [e]; simp [upd, hk], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [e]) <;> (try simp [upd]) <;> omega
  by_cases ht : (a.cell i).off + (a.cell i).cap = a.len
  · have e : sappend a i ms =
        { a with
          len := (a.cell i).off + (a.cell i).cnt + ms.length
          buf := fun j => if (a.cell i).off + (a.cell i).cnt ≤ j then ms.getD (j - ((a.cell i).off + (a.cell i).cnt)) .null else a.buf j
          cell := upd a i ⟨(a.cell i).off, (a.cell i).cnt + ms.length, (a.cell i).cnt + ms.length⟩ } := by
      simp only [sappend, hst, if_neg hs0, if_neg hfit, if_pos ht]
    refine ⟨(a.cell i).off + (a.cell i).cnt, ms.length, 0, ?_, ?_⟩
    · simp only [sappendCost, hst, if_neg hs0, if_neg hfit, if_pos ht]
    · rw [hec]
      have : (a.cell i).cnt ≤ (a.cell i).cap := h.cntb i
      refine ⟨fun k hk => by rw [e]; simp [upd, hk], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [e]) <;> (try simp [upd]) <;> omega
  · have e : sappend a i ms = reloc a i ms (2 * ((a.cell i).cnt + ms.length)) := by
      simp only [sappend, hst, if_neg hs0, if_neg hfit, if_neg ht]
    refine ⟨a.len, 2 * ((a.cell i).cnt + ms.length), (a.cell i).cnt + ms.length, ?_, ?_⟩
    · simp only [sappendCost, hst, if_neg hs0, if_neg hfit, if_neg ht]
    · rw [hec]
      have := h.ecapb i
      refine ⟨fun k hk => by rw [e]; simp [reloc, upd, hk], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [e]) <;> (try simp [reloc, upd]) <;> omega

/-! ### Any arrival order -/

theorem fix2_pot (K cap0 : Nat) : ∀ (t : List (Nat × List Msg)) (st : SArena × Nat), (∀ x ∈ t, x.1 < K) →
    CInv K cap0 st →
    (runW sappendC st t).2.moves + 2 * st.1.len + st.2 ≤
      2 * (runW sappendC st t).1.1.len + (runW sappendC st t).1.2 + msgs t ∧
    sumK (cnt (runW sappendC st t).1.1) K = sumK (cnt st.1) K + msgs t ∧
    CInv K cap0 (runW sappendC st t).1
  | [], st, _, h => by simp [runW, msgs]; exact h
  | (i, ms) :: t, st, hk, h => by
    have hi : i < K := hk (i, ms) (by simp)
    obtain ⟨a1, a2, a3⟩ := sappendC_step K cap0 st i ms hi h
    obtain ⟨b1, b2, b3⟩ := fix2_pot K cap0 t (sappendC st (i, ms)).1 (fun x hx => hk x (by simp [hx])) a3
    simp only [runW, Cost.add_moves, msgs]
    exact ⟨by omega, by omega, b3⟩

/-- One timeslice with the fix, from the arena `consumeAll` leaves (`sfresh n`) with a
buffer of any capacity `cap0` (0 after a consume today; a capacity hint, as in the
regression-1 fix, gives more). -/
def runFix2 (n cap0 : Nat) (t : List (Nat × List Msg)) : (SArena × Nat) × Cost :=
  runW sappendC (sfresh n, cap0) t

/-- **The fix is amortised O(1) per message in every arrival order**: at most `17·N`
moves for a timeslice of `N` messages to inputs `< K`, whatever the order and the initial
capacity; the buffer (holes and slack included) is at most `4·N` long, its capacity at
most `max(cap0, 8·N)`. -/
theorem fix2_moves_le (n K cap0 : Nat) (t : List (Nat × List Msg)) (hk : ∀ x ∈ t, x.1 < K) :
    (runFix2 n cap0 t).2.moves ≤ 17 * msgs t ∧ (runFix2 n cap0 t).1.1.len ≤ 4 * msgs t ∧
    (runFix2 n cap0 t).1.2 ≤ max cap0 (8 * msgs t) := by
  have hz : ∀ K, sumK (cnt (sfresh n)) K = 0 := by
    intro K; induction K with
    | zero => rfl
    | succ K ih => simp only [sumK]; rw [ih]; rfl
  have hze : ∀ K, sumK (ecap (sfresh n)) K = 0 := by
    intro K; induction K with
    | zero => rfl
    | succ K ih => simp only [sumK]; rw [ih]; rfl
  have h0 : CInv K cap0 (sfresh n, cap0) :=
    ⟨Nat.zero_le _, by simp [sfresh], by simp only [hze]; simp [sfresh], fun j => by simp [ecap, sfresh],
      fun j => by simp [sfresh]⟩
  obtain ⟨h1, h2, h3⟩ := fix2_pot K cap0 t _ hk h0
  rw [hz] at h2
  unfold runFix2
  generalize runW sappendC (sfresh n, cap0) t = R at *
  have hs := sumK_le (ecap R.1.1) (cnt R.1.1) h3.ecapb K
  have hl := h3.lenb
  have hc := h3.vcap
  simp only [sfresh] at h1 hl hc
  have hL : R.1.1.len ≤ 4 * msgs t := by omega
  refine ⟨?_, hL, ?_⟩ <;>
    rcases Nat.le_total cap0 (2 * R.1.1.len) with h' | h' <;>
    rcases Nat.le_total cap0 (8 * msgs t) with h'' | h'' <;>
    simp [Nat.max_def, h', h''] at hc ⊢ <;> omega

/-- K × P interleaved (the regression-2 trace): at most `34·K·P` moves with the fix, where
d02b8fc3be05 makes at least `K·P(P−1)` (`Cost.interleaved_new_old`). -/
theorem fix2_interleaved (n K P cap0 : Nat) :
    (runFix2 n cap0 (interleaved K P)).2.moves ≤ 34 * K * P := by
  have := (fix2_moves_le n K cap0 (interleaved K P) (interleaved_lt K P)).1
  rw [msgs_interleaved] at this
  have e : 17 * (2 * K * P) = 34 * K * P := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

/-- And the invariant holds along any timeslice of whole-group appends to existing inputs. -/
theorem fix2_run_inv (n : Nat) : ∀ (t : List (Nat × List Msg)) (a : SArena), SInv a → a.n = n →
    (∀ x ∈ t, x.1 < n ∧ WF x.2 = true) → SInv (runW (fun a x => (sappend a x.1 x.2, ({} : Cost))) a t).1
  | [], a, h, _, _ => by simpa [runW] using h
  | (i, ms) :: t, a, h, hn, hx => by
    have hi := hx (i, ms) (by simp)
    have := (sappend_spec h (by rw [hn]; exact hi.1) hi.2).1
    simp only [runW]
    exact fix2_run_inv n t _ this (by simp [sappend]; split <;> (try split) <;> (try split) <;> simp [reloc, hn])
      (fun x hx' => hx x (by simp [hx']))

end DPL.CostFix2
