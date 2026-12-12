/-!
# SlotArena at message level (AliceO2Group/AliceO2#16330, f03b07081aa9)

Source: O2 f03b07081aa9 "DPL: store relayed messages in a SlotArena" (parent
23012edecbb4). C++ copies: ~/src/data/pr16330-20261211/src/.

**Historical layout.** This file models the SlotArena of d02b8fc3be05 / f03b07081aa9
(= #16328, merged as c9b1f7c42db4 and on remote/dev up to 6d11296827de): one `Cell`
(offset, count) per input, a cell that is not at the tail relocated exactly. #16330 is
merged as 0d267ec5d787 (2026-12-12) with both performance fixes folded in, and its
`appendToInput` (SlotArena.cxx:45-76) gives each cell a capacity and slack: that is
`CostFix2.SArena`/`sappend`, and `ArenaCurrent` proves this file's guarantees for it
(`ArenaCurrent.runC_inv`, `Current.current_arena_inv`). What carries over unchanged: the
message level (`Msg`, `dr`, `WF`, `nparts`, `lookup_total`, which `CostFix2` reuses through
`SArena.base`), and `clearInput`, `dropInput`, `clear`, `consumeAll`, which read only
offset and count (at 0d267ec5d787: SlotArena.cxx:104-131, :158-165; and 0d267ec5d787's
DataRelayer.cxx:884-900 adds the capacity hint of `ArenaCurrent.sconsumeAllHintC`, which
does not change the arena's contents). `prepareAppend`/`append` below are the d02b8fc3be05 versions.

* `Msg` is one `fair::mq::MessagePtr`: a DataHeader carrying `splitPayloadParts`
  and `splitPayloadIndex`, a payload, or a moved-from (null) pointer.
* `dr` is `get_dataref_indices` (include/Framework/DataModelViews.h), the walk behind
  `get_header` / `get_payload`. It ends in `Err.payloadNotFound` when the part index is
  past what the span holds, and in `Err.notHeader` when a header position holds
  something else.
* `Arena` is `SlotArena` (src/SlotArena.cxx): the buffer `messages` as a function
  `buf` with a length `len`, and one `Cell` (offset, count) per input.
  `view a c` is `std::span{messages.data() + c.offset, c.count}`.
* The operations are `prepareAppend`/`appendToInput`, `clearInput`, `dropInput`,
  `clear`, and the relayer's `consumeAllInputsForTimeslice`.

The buffer is a function, as in `Basic.lean`, so that the proofs are pointwise.
-/

namespace DPL.Arena

/-- One message pointer. `hdr sp si` is a DataHeader with `splitPayloadParts = sp`
and `splitPayloadIndex = si`. -/
inductive Msg where
  | hdr (sp si : Nat)
  | pay (tag : Nat)
  | null
  deriving DecidableEq, Repr

/-- How many messages follow a header in its group, as `get_dataref_indices` walks
them: the new-style multi-payload block (`splitPayloadParts > 1 &&
splitPayloadIndex == splitPayloadParts`) is one header followed by `sp` payloads;
anything else is a `[header, payload]` pair. -/
def width (sp si : Nat) : Nat := if 1 < sp ∧ si = sp then sp else 1

theorem width_pos (sp si : Nat) : 0 < width sp si := by
  unfold width; split <;> omega

inductive Err where
  | payloadNotFound
  | notHeader
  deriving DecidableEq, Repr

/-- `get_dataref_indices{part, sub}` started at message index `base`; returns
`(headerIdx, payloadIdx)`. -/
def dr : List Msg → Nat → Nat → Nat → Except Err (Nat × Nat)
  | [], _, _, _ => .error .payloadNotFound
  | .hdr sp si :: rest, p, s, base =>
    match p with
    | 0 => .ok (base, base + 1 + s)
    | p + 1 => dr (rest.drop (width sp si)) p s (base + 1 + width sp si)
  | _ :: _, _, _, _ => .error .notHeader
termination_by l => l.length
decreasing_by simp_wf; omega

/-- `span | get_header{p}`: the header message, or the exception. -/
def getHeader (r : List Msg) (p : Nat) : Except Err Msg :=
  match dr r p 0 0 with
  | .ok (h, _) => .ok (r.getD h .null)
  | .error e => .error e

/-- `span | get_payload{p, 0}`. -/
def getPayload (r : List Msg) (p : Nat) : Except Err Msg :=
  match dr r p 0 0 with
  | .ok (_, q) => .ok (r.getD q .null)
  | .error e => .error e

/-- The span is a sequence of whole header/payload groups. Payload positions may hold
anything (a moved-from payload is null, which the walk never inspects). -/
def WF : List Msg → Bool
  | [] => true
  | .hdr sp si :: rest => decide (width sp si ≤ rest.length) && WF (rest.drop (width sp si))
  | _ :: _ => false
termination_by l => l.length
decreasing_by simp_wf; omega

/-- Number of parts the walk can reach (equals `count_parts` on DataHeader-only
spans). -/
def nparts : List Msg → Nat
  | [] => 0
  | .hdr sp si :: rest => nparts (rest.drop (width sp si)) + 1
  | _ :: _ => 0
termination_by l => l.length
decreasing_by simp_wf; omega

/-- On a well-formed span, every part below `nparts` has a header and a payload slot
inside the span: the lookup cannot throw. -/
theorem dr_ok : ∀ (r : List Msg) (p base : Nat), WF r = true → p < nparts r →
    ∃ h, dr r p 0 base = .ok (base + h, base + h + 1) ∧ h + 1 < r.length ∧
      ∃ sp si, r[h]? = some (.hdr sp si)
  | [], p, base, _, hp => by simp [nparts] at hp
  | .hdr sp si :: rest, p, base, hw, hp => by
    simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hwp := width_pos sp si
    match p with
    | 0 =>
      refine ⟨0, by simp [dr], ?_, sp, si, by simp⟩
      simp; omega
    | p + 1 =>
      rw [nparts] at hp
      obtain ⟨h, hd, hl, sp', si', hh⟩ := dr_ok (rest.drop (width sp si)) p (base + 1 + width sp si) hw.2 (by omega)
      refine ⟨h + 1 + width sp si, ?_, ?_, sp', si', ?_⟩
      · rw [dr, hd]; congr 2 <;> omega
      · simp at hl ⊢; omega
      · rw [List.getElem?_drop] at hh
        have e : h + 1 + width sp si = (width sp si + h) + 1 := by omega
        rw [e, List.getElem?_cons_succ]; exact hh
  | .pay _ :: _, p, base, hw, _ => by simp [WF] at hw
  | .null :: _, p, base, hw, _ => by simp [WF] at hw
termination_by r => r.length
decreasing_by simp_wf; omega

theorem getHeader_ok {r : List Msg} {p : Nat} (hw : WF r = true) (hp : p < nparts r) :
    ∃ sp si, getHeader r p = .ok (.hdr sp si) := by
  obtain ⟨h, hd, hl, sp, si, hh⟩ := dr_ok r p 0 hw hp
  refine ⟨sp, si, ?_⟩
  simp only [getHeader, hd, Nat.zero_add]
  rw [List.getD_eq_getElem?_getD, hh]; rfl

theorem getPayload_ok {r : List Msg} {p : Nat} (hw : WF r = true) (hp : p < nparts r) :
    ∃ m, getPayload r p = .ok m := by
  obtain ⟨h, hd, -⟩ := dr_ok r p 0 hw hp
  exact ⟨r.getD (0 + h + 1) .null, by simp only [getPayload, hd]⟩

/-- An empty span has no part 0: `get_header{0}` throws "Payload not found". -/
theorem getHeader_nil (p : Nat) : getHeader [] p = .error .payloadNotFound := by
  simp [getHeader, dr]

theorem WF_append : ∀ (r s : List Msg), WF r = true → WF s = true → WF (r ++ s) = true
  | [], s, _, hs => by simpa using hs
  | .hdr sp si :: rest, s, hr, hs => by
    simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [List.cons_append, WF, Bool.and_eq_true, decide_eq_true_eq, List.length_append]
    refine ⟨by omega, ?_⟩
    rw [List.drop_append_of_le_length hr.1]
    exact WF_append _ s hr.2 hs
  | .pay _ :: _, _, hr, _ => by simp [WF] at hr
  | .null :: _, _, hr, _ => by simp [WF] at hr
termination_by r => r.length
decreasing_by simp_wf; omega

theorem nparts_append : ∀ (r s : List Msg), WF r = true → nparts (r ++ s) = nparts r + nparts s
  | [], s, _ => by simp [nparts]
  | .hdr sp si :: rest, s, hr => by
    simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [List.cons_append, nparts]
    rw [List.drop_append_of_le_length hr.1, nparts_append _ s hr.2]; omega
  | .pay _ :: _, _, hr => by simp [WF] at hr
  | .null :: _, _, hr => by simp [WF] at hr
termination_by r => r.length
decreasing_by simp_wf; omega

/-! ## The arena -/

structure Cell where
  off : Nat
  cnt : Nat
  deriving DecidableEq, Repr

structure Arena where
  /-- number of inputs (`inputs.size()`) -/
  n : Nat
  /-- `messages.size()` -/
  len : Nat
  /-- `messages[j]` -/
  buf : Nat → Msg
  /-- `inputs[i]` -/
  cell : Nat → Cell

/-- A `std::span` over the buffer: `{messages.data() + c.offset, c.count}`. A span
taken by value keeps the `Cell` it was taken with. -/
def view (a : Arena) (c : Cell) : List Msg := (List.range c.cnt).map fun j => a.buf (c.off + j)

/-- `SlotArena::cell(i)`, computed from the current offsets. -/
def cellView (a : Arena) (i : Nat) : List Msg := view a (a.cell i)

@[simp] theorem length_view (a : Arena) (c : Cell) : (view a c).length = c.cnt := by simp [view]

theorem view_zero (a : Arena) (o : Nat) : view a ⟨o, 0⟩ = [] := by simp [view]

theorem view_congr {a b : Arena} {c d : Cell} (hc : c.cnt = d.cnt)
    (h : ∀ j, j < c.cnt → a.buf (c.off + j) = b.buf (d.off + j)) : view a c = view b d := by
  unfold view; rw [← hc]
  apply List.map_congr_left
  intro j hj; simp at hj; exact h j hj

/-- `SlotArena(n)` / the moved-from arena after `resize(n)`. -/
def fresh (n : Nat) : Arena := ⟨n, 0, fun _ => .null, fun _ => ⟨0, 0⟩⟩

/-- Push messages at the tail (`messages.push_back`). -/
def pushAll (a : Arena) (ms : List Msg) : Arena :=
  { a with len := a.len + ms.length
           buf := fun j => if j < a.len then a.buf j else ms.getD (j - a.len) .null }

def setCell (a : Arena) (i : Nat) (c : Cell) : Arena :=
  { a with cell := fun k => if k = i then c else a.cell k }

/-- `SlotArena::prepareAppend(i)` at d02b8fc3be05 (historical; on `dev` it is
`CostFix2.sprepare`): an empty cell starts at the tail; a cell which is not at the tail is
moved there (its old range keeps moved-from nulls). -/
def relocate (a : Arena) (c : Cell) : Arena :=
  { pushAll a (view a c) with
    buf := fun j => if c.off ≤ j ∧ j < c.off + c.cnt then .null else (pushAll a (view a c)).buf j }

def prepareAppend (a : Arena) (i : Nat) : Arena :=
  if (a.cell i).cnt = 0 then setCell a i ⟨a.len, 0⟩
  else if (a.cell i).off + (a.cell i).cnt = a.len then a
  else setCell (relocate a (a.cell i)) i ⟨a.len, (a.cell i).cnt⟩

/-- `SlotArena::appendToInput(i, src)` (and `prepareAppend` + `push_back`s + `finish`) at
d02b8fc3be05 (historical; on `dev` it is `CostFix2.sappend`, resp. `CostFix2.scold`). -/
def append (a : Arena) (i : Nat) (ms : List Msg) : Arena :=
  let a1 := prepareAppend a i
  let c := a1.cell i
  setCell (pushAll a1 ms) i ⟨c.off, c.cnt + ms.length⟩

/-- `SlotArena::clearInput(i)`: erase the cell's range and shift every later cell. -/
def clearInput (a : Arena) (i : Nat) : Arena :=
  let c := a.cell i
  if c.cnt = 0 then a
  else
    { a with len := a.len - c.cnt
             buf := fun j => if j < c.off then a.buf j else a.buf (j + c.cnt)
             cell := fun k =>
               if k = i then ⟨0, 0⟩
               else if 0 < (a.cell k).cnt ∧ c.off < (a.cell k).off then ⟨(a.cell k).off - c.cnt, (a.cell k).cnt⟩
               else a.cell k }

/-- `SlotArena::dropInput(i)`: reset the cell's messages, count 0, buffer untouched. -/
def dropInput (a : Arena) (i : Nat) : Arena :=
  let c := a.cell i
  { a with buf := fun j => if c.off ≤ j ∧ j < c.off + c.cnt then .null else a.buf j
           cell := fun k => if k = i then ⟨c.off, 0⟩ else a.cell k }

/-- `SlotArena::clear()`. -/
def clear (a : Arena) : Arena := { fresh a.n with }

/-- `DataRelayer::consumeAllInputsForTimeslice`: the caller gets the arena by value and
the slot keeps `SlotArena` moved-from + `resize(n)`. Returns (caller's, slot's). -/
def consumeAll (a : Arena) : Arena × Arena := (a, fresh a.n)

/-! ## The invariant -/

/-- Every non-empty cell's span lies inside the buffer, and every cell is a sequence of
whole groups. (An empty cell may keep a stale offset: `clearInput` only shifts cells
with `count > 0`, and `prepareAppend` resets the offset of an empty cell.) -/
def CellsOk (a : Arena) : Prop :=
  ∀ i, i < a.n → (0 < (a.cell i).cnt → (a.cell i).off + (a.cell i).cnt ≤ a.len) ∧
    WF (cellView a i) = true

/-- Non-empty cells do not overlap. -/
def Disj (a : Arena) : Prop :=
  ∀ i k, i < a.n → k < a.n → i ≠ k → 0 < (a.cell i).cnt → 0 < (a.cell k).cnt →
    (a.cell i).off + (a.cell i).cnt ≤ (a.cell k).off ∨ (a.cell k).off + (a.cell k).cnt ≤ (a.cell i).off

def Inv (a : Arena) : Prop := CellsOk a ∧ Disj a

/-- What the design needs: under `Inv`, any lookup of a part the cell holds succeeds. -/
theorem lookup_total {a : Arena} (h : Inv a) {i p : Nat} (hi : i < a.n)
    (hp : p < nparts (cellView a i)) :
    (∃ sp si, getHeader (cellView a i) p = .ok (.hdr sp si)) ∧
    ∃ m, getPayload (cellView a i) p = .ok m :=
  ⟨getHeader_ok (h.1 i hi).2 hp, getPayload_ok (h.1 i hi).2 hp⟩

theorem fresh_inv (n : Nat) : Inv (fresh n) := by
  refine ⟨fun i _ => ?_, fun i k _ _ _ h1 _ => ?_⟩
  · simp [fresh, cellView, view, WF]
  · simp [fresh] at h1

theorem clear_inv (a : Arena) : Inv (clear a) := fresh_inv a.n

theorem consumeAll_inv {a : Arena} (h : Inv a) : Inv (consumeAll a).1 ∧ Inv (consumeAll a).2 :=
  ⟨h, fresh_inv a.n⟩

theorem dropInput_inv {a : Arena} (h : Inv a) {i : Nat} (hi : i < a.n) : Inv (dropInput a i) := by
  obtain ⟨hc, hd⟩ := h
  refine ⟨fun k hk => ?_, fun k l hk hl hkl h1 h2 => ?_⟩
  · by_cases e : k = i
    · subst e; simp [dropInput, cellView, view, WF]
    · have := hc k hk
      refine ⟨by simpa [dropInput, e] using this.1, ?_⟩
      by_cases hz : (a.cell k).cnt = 0
      · simp [dropInput, e, cellView, view, hz, WF]
      have hdk := hd k i hk
      have : cellView (dropInput a i) k = cellView a k := by
        unfold cellView
        simp only [dropInput, e, ite_false]
        apply view_congr (by rfl)
        intro j hj
        simp only
        split
        · rename_i hin
          have := hd k i hk hi e (by omega) (by omega); omega
        · rfl
      rw [this]; exact (hc k hk).2
  · simp only [dropInput] at h1 h2 ⊢
    by_cases ek : k = i
    · subst ek; simp at h1
    by_cases el : l = i
    · subst el; simp at h2
    simp [ek, el] at h1 h2 ⊢
    exact hd k l hk hl hkl h1 h2


/-! ## Append and clearInput preserve the invariant -/

/-- Frame: a cell other than `i` reads the same span when its `Cell` is unchanged and
the buffer only changed inside `i`'s range or past the old end. -/
theorem frame {a b : Arena} (h : Inv a) {i k : Nat} (hi : i < a.n) (hk : k < a.n) (hki : k ≠ i)
    (hcell : b.cell k = a.cell k)
    (hbuf : ∀ j, j < a.len → ¬ ((a.cell i).off ≤ j ∧ j < (a.cell i).off + (a.cell i).cnt) →
      b.buf j = a.buf j) :
    cellView b k = cellView a k := by
  unfold cellView; rw [hcell]
  apply view_congr (by rfl)
  intro j hj
  have hb := (h.1 k hk).1
  apply hbuf _ (by omega)
  intro ⟨h1, h2⟩
  have := h.2 k i hk hi hki (by omega) (by omega)
  omega

@[simp] theorem setCell_n (a : Arena) (i : Nat) (c : Cell) : (setCell a i c).n = a.n := rfl
@[simp] theorem setCell_len (a : Arena) (i : Nat) (c : Cell) : (setCell a i c).len = a.len := rfl
@[simp] theorem setCell_buf (a : Arena) (i : Nat) (c : Cell) : (setCell a i c).buf = a.buf := rfl
@[simp] theorem setCell_cell (a : Arena) (i k : Nat) (c : Cell) :
    (setCell a i c).cell k = if k = i then c else a.cell k := rfl
@[simp] theorem pushAll_n (a : Arena) (ms : List Msg) : (pushAll a ms).n = a.n := rfl
@[simp] theorem pushAll_len (a : Arena) (ms : List Msg) : (pushAll a ms).len = a.len + ms.length := rfl
@[simp] theorem pushAll_cell (a : Arena) (ms : List Msg) : (pushAll a ms).cell = a.cell := rfl
theorem pushAll_buf_lt (a : Arena) (ms : List Msg) {j : Nat} (hj : j < a.len) :
    (pushAll a ms).buf j = a.buf j := by simp [pushAll, hj]
theorem pushAll_buf_ge (a : Arena) (ms : List Msg) (j : Nat) :
    (pushAll a ms).buf (a.len + j) = ms.getD j .null := by
  show (if a.len + j < a.len then a.buf (a.len + j) else ms.getD (a.len + j - a.len) .null) = _
  rw [if_neg (by omega)]; congr 1; omega
@[simp] theorem view_setCell (a : Arena) (i : Nat) (c d : Cell) : view (setCell a i c) d = view a d := rfl

/-- What `prepareAppend` guarantees: same inputs, invariant kept, cell `i` now ends at the
tail, and it still reads the same messages. -/
theorem prepare_spec {a : Arena} (h : Inv a) {i : Nat} (hi : i < a.n) :
    (prepareAppend a i).n = a.n ∧ Inv (prepareAppend a i) ∧
    ((prepareAppend a i).cell i).off + ((prepareAppend a i).cell i).cnt = (prepareAppend a i).len ∧
    cellView (prepareAppend a i) i = cellView a i := by
  have hci := h.1 i hi
  by_cases h0 : (a.cell i).cnt = 0
  · -- empty cell: restart it at the tail
    have e : prepareAppend a i = setCell a i ⟨a.len, 0⟩ := by simp [prepareAppend, h0]
    rw [e]
    refine ⟨rfl, ⟨fun k hk => ?_, fun k l hk hl hkl h1 h2 => ?_⟩, by simp, ?_⟩
    · by_cases ek : k = i
      · subst ek; simp [cellView, view, WF]
      · have := h.1 k hk; simpa [cellView, ek] using this
    · simp only [setCell_n] at hk hl
      by_cases ek : k = i
      · subst ek; simp at h1
      by_cases el : l = i
      · subst el; simp at h2
      simp [ek, el] at h1 h2 ⊢; exact h.2 k l hk hl hkl h1 h2
    · simp [cellView, view, h0]
  by_cases ht : (a.cell i).off + (a.cell i).cnt = a.len
  · have e : prepareAppend a i = a := by simp [prepareAppend, h0, ht]
    rw [e]; exact ⟨rfl, h, ht, rfl⟩
  · -- relocate to the tail, leaving nulls behind
    have hlt : (a.cell i).off + (a.cell i).cnt < a.len := by omega
    have e : prepareAppend a i = setCell (relocate a (a.cell i)) i ⟨a.len, (a.cell i).cnt⟩ := by
      simp only [prepareAppend, h0, ht, ite_false]
    have rlen : (relocate a (a.cell i)).len = a.len + (a.cell i).cnt := by simp [relocate]
    have rcell : (relocate a (a.cell i)).cell = a.cell := rfl
    have rout : ∀ j, j < a.len → ¬ ((a.cell i).off ≤ j ∧ j < (a.cell i).off + (a.cell i).cnt) →
        (relocate a (a.cell i)).buf j = a.buf j := by
      intro j hj hn
      show (if _ then _ else _) = _
      rw [if_neg hn]; exact pushAll_buf_lt a _ hj
    have rtail : ∀ j, j < (a.cell i).cnt → (relocate a (a.cell i)).buf (a.len + j) = a.buf ((a.cell i).off + j) := by
      intro j hj
      show (if _ then _ else _) = _
      rw [if_neg (by omega), pushAll_buf_ge]
      simp [view, List.getD_eq_getElem?_getD, hj]
    have hview : cellView (setCell (relocate a (a.cell i)) i ⟨a.len, (a.cell i).cnt⟩) i = cellView a i := by
      unfold cellView; simp only [setCell_cell, ite_true]
      apply view_congr (by rfl)
      intro j hj
      exact rtail j hj
    rw [e]
    have hother : ∀ k, k < a.n → k ≠ i →
        cellView (setCell (relocate a (a.cell i)) i ⟨a.len, (a.cell i).cnt⟩) k = cellView a k := by
      intro k hk hki
      apply frame h hi hk hki (by simp [hki, rcell])
      intro j hj hn
      exact rout j hj hn
    refine ⟨rfl, ⟨fun k hk => ?_, fun k l hk hl hkl h1 h2 => ?_⟩, ?_, hview⟩
    · by_cases ek : k = i
      · subst ek
        refine ⟨?_, by rw [hview]; exact hci.2⟩
        simp only [setCell_cell, ite_true, setCell_len, rlen]; omega
      · have := h.1 k hk
        refine ⟨?_, by rw [hother k hk ek]; exact this.2⟩
        simp only [setCell_cell, ek, ite_false, setCell_len, rlen, rcell]
        omega
    · simp only [setCell_n] at hk hl
      have hb : ∀ m, m < a.n → 0 < (a.cell m).cnt → (a.cell m).off + (a.cell m).cnt ≤ a.len := fun m hm => (h.1 m hm).1
      by_cases ek : k = i
      · subst ek
        have el : l ≠ k := fun x => hkl x.symm
        simp [el, rcell] at h2 ⊢; have := hb l hl (by omega); omega
      by_cases el : l = i
      · subst el; simp [ek, rcell] at h1 ⊢; have := hb k hk (by omega); omega
      simp [ek, el, rcell] at h1 h2 ⊢; exact h.2 k l hk hl hkl h1 h2
    · simp only [setCell_cell, ite_true, setCell_len, rlen]

/-- `appendToInput` keeps the invariant when what it appends is whole groups (which is
what `DataRelayer::relay` and the expiration handlers append), and the cell then reads
its old messages followed by the new ones. -/
theorem append_spec {a : Arena} (h : Inv a) {i : Nat} (hi : i < a.n) {ms : List Msg}
    (hms : WF ms = true) :
    Inv (append a i ms) ∧ cellView (append a i ms) i = cellView a i ++ ms := by
  obtain ⟨hn, h1, htail, hv⟩ := prepare_spec h hi
  have e : append a i ms = setCell (pushAll (prepareAppend a i) ms) i
      ⟨((prepareAppend a i).cell i).off, ((prepareAppend a i).cell i).cnt + ms.length⟩ := rfl
  generalize prepareAppend a i = a1 at hn h1 htail hv e
  have hi1 : i < a1.n := by rw [hn]; exact hi
  have hview : cellView (append a i ms) i = cellView a i ++ ms := by
    rw [e, ← hv]
    unfold cellView view
    simp only [setCell_cell, ite_true, setCell_buf, pushAll_cell]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range, List.getElem_append]
      split
      · rename_i hj
        simp only [List.length_map, List.length_range] at hj
        exact pushAll_buf_lt a1 ms (by omega)
      · rename_i hj
        simp only [List.length_map, List.length_range] at hj
        have : (a1.cell i).off + j = a1.len + (j - (a1.cell i).cnt) := by omega
        rw [this, pushAll_buf_ge]
        simp only [List.length_map, List.length_range]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hj2; omega)]; rfl
  refine ⟨⟨fun k hk => ?_, fun k l hk hl hkl hk0 hl0 => ?_⟩, hview⟩
  · have hk1 : k < a1.n := by rw [e] at hk; simpa using hk
    by_cases ek : k = i
    · subst ek
      refine ⟨?_, by rw [hview, ← hv]; exact WF_append _ _ (h1.1 k hi1).2 hms⟩
      rw [e]; simp; omega
    · have hb := h1.1 k hk1
      have hsame : cellView (append a i ms) k = cellView a1 k := by
        rw [e]; unfold cellView; simp only [setCell_cell, ek, ite_false, setCell_buf, pushAll_cell]
        apply view_congr (by rfl); intro j hj; exact pushAll_buf_lt a1 ms (by omega)
      refine ⟨?_, by rw [hsame]; exact hb.2⟩
      rw [e]; simp [ek]; omega
  · have hk1 : k < a1.n := by rw [e] at hk; simpa using hk
    have hl1 : l < a1.n := by rw [e] at hl; simpa using hl
    have hb : ∀ m, m < a1.n → 0 < (a1.cell m).cnt → (a1.cell m).off + (a1.cell m).cnt ≤ a1.len := fun m hm => (h1.1 m hm).1
    -- a non-empty cell other than i ends before i's cell starts
    have before : ∀ m, m < a1.n → m ≠ i → 0 < (a1.cell m).cnt →
        (a1.cell m).off + (a1.cell m).cnt ≤ (a1.cell i).off := by
      intro m hm hmi hm0
      by_cases hi0 : (a1.cell i).cnt = 0
      · have := hb m hm (by omega); omega
      · have := h1.2 m i hm hi1 hmi hm0 (by omega); have := hb m hm (by omega); omega
    rw [e] at hk0 hl0 ⊢
    by_cases ek : k = i
    · subst ek
      have el : l ≠ k := fun x => hkl x.symm
      simp [el] at hl0 ⊢; have := before l hl1 el hl0; omega
    by_cases el : l = i
    · subst el; simp [ek] at hk0 ⊢; have := before k hk1 ek hk0; omega
    simp [ek, el] at hk0 hl0 ⊢; exact h1.2 k l hk1 hl1 hkl hk0 hl0

/-- `clearInput` keeps the invariant (the offset shift is right because cells do not
overlap), and the cleared cell is empty. -/
theorem clearInput_inv {a : Arena} (h : Inv a) {i : Nat} (hi : i < a.n) :
    Inv (clearInput a i) ∧ cellView (clearInput a i) i = [] := by
  by_cases h0 : (a.cell i).cnt = 0
  · have e : clearInput a i = a := by simp [clearInput, h0]
    rw [e]; exact ⟨h, by simp [cellView, view, h0]⟩
  have hci := h.1 i hi
  have hb : ∀ m, m < a.n → 0 < (a.cell m).cnt → (a.cell m).off + (a.cell m).cnt ≤ a.len := fun m hm => (h.1 m hm).1
  have cellE : ∀ k, (clearInput a i).cell k =
      if k = i then ⟨0, 0⟩
      else if 0 < (a.cell k).cnt ∧ (a.cell i).off < (a.cell k).off then
        ⟨(a.cell k).off - (a.cell i).cnt, (a.cell k).cnt⟩ else a.cell k := by
    intro k; simp [clearInput, h0]
  have bufE : ∀ j, (clearInput a i).buf j =
      if j < (a.cell i).off then a.buf j else a.buf (j + (a.cell i).cnt) := by
    intro j; simp [clearInput, h0]
  have lenE : (clearInput a i).len = a.len - (a.cell i).cnt := by simp [clearInput, h0]
  have nE : (clearInput a i).n = a.n := by simp [clearInput, h0]
  -- every other non-empty cell lies wholly before or wholly after i's range
  have side : ∀ k, k < a.n → k ≠ i → 0 < (a.cell k).cnt →
      (a.cell k).off + (a.cell k).cnt ≤ (a.cell i).off ∨
      ((a.cell i).off < (a.cell k).off ∧ (a.cell i).off + (a.cell i).cnt ≤ (a.cell k).off) := by
    intro k hk hki hk0
    rcases h.2 k i hk hi hki hk0 (by omega) with x | x
    · exact Or.inl x
    · exact Or.inr ⟨by omega, x⟩
  have hsame : ∀ k, k < a.n → k ≠ i → cellView (clearInput a i) k = cellView a k := by
    intro k hk hki
    by_cases hk0 : (a.cell k).cnt = 0
    · unfold cellView; rw [cellE]; simp only [hki, ite_false]
      split <;> simp [view, hk0]
    rcases side k hk hki (by omega) with x | ⟨x1, x2⟩
    · unfold cellView; rw [cellE]
      rw [if_neg hki, if_neg (by omega)]
      apply view_congr (by rfl); intro j hj; rw [bufE, if_pos (by omega)]
    · unfold cellView; rw [cellE]
      rw [if_neg hki, if_pos ⟨by omega, x1⟩]
      apply view_congr (by rfl); intro j hj
      simp only at hj ⊢
      rw [bufE, if_neg (by omega)]; congr 1; omega
  refine ⟨⟨fun k hk => ?_, fun k l hk hl hkl hk0 hl0 => ?_⟩, ?_⟩
  · rw [nE] at hk
    by_cases ek : k = i
    · subst ek; refine ⟨by rw [cellE]; simp, ?_⟩
      unfold cellView; rw [cellE]; simp [view, WF]
    · refine ⟨?_, by rw [hsame k hk ek]; exact (h.1 k hk).2⟩
      rw [cellE, lenE]; simp only [ek, ite_false]
      by_cases hk0 : (a.cell k).cnt = 0
      · split <;> simp [hk0]
      have := hb k hk (by omega)
      rcases side k hk ek (by omega) with x | ⟨x1, x2⟩
      · rw [if_neg (by omega)]; intro; omega
      · rw [if_pos ⟨by omega, x1⟩]; simp; omega
  · rw [nE] at hk hl
    rw [cellE] at hk0
    rw [cellE] at hl0
    by_cases ek : k = i
    · subst ek; simp at hk0
    by_cases el : l = i
    · subst el; simp at hl0
    simp only [ek, el, ite_false] at hk0 hl0
    rw [cellE, cellE]; simp only [ek, el, ite_false]
    have hk0' : 0 < (a.cell k).cnt := by split at hk0 <;> simp_all
    have hl0' : 0 < (a.cell l).cnt := by split at hl0 <;> simp_all
    have d := h.2 k l hk hl hkl hk0' hl0'
    rcases side k hk ek hk0' with x | ⟨x1, x2⟩ <;> rcases side l hl el hl0' with y | ⟨y1, y2⟩
    · rw [if_neg (by omega), if_neg (by omega)]; exact d
    · rw [if_neg (by omega), if_pos ⟨hl0', y1⟩]; simp; omega
    · rw [if_pos ⟨hk0', x1⟩, if_neg (by omega)]; simp; omega
    · rw [if_pos ⟨hk0', x1⟩, if_pos ⟨hl0', y1⟩]; simp; omega
  · unfold cellView; rw [cellE]; simp [view]

end DPL.Arena
