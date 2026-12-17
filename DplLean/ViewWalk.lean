import DplLean.Arena

/-!
# Walking the parts of a message span once (`walk_parts`, O2 #16340, merged)

**Where this is.** `walk_parts` is O2 #16340 "DPL: walk the parts of a message span once",
merged into dev on 2026-12-17 (merge 19515049bf52, not in the local checkout; lines below are of
the pull request's post-image, which is ed96b9425bee with its diff applied, the same blobs):
`PartIndices` (DataModelViews.h:282-286), `walk_parts` (:292-327; `iterator::at` reads one
`DataHeader` and returns `{mi, mi + 1, splitPayloadParts}` for a new-style block, else
`{mi, mi + 1, 1}`, so the next part is at `payloadIdx + nPayloads`), and its one user, the loop of
`DataRelayer::consumeExistingInputsForTimeslice` (DataRelayer.cxx:960-968: header copied, all
`nPayloads` payloads moved). The model below was written for the change before it was a pull
request (on 4d9629c314bc); the merged code does what `walk` says, step for step (`width` is the
`block ? splitPayloadParts : 1` of `at`). Off well-formed spans: a null message at a header
position is a pair in `walk` but a null dereference in `at`; no result here is stated off `WF`.

The indexed loop it replaces:

Source: Framework/Core/include/Framework/DataModelViews.h and the loop of
`DataRelayer::consumeExistingInputsForTimeslice` (src/DataRelayer.cxx:991-997 on
4d9629c314bc; on remote/dev 6d11296827de the loop is :991-999, with the inner payload loop
of d3a409de2754, which does not change the header walk compared here; at 0d267ec5d787,
#16330 merged, the same walk over the arena's cell, :911-925). Message model: `DPL.Arena` (`Msg`, `width`, `dr` =
`get_dataref_indices`, `nparts` = `count_parts` on DataHeader-only spans, `WF`).

* `walk` is `cell | walk_parts{}`: one `(headerIdx, payloadIdx, nPayloads)` per part,
  each step reading one header and jumping `1 + nPayloads` messages. A header position
  without a DataHeader counts as a pair, as in the C++ (and as in `count_parts`).
* `walk_dr`: on a well-formed span the `p`-th step is the header `get_header{p}`
  returns, and `payloadIdx + s` is `get_payload{p, s}`'s; `nPayloads` is the width of
  that header (what `get_num_payloads{p}` returns for it).
* `walk_eq_indexed`: the walk visits exactly the `(header, payload)` pairs of the
  indexed loop `for pi < count_parts: get_header{pi}, get_payload{pi, 0}`, in order.
* Cost, in header reads: the indexed loop reads `2 n (n + 1)` headers for `n` parts
  (`indexed_reads`, so `≥ n (n + 1)`), the walk `n ≤ messages / 2` (`walk_reads`).
-/

namespace DPL.ViewWalk

open DPL.Arena

/-- `cell | walk_parts{}` from message `base` on. -/
def walk : List Msg → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | .hdr sp si :: rest, base =>
    (base, base + 1, width sp si) :: walk (rest.drop (width sp si)) (base + 1 + width sp si)
  | _ :: rest, base => (base, base + 1, 1) :: walk (rest.drop 1) (base + 2)
termination_by l => l.length
decreasing_by all_goals simp_wf; omega

/-- One step per part. -/
theorem walk_length : ∀ (r : List Msg) (base : Nat), WF r = true →
    (walk r base).length = nparts r
  | [], _, _ => by simp [walk, nparts]
  | .hdr sp si :: rest, base, hw => by
    simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hw
    rw [walk, nparts, List.length_cons, walk_length _ _ hw.2]
  | .pay _ :: _, _, hw => by simp [WF] at hw
  | .null :: _, _, hw => by simp [WF] at hw
termination_by r => r.length
decreasing_by simp_wf; omega

/-- **The `p`-th step is the indexed lookup of part `p`**: same header as
`get_header{p}`, and `payloadIdx + s` is `get_payload{p, s}` for every `s`. -/
theorem walk_dr : ∀ (r : List Msg) (p s base : Nat), WF r = true → p < nparts r →
    ∃ h w sp si, (walk r base)[p]? = some (base + h, base + h + 1, w) ∧
      dr r p s base = .ok (base + h, base + h + 1 + s) ∧
      r[h]? = some (.hdr sp si) ∧ w = width sp si
  | [], p, _, _, _, hp => by simp [nparts] at hp
  | .hdr sp si :: rest, p, s, base, hw, hp => by
    simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hw
    match p with
    | 0 => exact ⟨0, width sp si, sp, si, by simp [walk], by simp [dr], by simp, rfl⟩
    | p + 1 =>
      rw [nparts] at hp
      obtain ⟨h, w, sp', si', hk, hd, hh, hwd⟩ :=
        walk_dr (rest.drop (width sp si)) p s (base + 1 + width sp si) hw.2 (by omega)
      refine ⟨h + 1 + width sp si, w, sp', si', ?_, ?_, ?_, hwd⟩
      · rw [walk, List.getElem?_cons_succ, hk]
        simp only [Option.some.injEq, Prod.mk.injEq, and_true]
        omega
      · rw [dr, hd]
        simp only [Except.ok.injEq, Prod.mk.injEq]
        omega
      · rw [List.getElem?_drop] at hh
        have e : h + 1 + width sp si = (width sp si + h) + 1 := by omega
        rw [e, List.getElem?_cons_succ]; exact hh
  | .pay _ :: _, _, _, _, hw, _ => by simp [WF] at hw
  | .null :: _, _, _, _, hw, _ => by simp [WF] at hw
termination_by r => r.length
decreasing_by simp_wf; omega

/-- **Same pairs, same order** as the indexed loop of `consumeExistingInputsForTimeslice`
(`get_header{pi}`, `get_payload{pi, 0}` for `pi < count_parts`). -/
theorem walk_eq_indexed (r : List Msg) (hw : WF r = true) :
    (walk r 0).map (fun x => (Except.ok (x.1, x.2.1) : Except Err (Nat × Nat))) =
      (List.range (nparts r)).map (fun p => dr r p 0 0) := by
  apply List.ext_getElem?
  intro p
  simp only [List.getElem?_map]
  by_cases hp : p < nparts r
  · obtain ⟨h, w, sp, si, hk, hd, -⟩ := walk_dr r p 0 0 hw hp
    rw [hk, List.getElem?_range hp]; simp [hd]
  · have : (walk r 0).length ≤ p := by rw [walk_length r 0 hw]; omega
    rw [List.getElem?_eq_none this, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hp)]; rfl

/-! ## Cost in header reads -/

/-- Headers `get_dataref_indices{p, s}` reads (so `get_header{p}`, `get_payload{p, s}`). -/
def drReads : List Msg → Nat → Nat
  | [], _ => 0
  | .hdr sp si :: rest, p =>
    match p with
    | 0 => 1
    | p + 1 => 1 + drReads (rest.drop (width sp si)) p
  | _ :: _, _ => 1
termination_by l => l.length
decreasing_by simp_wf; omega

theorem drReads_eq : ∀ (r : List Msg) (p : Nat), WF r = true → p < nparts r →
    drReads r p = p + 1
  | [], p, _, hp => by simp [nparts] at hp
  | .hdr sp si :: rest, p, hw, hp => by
    simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hw
    match p with
    | 0 => simp [drReads]
    | p + 1 =>
      rw [nparts] at hp
      rw [drReads, drReads_eq _ p hw.2 (by omega)]; omega
  | .pay _ :: _, _, hw, _ => by simp [WF] at hw
  | .null :: _, _, hw, _ => by simp [WF] at hw
termination_by r => r.length
decreasing_by simp_wf; omega

/-- The indexed loop: `count_parts` (all `n` headers) in each of the `n + 1` loop
tests, then `get_header{pi}` and `get_payload{pi, 0}` for each part. -/
def indexedReads (r : List Msg) : Nat :=
  (nparts r + 1) * nparts r + ((List.range (nparts r)).map (fun p => 2 * drReads r p)).sum

/-- The walk reads each header once. -/
def walkReads (r : List Msg) : Nat := (walk r 0).length

theorem sum_range_double (n : Nat) :
    ((List.range n).map (fun p => 2 * (p + 1))).sum = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm]; omega

/-- **Before: quadratic.** `2 n (n + 1)` header reads for a cell of `n` parts. -/
theorem indexed_reads (r : List Msg) (hw : WF r = true) :
    indexedReads r = 2 * nparts r * (nparts r + 1) := by
  have e : (List.range (nparts r)).map (fun p => 2 * drReads r p) =
      (List.range (nparts r)).map (fun p => 2 * (p + 1)) := by
    apply List.map_congr_left
    intro p hp
    rw [drReads_eq r p hw (List.mem_range.mp hp)]
  rw [indexedReads, e, sum_range_double, Nat.mul_assoc, Nat.two_mul, Nat.mul_comm]

/-- Every part holds at least two messages. -/
theorem nparts_le : ∀ (r : List Msg), WF r = true → 2 * nparts r ≤ r.length
  | [], _ => by simp [nparts]
  | .hdr sp si :: rest, hw => by
    simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hw
    have := nparts_le _ hw.2
    have := width_pos sp si
    rw [List.length_drop] at *
    rw [nparts, List.length_cons]; omega
  | .pay _ :: _, hw => by simp [WF] at hw
  | .null :: _, hw => by simp [WF] at hw
termination_by r => r.length
decreasing_by simp_wf; omega

/-- **After: linear.** One read per part, at most half the messages of the cell. -/
theorem walk_reads (r : List Msg) (hw : WF r = true) :
    walkReads r = nparts r ∧ 2 * walkReads r ≤ r.length := by
  rw [walkReads, walk_length r 0 hw]; exact ⟨rfl, nparts_le r hw⟩

/-- Before vs after: `n (n + 1) ≤` the indexed loop, `n` for the walk. -/
theorem walk_vs_indexed (r : List Msg) (hw : WF r = true) :
    nparts r * (nparts r + 1) ≤ indexedReads r ∧ walkReads r = nparts r := by
  rw [indexed_reads r hw]
  exact ⟨by rw [Nat.mul_assoc]; omega, (walk_reads r hw).1⟩

end DPL.ViewWalk
