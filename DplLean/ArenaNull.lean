import DplLean.ArenaFindings

/-!
# Can `processDanglingInputs` see a null first message?

`DataRelayer::processDanglingInputs` (src/DataRelayer.cxx) starts, for every valid slot
and every expiring input, with

```c++
auto& part = mCache[ti * mDistinctRoutesIndex.size() + routeIndex];  // remote/dev up to 6d11296827de
// auto part = mArenas[ti].cell(routeIdx);                          // #16330, on remote/dev since 0d267ec5d787
if (!part.empty() && (part | get_header{0}) != nullptr) { headerPresent++; continue; }
```

On remote/dev since #16330 was merged it is the arena form (0d267ec5d787 DataRelayer.cxx
:187-189), and the arena is `CostFix2.SArena`: `ArenaCurrent` carries the result below
over to it (`runC_dangling_never_null`), with `consumeExisting` as at 0d267ec5d787 :911-925.

`get_header{0}` is `get_dataref_indices{0, 0}`, which reads
`o2::header::get<DataHeader*>(r[0]->GetData())` before comparing anything: if the cell is
non-empty and its first `MessagePtr` was moved out (null), this dereferences null.
(`danglingHead` below.)

What moves messages out of a cell (`Msg.null` in `Arena.lean`), on both code bases:
* `consumeExistingInputsForTimeslice` (Process): copies each header and **moves the
  payloads** out, leaving nulls at payload positions only. `moveOut k` nulls the first
  `k` payloads of every group: `k = 1` is the code before "DPL: keep every payload when
  consuming existing inputs", `k = width` (every payload) after it.
* `consumeAllInputsForTimeslice`, `pruneCache`, `setOldestPossibleInput`, `clear`: the
  whole cell goes (empty vector / `SlotArena` moved out and `resize`d).
* `SlotArena::prepareAppend` relocation and `dropInput`: nulls only *outside* any cell.
* The expiration handler: `part.clear()` / `clearInput`, then append the handler's
  `[header, payload]` (every handler whose checker can return true fills both:
  `enumerate`, `dummy`, `fetchFromFairMQ`; `doNothing` is only paired with
  `expireNever`).
* Early forwarding (`forwardOnInsertion`) runs `routeForwardedMessages(..., copyByDefault
  = true, ...)`: it copies; `saveInSlot` then moves the (non-null) received messages in.
  Forwarding after processing works on the caller-owned result of consume*, not on the
  cache.

Result (`dangling_never_null`, `dev_dangling_never_null`): **unreachable**. The invariant
is `Arena.Inv` (resp. `CInv`): every cell is `WF`, i.e. whole header/payload groups whose
header positions hold `Msg.hdr`; payload positions may hold `null`. Every operation keeps
it, so the first message of a non-empty cell is always a header and the check reads
`present` or `absent`.

Ordering / lock: every operation above that touches the cache runs entirely inside one
`std::scoped_lock(mMutex)` (DataRelayer's recursive mutex): `relay`/`saveInSlot`,
`consumeAll*`, `consumeExisting*`, `completeSlot` (MT stack), `pruneCache`, `prunePending`,
`setOldestPossibleInput`, `clear`, `setPipelineLength`, and `processDanglingInputs` itself
holds it from the check to the append. On the MT stack the worker threads (dispatch) only
get a caller-owned `SlotArena` back from `completeSlot` and never hold a span into
`mArenas`; so any concurrent execution is a sequence of the atomic steps modelled here,
and a theorem about every sequence covers every interleaving of dispatch threads with
the device loop. On remote/dev (single-threaded dispatch) the same holds trivially.
-/

namespace DPL.Arena

/-! ## Moving payloads out of a cell -/

/-- `consumeExisting`'s effect on the cell it leaves behind: per group, the header stays
and the first `k sp si` payloads are moved out (`null`). -/
def moveOut (k : Nat → Nat → Nat) : List Msg → List Msg
  | [] => []
  | .hdr sp si :: rest =>
    .hdr sp si :: ((List.replicate (min (k sp si) (width sp si)) Msg.null ++
      ((rest.take (width sp si)).drop (k sp si))) ++ moveOut k (rest.drop (width sp si)))
  | m :: rest => m :: rest
termination_by l => l.length
decreasing_by simp_wf; have := width_pos sp si; omega

/-- Before the fix: only payload 0 of each part. -/
def kBug : Nat → Nat → Nat := fun _ _ => 1
/-- After the fix: every payload of each part. -/
def kFix : Nat → Nat → Nat := width

/-- remote/dev: the fix (4ba89c85b794) is merged as d3a409de2754 (vector cache, at
6d11296827de DataRelayer.cxx:991-999, the payload loop :996-998), and kept by #16330
(0d267ec5d787: the per-input loop DataRelayer.cxx:911-925, the payload loop :920-922).
`kBug` is historical. -/
abbrev kCurrent : Nat → Nat → Nat := kFix

theorem moveOut_spec (k : Nat → Nat → Nat) : ∀ (r : List Msg), WF r = true →
    WF (moveOut k r) = true ∧ (moveOut k r).length = r.length
  | [] , _ => by simp [moveOut, WF]
  | .hdr sp si :: rest, hw => by
    simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨ih1, ih2⟩ := moveOut_spec k (rest.drop (width sp si)) hw.2
    have hmid : (List.replicate (min (k sp si) (width sp si)) Msg.null ++
        ((rest.take (width sp si)).drop (k sp si))).length = width sp si := by
      simp [List.length_take, List.length_drop]; omega
    rw [moveOut]
    generalize (List.replicate (min (k sp si) (width sp si)) Msg.null ++
        ((rest.take (width sp si)).drop (k sp si))) = mid at hmid ⊢
    have hd : (mid ++ moveOut k (rest.drop (width sp si))).drop (width sp si) =
        moveOut k (rest.drop (width sp si)) := by rw [← hmid]; exact List.drop_left
    refine ⟨?_, ?_⟩
    · simp only [WF, Bool.and_eq_true, decide_eq_true_eq, List.length_append]
      refine ⟨by omega, ?_⟩
      rw [hd]; exact ih1
    · simp only [List.length_cons, List.length_append, hmid, ih2, List.length_drop]; omega
  | .pay _ :: _, hw => by simp [WF] at hw
  | .null :: _, hw => by simp [WF] at hw
termination_by r => r.length
decreasing_by simp_wf; have := width_pos sp si; omega

/-- The caller's copy after the fix: the header (copied) and every payload (moved), per
part. On a whole-groups span it is the span itself, so it is whole groups too. -/
def copyFixed : List Msg → List Msg
  | [] => []
  | .hdr sp si :: rest => .hdr sp si :: (rest.take (width sp si) ++ copyFixed (rest.drop (width sp si)))
  | _ :: _ => []
termination_by l => l.length
decreasing_by simp_wf; have := width_pos sp si; omega

theorem copyFixed_eq : ∀ (r : List Msg), WF r = true → copyFixed r = r
  | [], _ => by simp [copyFixed]
  | .hdr sp si :: rest, hw => by
    simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hw
    rw [copyFixed, copyFixed_eq _ hw.2, List.take_append_drop]
  | .pay _ :: _, hw => by simp [WF] at hw
  | .null :: _, hw => by simp [WF] at hw
termination_by r => r.length
decreasing_by simp_wf; have := width_pos sp si; omega

/-! ## In-place rewrite of one arena cell -/

/-- Overwrite cell `i`'s range in place with `f` of its view (cells and length unchanged):
what `consumeExistingInputsForTimeslice` does to `mArenas[slot]` by moving out of
`arena.cell(arg)`. -/
def rewrite (a : Arena) (i : Nat) (f : List Msg → List Msg) : Arena :=
  let c := a.cell i
  { a with buf := fun j => if c.off ≤ j ∧ j < c.off + c.cnt then (f (view a c)).getD (j - c.off) .null else a.buf j }

theorem rewrite_spec {a : Arena} (h : Inv a) {i : Nat} (hi : i < a.n) {f : List Msg → List Msg}
    (hf : ∀ r, WF r = true → WF (f r) = true ∧ (f r).length = r.length) :
    Inv (rewrite a i f) ∧ cellView (rewrite a i f) i = f (cellView a i) := by
  have hfi := hf _ (h.1 i hi).2
  have hcell : (rewrite a i f).cell = a.cell := rfl
  have hlen : (f (cellView a i)).length = (a.cell i).cnt := by
    rw [hfi.2]; simp [cellView]
  have hself : cellView (rewrite a i f) i = f (cellView a i) := by
    apply List.ext_getElem
    · simp only [cellView, length_view, hcell]; exact hlen.symm
    · intro j h1 h2
      have hj : j < (a.cell i).cnt := by omega
      have e : (rewrite a i f).buf ((a.cell i).off + j) = (f (cellView a i)).getD j .null := by
        simp only [rewrite]; rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]; rfl
      show (view (rewrite a i f) ((rewrite a i f).cell i))[j] = _
      simp only [view, List.getElem_map, List.getElem_range, hcell]
      rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  refine ⟨⟨fun k hk => ?_, fun k l hk hl hkl h1 h2 => h.2 k l hk hl hkl h1 h2⟩, hself⟩
  refine ⟨(h.1 k hk).1, ?_⟩
  by_cases e : k = i
  · subst e; rw [hself]; exact hfi.1
  · have : cellView (rewrite a i f) k = cellView a k := by
      by_cases hz : (a.cell k).cnt = 0
      · simp [cellView, view, rewrite, hz]
      exact frame h hi hk e rfl (fun j _ hn => by simp only [rewrite]; rw [if_neg hn])
    rw [this]; exact (h.1 k hk).2

theorem rewrite_n (a : Arena) (i : Nat) (f : List Msg → List Msg) : (rewrite a i f).n = a.n := rfl

/-- `consumeExistingInputsForTimeslice` on the slot's arena: every input in turn. -/
def consumeExistingArena (k : Nat → Nat → Nat) (a : Arena) : Arena :=
  (List.range a.n).foldl (fun b i => rewrite b i (moveOut k)) a

theorem foldl_rewrite_inv (k : Nat → Nat → Nat) : ∀ (is : List Nat) (b : Arena) (n : Nat),
    Inv b → b.n = n → (∀ i ∈ is, i < n) →
    Inv (is.foldl (fun b i => rewrite b i (moveOut k)) b) ∧
      (is.foldl (fun b i => rewrite b i (moveOut k)) b).n = n
  | [], b, n, h, hn, _ => ⟨h, hn⟩
  | i :: is, b, n, h, hn, hall => by
    simp only [List.foldl_cons]
    have hi : i < b.n := by rw [hn]; exact hall i (by simp)
    exact foldl_rewrite_inv k is _ n (rewrite_spec h hi (moveOut_spec k)).1 hn
      (fun j hj => hall j (by simp [hj]))

theorem consumeExisting_inv (k : Nat → Nat → Nat) {a : Arena} (h : Inv a) :
    Inv (consumeExistingArena k a) :=
  (foldl_rewrite_inv k _ a a.n h rfl (fun i hi => by simpa using hi)).1

/-! ## The dangling-input check -/

inductive Head where
  /-- `part.empty()`: go on to the checker. -/
  | absent
  /-- `get_header{0}` found a header: `headerPresent++; continue`. -/
  | present
  /-- `r[0]` is a moved-from `MessagePtr`: `r[0]->GetData()` dereferences null. -/
  | nullDeref
  /-- `r[0]` is not a header: `get_dataref_indices` throws "Not a DataHeader". -/
  | notHeader
  deriving DecidableEq, Repr

/-- `!part.empty() && (part | get_header{0}) != nullptr`, as far as `r[0]` decides it. -/
def danglingHead : List Msg → Head
  | [] => .absent
  | .hdr _ _ :: _ => .present
  | .null :: _ => .nullDeref
  | .pay _ :: _ => .notHeader

theorem danglingHead_wf : ∀ {r : List Msg}, WF r = true →
    danglingHead r = .absent ∨ danglingHead r = .present
  | [], _ => by simp [danglingHead]
  | .hdr _ _ :: _, _ => by simp [danglingHead]
  | .null :: _, hw => by simp [WF] at hw
  | .pay _ :: _, hw => by simp [WF] at hw

/-! ## #16330 / MT stack: every relayer operation, including consumeExisting -/

/-- The relayer's operations on one slot's arena, with `consumeExisting` (old or fixed). -/
inductive OpN where
  | base (o : Op)
  | consumeExisting (k : Nat → Nat → Nat)

def stepN (a : Arena) : OpN → Option Arena
  | .base o => stepFixed a o
  | .consumeExisting k => some (consumeExistingArena k a)

theorem stepN_inv {a b : Arena} {o : OpN} (h : Inv a) (hs : stepN a o = some b) : Inv b := by
  cases o with
  | base o => exact stepFixed_inv h hs
  | consumeExisting k =>
    simp only [stepN, Option.some.injEq] at hs; subst hs; exact consumeExisting_inv k h

theorem runN_inv : ∀ (os : List OpN) (a b : Arena), Inv a → os.foldlM stepN a = some b → Inv b
  | [], a, b, h, hs => by simp at hs; subst hs; exact h
  | o :: os, a, b, h, hs => by
    simp only [List.foldlM_cons] at hs
    cases e : stepN a o with
    | none => rw [e] at hs; cases hs
    | some a' => rw [e] at hs; exact runN_inv os a' b (stepN_inv h e) hs

/-- **(b), arena.** After any sequence of relayer operations from a fresh slot (relay,
expire, drop, consumeAll/prune, consumeExisting with or without the payload fix), the
dangling-input check of any input finds a header or an empty cell, never a null first
message. -/
theorem dangling_never_null (os : List OpN) (n : Nat) (b : Arena)
    (hrun : os.foldlM stepN (fresh n) = some b) {i : Nat} (hi : i < b.n) :
    danglingHead (cellView b i) = .absent ∨ danglingHead (cellView b i) = .present :=
  danglingHead_wf ((runN_inv os _ b (fresh_inv n) hrun).1 i hi).2

/-! ## remote/dev up to 6d11296827de (historical): one `std::vector<MessagePtr>` per (slot, input)

Since #16330 (0d267ec5d787) the relayer stores messages in a `SlotArena`; the result for
the code on `dev` is `ArenaCurrent.runC_dangling_never_null` / `Current.current_dangling_never_null`. -/

/-- `mCache` of one slot on remote/dev up to 6d11296827de: input `i`'s vector. -/
abbrev Cache := Nat → List Msg

def CInv (c : Cache) : Prop := ∀ i, WF (c i) = true

inductive DevOp where
  /-- `saveInSlot`: `target.emplace_back(std::move(span[i]))` for one header group. -/
  | relay (i : Nat) (ms : List Msg)
  /-- `part.clear(); part.emplace_back(header); part.emplace_back(payload)`. -/
  | expire (i : Nat)
  /-- `consumeExistingInputsForTimeslice` (header copied, payloads moved). -/
  | consumeExisting (k : Nat → Nat → Nat)
  /-- `consumeAllInputsForTimeslice` / `pruneCache` / `clear`: every vector emptied. -/
  | consumeAll

def devStep (c : Cache) : DevOp → Option Cache
  | .relay i ms => if WF ms = true then some (fun j => if j = i then c j ++ ms else c j) else none
  | .expire i => some (fun j => if j = i then expired else c j)
  | .consumeExisting k => some (fun j => moveOut k (c j))
  | .consumeAll => some (fun _ => [])

theorem devStep_inv {c d : Cache} {o : DevOp} (h : CInv c) (hs : devStep c o = some d) : CInv d := by
  cases o with
  | relay i ms =>
    simp only [devStep] at hs; split at hs
    · rename_i hm; cases hs; intro j; dsimp only; split
      · exact WF_append _ _ (h j) hm
      · exact h j
    · cases hs
  | expire i =>
    simp only [devStep, Option.some.injEq] at hs; subst hs; intro j; dsimp only; split
    · exact expired_wf
    · exact h j
  | consumeExisting k =>
    simp only [devStep, Option.some.injEq] at hs; subst hs; intro j; exact (moveOut_spec k _ (h j)).1
  | consumeAll =>
    simp only [devStep, Option.some.injEq] at hs; subst hs; intro j; simp [WF]

theorem devRun_inv : ∀ (os : List DevOp) (c d : Cache), CInv c → os.foldlM devStep c = some d → CInv d
  | [], c, d, h, hs => by simp at hs; subst hs; exact h
  | o :: os, c, d, h, hs => by
    simp only [List.foldlM_cons] at hs
    cases e : devStep c o with
    | none => rw [e] at hs; cases hs
    | some c' => rw [e] at hs; exact devRun_inv os c' d (devStep_inv h e) hs

/-- **(b), remote/dev.** Same statement for the vector-of-vectors cache. -/
theorem dev_dangling_never_null (os : List DevOp) (d : Cache)
    (hrun : os.foldlM devStep (fun _ => []) = some d) (i : Nat) :
    danglingHead (d i) = .absent ∨ danglingHead (d i) = .present :=
  danglingHead_wf (devRun_inv os _ d (fun _ => by simp [WF]) hrun i)

/-! ## Traces -/

/-- The multi-payload part of the new test: one header, three payloads. -/
def multi : List Msg := [.hdr 3 3, .pay 1, .pay 2, .pay 3]

-- Before the fix the slot keeps payloads 1 and 2 and the caller's copy is not whole groups.
#guard moveOut kBug multi == [.hdr 3 3, .null, .pay 2, .pay 3]
#guard !WF (copyExisting multi)
-- After the fix every payload is moved out; the caller gets the part whole.
#guard moveOut kFix multi == [.hdr 3 3, .null, .null, .null]
#guard copyFixed multi == multi
-- Either way the header stays first: the next dangling check reads `present`.
#guard danglingHead (moveOut kBug multi) == .present
#guard danglingHead (moveOut kFix multi) == .present
-- Old-style pairs keep working.
#guard moveOut kFix [.hdr 0 0, .pay 1, .hdr 0 0, .pay 2] == [.hdr 0 0, .null, .hdr 0 0, .null]
-- Only a step that moved a *header* out of a cell would reach the null dereference; none does.
#guard danglingHead [.null, .pay 1] == .nullDeref
#guard !WF [.null, .pay 1]

end DPL.Arena
