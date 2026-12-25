import DplLean.MultipartFindings
import DplLean.MultipartAgreeDevice

/-!
# The validated ingress (fix for M1-M3)

Source: O2 remote/dev 10d9842c85ca plus the session `mpingress` change
"DPL: validate multipart layouts where they enter a device". **On dev**: merged as #16354
(head a9de7441ee88, merge 22b846f5a206, in remote/dev 73f2b83c8f62); the `getInputTypes`
lambda there (DataProcessingDevice.cxx:1926-2039) is `getInputTypesFix`, and a rejected
multipart is dropped (`info.parts.fParts.clear()`, :2215). Since #16395 (0b9706ca1c16, in
10e621402a6d) the lambda passes the part size to the header lookups of the further split
headers (DataProcessingDevice.cxx:2071-2073 there): the walk is `MultipartStack.getTB`
with the length known; here a header is a typed message, so `getInputTypesFix` is unchanged.

`getInputTypesFix` is the fixed `getInputTypes` lambda of
`DataProcessingDevice::handleData`:

* a header in the last position is rejected before `parts.At(pi + 1)` (M3 odd count);
* a new-style block must fit: `pi + sp < parts.Size()`, in `size_t` (M1 new-style twin,
  M2);
* the old-style block end `pi + max(sp, 1) * 2` is computed in `size_t`, so it cannot
  wrap to `pi` (M1);
* every further header of an old-style block must be a DataHeader with a
  DataProcessingHeader, the same `splitPayloadParts`, and not look like a new-style
  header (`si != sp`), since relay and the views read each of them;
* the final check also fails when any entry is Invalid (`hasInvalid`), so an Invalid
  entry can no longer offset a miscount elsewhere (M2).

The result: a rejected list is dropped whole (`info.parts` cleared), an accepted list
is one on which `handleValidMessages` hands `relay` only in-bounds ranges.

* `fix_m1` .. `fix_old_second_wrap`: every finding list is rejected (`decide`);
  `fix_tests`: on the DPL test layouts and `wAll` the fix returns what the original did.
* `getInputTypesFix_acc`: on any list shorter than 2^31 messages, an accepted list is a
  tiling of well-formed blocks (`Acc`): control pairs, new-style blocks that fit, and
  old-style blocks of `max(sp, 1)` pairs that fit.
* `fix_hvm_inBounds`: on an accepted list `handleValidMessages` terminates and every
  `relay` call has `nMessages ≥ 0` and reaches no message at or past `parts.Size()`,
  whatever the headers say.
-/

namespace DPL.Multipart

/-- Header `k > 0` of an old-style block whose first header is `d`. -/
def pairOk (r : List Msg) (d : DH) (i : Nat) : Bool :=
  match r[i]? with
  | some (.hdr (.dh e) dph) => dph && e.sp == d.sp && e.si != e.sp
  | _ => false

/-- The old-style inner loop of the fix: pair `k` is Data if `pairOk`, Invalid otherwise. -/
def oldEntriesFix (r : List Msg) (d : DH) (s : GS) (pi j : Nat) : GS :=
  (List.range j).foldl (fun s k =>
    let p := pi + 2 * (k + 1)
    if pairOk r d p then s.ins p 2 .data else s.ins p 0 .invalid) (s.ins pi 2 .data)

def gitStepFix (r : List Msg) (pi : Nat) (s : GS) : R (St GS (Option (List Entry))) := do
  if pi + 1 = r.length then pure (.done none) else
  let m ← look true r pi
  let sih ← m.sih pi
  let _ ← m.dh? pi
  if sih then pure (.cont (pi + 2) (s.ins pi 2 .sourceInfo)) else
  let dih ← m.dih pi
  if dih then pure (.cont (pi + 2) (s.ins pi 2 .domainInfo)) else
  match ← m.dh? pi with
  | none => pure (.cont (pi + 2) (s.ins pi 0 .invalid))
  | some d =>
    let p ← look true r (pi + 1)
    if p = .null then .err (.nullDeref (pi + 1))
    else if !d.psOk then pure (.cont (pi + 2) (s.ins pi 0 .invalid))
    else if !m.dph then pure (.cont (pi + 2) (s.ins pi 2 .invalid))
    else if pNew d then
      if r.length ≤ pi + d.sp then pure (.cont (pi + 2) (s.ins pi 0 .invalid))
      else pure (.cont (pi + (d.sp - 1) + 2) (s.ins pi (u32 (d.sp + 1)) .data))
    else
      let fin := pi + 2 * nPairs d
      if r.length < fin then pure (.cont (pi + 2) (s.ins pi 0 .invalid))
      else
        let j := (fin - pi - 1) / 2
        pure (.cont (pi + 2 * j + 2) (oldEntriesFix r d s pi j))

def gitFinFix (r : List Msg) (s : GS) : R (Option (List Entry)) :=
  if s.res.any (·.ty = .invalid) ∨ s.res.length + s.nTot ≠ r.length then .ok none
  else .ok (some s.res)

def getInputTypesFix (r : List Msg) : R (Option (List Entry)) :=
  loop r.length (gitStepFix r) (gitFinFix r) (r.length + 1) 0 ⟨[], 0⟩

/-! ## Every finding is rejected -/

theorem fix_m1 : getInputTypesFix mWrap = .ok none := by decide
theorem fix_m1n : getInputTypesFix mWrapNew = .ok none := by decide
theorem fix_m2 : getInputTypesFix mComp = .ok none := by decide
theorem fix_m2_short : getInputTypesFix [Hd 2 2, P] = .ok none := by decide
theorem fix_m3_odd : getInputTypesFix [Hd 0 0] = .ok none := by decide
theorem fix_odd_tail : getInputTypesFix [Hd 0 0, P, Hd 0 0] = .ok none := by decide
theorem fix_null_header : getInputTypesFix [.empty, P] = .ok none := by decide
theorem fix_no_dph : getInputTypesFix [HnoDph 0 0, P] = .ok none := by decide
theorem fix_old_second_new : getInputTypesFix [Hd 2 0, P, Hd 2 2, P] = .ok none := by decide
theorem fix_old_second_pay : getInputTypesFix [Hd 2 0, P, P, P] = .ok none := by decide
theorem fix_old_second_nodph : getInputTypesFix [Hd 2 0, P, HnoDph 2 1, P] = .ok none := by decide
theorem fix_old_second_wrap : getInputTypesFix [Hd 2 0, P, Hd 2147483648 1, P] = .ok none := by decide

/-! ## Unchanged on the DPL layouts -/

theorem fix_tests : ∀ r ∈ [tSingle, tOld3, tNew3, tMixed, wAll],
    getInputTypesFix r = getInputTypes r := by
  decide

#guard [tSeq, tPairs].all fun r => getInputTypesFix r == getInputTypes r

/-! ## Accepted lists are well-formed blocks -/

/-- The entries of an old-style block of `n` pairs at `i`. -/
def pairsE (i n : Nat) : List Entry := (List.range n).map fun k => ⟨i + 2 * k, 2, .data⟩

/-- `Acc r i es`: the entries `es` describe well-formed blocks tiling `[i, size)`. -/
inductive Acc (r : List Msg) : Nat → List Entry → Prop
  | nil : Acc r r.length []
  | ctrl {i : Nat} {t : IT} {rest : List Entry} : (t = .sourceInfo ∨ t = .domainInfo) →
      i + 2 ≤ r.length → Acc r (i + 2) rest → Acc r i (⟨i, 2, t⟩ :: rest)
  | new {i : Nat} {d : DH} {dph : Bool} {rest : List Entry} : r[i]? = some (.hdr (.dh d) dph) →
      pNew d = true → i + d.sp + 1 ≤ r.length → Acc r (i + d.sp + 1) rest →
      Acc r i (⟨i, d.sp + 1, .data⟩ :: rest)
  | old {i : Nat} {d : DH} {dph : Bool} {rest : List Entry} : r[i]? = some (.hdr (.dh d) dph) →
      pNew d = false → i + 2 * nPairs d ≤ r.length → Acc r (i + 2 * nPairs d) rest →
      Acc r i (pairsE i (nPairs d) ++ rest)

def hasInv (es : List Entry) : Bool := es.any (·.ty = .invalid)

theorem GS.ins_res (s : GS) (p l : Nat) (t : IT) : (s.ins p l t).res = s.res ++ [⟨p, l, t⟩] := rfl

theorem pairsE_succ (i n : Nat) : pairsE i (n + 1) = pairsE i n ++ [⟨i + 2 * n, 2, .data⟩] := by
  simp [pairsE, List.range_succ]

theorem oldFix_cases (r : List Msg) (d : DH) (pi : Nat) : ∀ (j : Nat) (s : GS),
    (oldEntriesFix r d s pi j).res = s.res ++ pairsE pi (j + 1) ∨
    ∃ t, (oldEntriesFix r d s pi j).res = s.res ++ t ∧ hasInv t = true := by
  intro j
  induction j with
  | zero => intro s; left; simp [oldEntriesFix, pairsE, GS.ins_res]
  | succ j ih =>
    intro s
    have hs : oldEntriesFix r d s pi (j + 1) =
        (fun s k => let p := pi + 2 * (k + 1)
          if pairOk r d p then s.ins p 2 .data else s.ins p 0 .invalid) (oldEntriesFix r d s pi j) j := by
      simp only [oldEntriesFix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hs]
    rcases ih s with h | ⟨t, ht, hi⟩
    · simp only
      split
      · left; rw [GS.ins_res, h, pairsE_succ _ (j + 1)]; simp
      · right; refine ⟨pairsE pi (j + 1) ++ [⟨pi + 2 * (j + 1), 0, .invalid⟩], ?_, ?_⟩
        · rw [GS.ins_res, h]; simp
        · simp [hasInv]
    · simp only
      split
      · right; exact ⟨t ++ [⟨pi + 2 * (j + 1), 2, .data⟩], by rw [GS.ins_res, ht]; simp, by
          simp only [hasInv, List.any_append] at hi ⊢; simp [hi]⟩
      · right; exact ⟨t ++ [⟨pi + 2 * (j + 1), 0, .invalid⟩], by rw [GS.ins_res, ht]; simp, by
          simp only [hasInv, List.any_append] at hi ⊢; simp [hi]⟩


/-- One step of the fixed `getInputTypes`: it appends an Invalid entry, or it accepts a
well-formed block that ends inside the list. -/
theorem stepFix_cases {r : List Msg} {pi i' : Nat} {s s' : GS} (hpi : pi < r.length)
    (h : gitStepFix r pi s = .ok (.cont i' s')) :
    (∃ t, s'.res = s.res ++ t ∧ hasInv t = true) ∨
    (∃ t, (t = .sourceInfo ∨ t = .domainInfo) ∧ s' = s.ins pi 2 t ∧ i' = pi + 2 ∧
      pi + 2 ≤ r.length) ∨
    (∃ d dph, r[pi]? = some (.hdr (.dh d) dph) ∧ pNew d = true ∧ pi + d.sp + 1 ≤ r.length ∧
      s' = s.ins pi (u32 (d.sp + 1)) .data ∧ i' = pi + d.sp + 1) ∨
    (∃ d dph, r[pi]? = some (.hdr (.dh d) dph) ∧ pNew d = false ∧
      pi + 2 * nPairs d ≤ r.length ∧ i' = pi + 2 * nPairs d ∧
      s' = oldEntriesFix r d s pi (nPairs d - 1)) := by
  have inv : ∀ p l, s' = s.ins p l .invalid →
      (∃ t, s'.res = s.res ++ t ∧ hasInv t = true) := fun p l he =>
    ⟨[⟨p, l, .invalid⟩], by rw [he, GS.ins_res], by simp [hasInv]⟩
  unfold gitStepFix at h
  by_cases hl : pi + 1 = r.length
  · simp [hl] at h
  simp only [hl, ite_false] at h
  unfold look at h
  rcases hr : r[pi]? with _ | m
  · simp [hr] at h
  rw [hr] at h
  rcases m with _ | _ | _ | ⟨k, dph⟩
  · simp [Msg.sih] at h
  · simp [Msg.sih, Msg.dih, Msg.dh?] at h
    exact Or.inl (inv pi 0 h.2.symm)
  · simp [Msg.sih, Msg.dih, Msg.dh?] at h
    exact Or.inl (inv pi 0 h.2.symm)
  rcases k with d | _ | _ | _
  · rcases hr2 : r[pi + 1]? with _ | m2
    · simp [Msg.sih, Msg.dih, Msg.dh?, hr2] at h
    simp only [Msg.sih, Msg.dih, Msg.dh?, hr2, R.bind_ok, Bool.false_eq_true,
      ite_false, R.pure_eq] at h
    split at h
    · simp at h
    split at h
    · simp at h; exact Or.inl (inv pi 0 h.2.symm)
    split at h
    · simp at h; exact Or.inl (inv pi 2 h.2.symm)
    split at h
    · rename_i hn
      split at h
      · simp at h; exact Or.inl (inv pi 0 h.2.symm)
      · rename_i hfit
        simp at h
        have : 0 < d.sp := by unfold pNew at hn; simp at hn; omega
        exact Or.inr (Or.inr (Or.inl ⟨d, dph, rfl, hn, by omega, h.2.symm, by omega⟩))
    · rename_i hn
      split at h
      · simp at h; exact Or.inl (inv pi 0 h.2.symm)
      · rename_i hfit
        simp at h
        have hp := nPairs_pos d
        refine Or.inr (Or.inr (Or.inr ⟨d, dph, rfl, by simpa using hn, by omega, by omega, ?_⟩))
        rw [← h.2]; congr 1; omega
  · simp [Msg.sih, Msg.dh?] at h
    exact Or.inr (Or.inl ⟨_, Or.inl rfl, h.2.symm, h.1.symm, by omega⟩)
  · simp [Msg.sih, Msg.dih, Msg.dh?] at h
    exact Or.inr (Or.inl ⟨_, Or.inr rfl, h.2.symm, h.1.symm, by omega⟩)
  · simp [Msg.sih, Msg.dih, Msg.dh?] at h
    exact Or.inl (inv pi 0 h.2.symm)


theorem stepFix_done {r : List Msg} {pi : Nat} {s : GS} {a : Option (List Entry)}
    (h : gitStepFix r pi s = .ok (.done a)) : a = none := by
  unfold gitStepFix at h
  by_cases hl : pi + 1 = r.length
  · simp [hl] at h; exact h.symm
  simp only [hl, ite_false] at h
  unfold look at h
  rcases hr : r[pi]? with _ | m
  · simp [hr] at h
  rw [hr] at h
  rcases m with _ | _ | _ | ⟨k, dph⟩
  · simp [Msg.sih] at h
  · simp [Msg.sih, Msg.dih, Msg.dh?] at h
  · simp [Msg.sih, Msg.dih, Msg.dh?] at h
  rcases k with d | _ | _ | _
  · rcases hr2 : r[pi + 1]? with _ | m2
    · simp [Msg.sih, Msg.dih, Msg.dh?, hr2] at h
    simp only [Msg.sih, Msg.dih, Msg.dh?, hr2, R.bind_ok, Bool.false_eq_true, ite_false,
      R.pure_eq] at h
    repeat' split at h
    all_goals simp at h
  all_goals simp [Msg.sih, Msg.dih, Msg.dh?] at h

theorem stepFix_mono {r : List Msg} {pi i' : Nat} {s s' : GS} (hpi : pi < r.length)
    (h : gitStepFix r pi s = .ok (.cont i' s')) :
    ∃ t, s'.res = s.res ++ t ∧ (hasInv s.res = true → hasInv s'.res = true) := by
  have keep : ∀ t, s'.res = s.res ++ t → ∃ t, s'.res = s.res ++ t ∧ (hasInv s.res = true → hasInv s'.res = true) :=
    fun t ht => ⟨t, ht, fun hi => by rw [ht]; simp only [hasInv, List.any_append] at hi ⊢; simp [hi]⟩
  rcases stepFix_cases hpi h with ⟨t, ht, _⟩ | ⟨t, _, rfl, _, _⟩ | ⟨d, dph, _, _, _, rfl, _⟩ |
      ⟨d, dph, _, _, _, _, rfl⟩
  · exact keep t ht
  · exact keep _ (GS.ins_res _ _ _ _)
  · exact keep _ (GS.ins_res _ _ _ _)
  · rcases oldFix_cases r d pi (nPairs d - 1) s with ht | ⟨t, ht, _⟩
    · exact keep _ ht
    · exact keep t ht

theorem loopFix_inv {r : List Msg} : ∀ (f i : Nat) (s : GS) (es : List Entry), hasInv s.res = true →
    loop r.length (gitStepFix r) (gitFinFix r) f i s ≠ .ok (some es) := by
  intro f
  induction f with
  | zero => intro i s es _; simp [loop]
  | succ f ih =>
    intro i s es hi
    simp only [loop]
    split
    · unfold gitFinFix; simp [hasInv] at hi; simp [hi]
    · rename_i hni
      match hg : gitStepFix r i s with
      | .ok (.cont i' s') =>
        obtain ⟨_, _, hm⟩ := stepFix_mono (by omega) hg
        exact ih i' s' es (hm hi)
      | .ok (.done a) => rw [stepFix_done hg]; simp
      | .err e => simp

/-- What the fixed `getInputTypes` accepts is well-formed: the entries it returns
describe blocks tiling the whole list. -/
theorem loopFix_acc {r : List Msg} (hs : Small r) : ∀ (f i : Nat) (s : GS) (es : List Entry),
    i ≤ r.length → loop r.length (gitStepFix r) (gitFinFix r) f i s = .ok (some es) →
    ∃ rest, es = s.res ++ rest ∧ Acc r i rest := by
  intro f
  induction f with
  | zero => intro i s es _ h; simp [loop] at h
  | succ f ih =>
    intro i s es hi h
    simp only [loop] at h
    split at h
    · rename_i hle
      have : i = r.length := by omega
      subst this
      unfold gitFinFix at h
      split at h
      · simp at h
      · simp at h; exact ⟨[], by simp [h], Acc.nil⟩
    · rename_i hni
      match hg : gitStepFix r i s with
      | .ok (.done a) => rw [hg] at h; rw [stepFix_done hg] at h; simp at h
      | .err e => rw [hg] at h; simp at h
      | .ok (.cont i' s') =>
        rw [hg] at h
        simp only at h
        rcases stepFix_cases (by omega) hg with ⟨t, ht, hinv⟩ | ⟨t, ht, rfl, rfl, hle⟩ |
            ⟨d, dph, hr, hn, hle, rfl, rfl⟩ | ⟨d, dph, hr, hn, hle, rfl, rfl⟩
        · exact absurd h (loopFix_inv f i' s' es (by rw [ht]; simp only [hasInv, List.any_append] at hinv ⊢; simp [hinv]))
        · obtain ⟨rest, hes, hacc⟩ := ih _ _ es hle h
          exact ⟨_ :: rest, by rw [hes, GS.ins_res]; simp, Acc.ctrl ht hle hacc⟩
        · obtain ⟨rest, hes, hacc⟩ := ih _ _ es hle h
          have hu : u32 (d.sp + 1) = d.sp + 1 := u32_small (by unfold Small at hs; unfold W; omega)
          exact ⟨_ :: rest, by rw [hes, GS.ins_res, hu]; simp, Acc.new hr hn hle hacc⟩
        · rcases oldFix_cases r d i (nPairs d - 1) s with ho | ⟨t, ho, hinv⟩
          · obtain ⟨rest, hes, hacc⟩ := ih _ _ es hle h
            have hp := nPairs_pos d
            refine ⟨pairsE i (nPairs d) ++ rest, ?_, Acc.old hr hn hle hacc⟩
            rw [hes, ho, show nPairs d - 1 + 1 = nPairs d by omega]; simp
          · exact absurd h (loopFix_inv f _ _ es (by rw [ho]; simp only [hasInv, List.any_append] at hinv ⊢; simp [hinv]))

theorem getInputTypesFix_acc {r : List Msg} {es : List Entry} (hs : Small r)
    (h : getInputTypesFix r = .ok (some es)) : Acc r 0 es := by
  obtain ⟨rest, hes, hacc⟩ := loopFix_acc hs _ 0 ⟨[], 0⟩ es (by omega) h
  simpa [hes] using hacc


/-! ## handleValidMessages on an accepted list: every relay call is in bounds -/

/-- `relay` gets `nMessages ≥ 0` and touches nothing at or past `parts.Size()`. -/
def InB (r : List Msg) (c : Relay) : Prop := 0 ≤ c.nMsg ∧ c.reach ≤ r.length

def dataE (es : List Entry) : List Entry := es.filter (·.ty = .data)

theorem getElem?_mid {α} (pre : List α) (x : α) (post : List α) :
    (pre ++ x :: post)[pre.length]? = some x := by simp

theorem Acc.ty {r : List Msg} {i : Nat} {es : List Entry} (h : Acc r i es) :
    ∀ e ∈ es, e.ty ≠ .invalid := by
  induction h with
  | nil => simp
  | ctrl ht _ _ ih =>
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · rcases ht with h | h <;> simp [h]
    · exact ih e he
  | new _ _ _ _ ih =>
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · exact ih e he
  | old _ _ _ _ ih =>
    intro e he
    simp only [List.mem_append, pairsE, List.mem_map] at he
    rcases he with ⟨k, _, rfl⟩ | he
    · simp
    · exact ih e he

theorem reach_block (pos k : Nat) (hk : 1 ≤ k) :
    (⟨pos, (k : Int), k - 1⟩ : Relay).reach = pos + k := by
  simp only [Relay.reach, Int.toNat_natCast]
  have h1 : k - 1 + 1 = k := by omega
  rw [h1]
  have h2 : ((k : Int) + k - 1) / k = 1 := by
    rw [show ((k : Int) + k - 1) = (k - 1) + 1 * k by omega, Int.add_mul_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp
  push_cast
  rw [h2]; simp

theorem reach_pairs (pos n : Nat) : (⟨pos, ((2 * n : Nat) : Int), 1⟩ : Relay).reach = pos + 2 * n := by
  simp only [Relay.reach, Int.toNat_natCast]
  push_cast
  omega

theorem hvm_step_big {r : List Msg} {E : List Entry} {ii : Nat} {e : Entry} (f : Nat) (acc : List Relay)
    (hE : E[ii]? = some e) (hd : e.ty = .data) (hl : 2 < e.len) :
    hvmLoop r E (f + 1) ii acc = hvmLoop r E f ((ii + 1 : Nat) : Int) (acc ++ [⟨e.pos, e.len, e.len - 1⟩]) := by
  have hlt : ii < E.length := by
    rcases Nat.lt_or_ge ii E.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hE; simp at hE
  simp only [hvmLoop]
  rw [if_neg (by omega)]
  simp only [Int.toNat_natCast, hE, hd, ne_eq, not_true_eq_false, ite_false, if_pos hl]
  congr 1

theorem hvm_step_pair {r : List Msg} {E : List Entry} {ii : Nat} {e : Entry} (f : Nat) (acc : List Relay)
    {d : DH} {dph : Bool} (hE : E[ii]? = some e) (hd : e.ty = .data) (hl : ¬ 2 < e.len)
    (hr : r[e.pos]? = some (.hdr (.dh d) dph)) :
    hvmLoop r E (f + 1) ii acc =
      let nM : Int := i32 (if d.sp = 0 then 2 else u32 (2 * d.sp))
      hvmLoop r E f (ii + (nM.tdiv 2 - 1) + 1) (acc ++ [⟨e.pos, nM, 1⟩]) := by
  have hlt : ii < E.length := by
    rcases Nat.lt_or_ge ii E.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hE; simp at hE
  simp only [hvmLoop]
  rw [if_neg (by omega)]
  simp only [Int.toNat_natCast, hE, hd, ne_eq, not_true_eq_false, ite_false, if_neg hl, look, hr,
    Msg.dh?]

theorem hvm_data {r : List Msg} (hs : Small r) {i : Nat} {rest : List Entry} (h : Acc r i rest) :
    ∀ (pre C : List Entry) (f : Nat) (acc : List Relay), (dataE rest).length ≤ f →
    ∃ f' acc', f - (dataE rest).length ≤ f' ∧ (∀ c ∈ acc', InB r c) ∧
      hvmLoop r (pre ++ dataE rest ++ C) f pre.length acc =
      hvmLoop r (pre ++ dataE rest ++ C) f' ((pre.length + (dataE rest).length : Nat) : Int) (acc ++ acc') := by
  unfold Small at hs
  induction h with
  | nil => intro pre C f acc _; exact ⟨f, [], by omega, by simp, by simp [dataE]⟩
  | @ctrl i t rest ht _ _ ih =>
    intro pre C f acc hf
    have hd : dataE (⟨i, 2, t⟩ :: rest) = dataE rest := by
      rcases ht with rfl | rfl <;> simp [dataE]
    rw [hd] at hf ⊢; exact ih pre C f acc hf
  | @new i d dph rest hr hn hle _ ih =>
    intro pre C f acc hf
    have hd : dataE (⟨i, d.sp + 1, .data⟩ :: rest) = ⟨i, d.sp + 1, .data⟩ :: dataE rest := by
      simp [dataE]
    rw [hd] at hf ⊢
    simp only [List.length_cons] at hf
    obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by omega⟩
    have hsp : 0 < d.sp := by unfold pNew at hn; simp at hn; omega
    have hE : pre ++ ⟨i, d.sp + 1, .data⟩ :: dataE rest ++ C =
        (pre ++ [⟨i, d.sp + 1, .data⟩]) ++ dataE rest ++ C := by simp
    have hget : (pre ++ [(⟨i, d.sp + 1, .data⟩ : Entry)] ++ dataE rest ++ C)[pre.length]? =
        some ⟨i, d.sp + 1, .data⟩ := by simp
    rw [hE]
    by_cases h2 : 2 < d.sp + 1
    · let c : Relay := ⟨i, ((d.sp + 1 : Nat) : Int), d.sp + 1 - 1⟩
      obtain ⟨f', acc', hf', hin, heq⟩ := ih (pre ++ [⟨i, d.sp + 1, .data⟩]) C f0 (acc ++ [c]) (by omega)
      refine ⟨f', c :: acc', by simp; omega, ?_, ?_⟩
      · intro c' hc; simp only [List.mem_cons] at hc; rcases hc with rfl | hc
        · refine ⟨by simp only [c]; omega, ?_⟩
          show (⟨i, ((d.sp + 1 : Nat) : Int), d.sp + 1 - 1⟩ : Relay).reach ≤ r.length
          rw [reach_block _ _ (by omega)]; omega
        · exact hin c' hc
      · rw [hvm_step_big f0 acc hget rfl h2]
        have hii : ((pre.length + 1 : Nat) : Int) = ((pre ++ [(⟨i, d.sp + 1, .data⟩ : Entry)]).length : Nat) := by simp
        rw [hii, heq, show (pre ++ [(⟨i, d.sp + 1, .data⟩ : Entry)]).length + (dataE rest).length =
          pre.length + ((⟨i, d.sp + 1, .data⟩ : Entry) :: dataE rest).length by simp; omega,
          List.append_assoc acc, List.singleton_append]
    · have h1 : d.sp = 1 := by omega
      let c : Relay := ⟨i, ((2 * 1 : Nat) : Int), 1⟩
      obtain ⟨f', acc', hf', hin, heq⟩ := ih (pre ++ [⟨i, d.sp + 1, .data⟩]) C f0 (acc ++ [c]) (by omega)
      refine ⟨f', c :: acc', by simp; omega, ?_, ?_⟩
      · intro c' hc; simp only [List.mem_cons] at hc; rcases hc with rfl | hc
        · refine ⟨by simp only [c]; omega, ?_⟩
          show (⟨i, ((2 * 1 : Nat) : Int), 1⟩ : Relay).reach ≤ r.length
          rw [reach_pairs]; omega
        · exact hin c' hc
      · rw [hvm_step_pair f0 acc hget rfl h2 hr]
        have hnM : i32 (if d.sp = 0 then 2 else u32 (2 * d.sp)) = ((2 * 1 : Nat) : Int) := by
          simp [h1, i32, u32, W]
        simp only [hnM]
        have hii : (pre.length : Int) + (((2 * 1 : Nat) : Int).tdiv 2 - 1) + 1 =
            ((pre ++ [(⟨i, d.sp + 1, .data⟩ : Entry)]).length : Nat) := by simp
        rw [hii, heq, show (pre ++ [(⟨i, d.sp + 1, .data⟩ : Entry)]).length + (dataE rest).length =
          pre.length + ((⟨i, d.sp + 1, .data⟩ : Entry) :: dataE rest).length by simp; omega,
          List.append_assoc acc, List.singleton_append]
  | @old i d dph rest hr hn hle _ ih =>
    intro pre C f acc hf
    have hd : dataE (pairsE i (nPairs d) ++ rest) = pairsE i (nPairs d) ++ dataE rest := by
      simp only [dataE, pairsE, List.filter_append, List.filter_map, Function.comp_def]
      congr 2
      apply List.filter_eq_self.mpr
      simp
    rw [hd] at hf ⊢
    have hp := nPairs_pos d
    have hlen : (pairsE i (nPairs d)).length = nPairs d := by simp [pairsE]
    simp only [List.length_append, hlen] at hf
    obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by omega⟩
    let c : Relay := ⟨i, ((2 * nPairs d : Nat) : Int), 1⟩
    obtain ⟨f', acc', hf', hin, heq⟩ := ih (pre ++ pairsE i (nPairs d)) C f0 (acc ++ [c]) (by omega)
    obtain ⟨tl, htl⟩ : ∃ tl, pairsE i (nPairs d) = ⟨i, 2, .data⟩ :: tl := by
      obtain ⟨n, hn'⟩ : ∃ n, nPairs d = n + 1 := ⟨nPairs d - 1, by omega⟩
      rw [hn']; exact ⟨(List.range n).map fun k => (⟨i + 2 * (k + 1), 2, .data⟩ : Entry),
        by simp [pairsE, List.range_succ_eq_map, Function.comp_def]⟩
    have hnM : i32 (if d.sp = 0 then 2 else u32 (2 * d.sp)) = ((2 * nPairs d : Nat) : Int) := by
      unfold nPairs at hle ⊢
      by_cases h0 : d.sp = 0
      · simp [h0, i32]
      · simp only [h0, ite_false, u32, W, i32] at hle ⊢
        rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
    have hget : (pre ++ (pairsE i (nPairs d) ++ dataE rest) ++ C)[pre.length]? = some ⟨i, 2, .data⟩ := by
      rw [htl]; simp
    refine ⟨f', c :: acc', by simp [hlen]; omega, ?_, ?_⟩
    · intro c' hc; simp only [List.mem_cons] at hc; rcases hc with rfl | hc
      · refine ⟨by simp only [c]; omega, ?_⟩
        show (⟨i, ((2 * nPairs d : Nat) : Int), 1⟩ : Relay).reach ≤ r.length
        rw [reach_pairs]; omega
      · exact hin c' hc
    · rw [hvm_step_pair f0 acc hget rfl (by simp) hr]
      simp only [hnM]
      have hii : (pre.length : Int) + (((2 * nPairs d : Nat) : Int).tdiv 2 - 1) + 1 =
          ((pre ++ pairsE i (nPairs d)).length : Nat) := by
        rw [Int.tdiv_eq_ediv]
        simp only [show (0 : Int) ≤ ((2 * nPairs d : Nat) : Int) by omega, true_or, ite_true,
          Int.add_zero, List.length_append, hlen]
        omega
      rw [hii]
      have hE : pre ++ (pairsE i (nPairs d) ++ dataE rest) ++ C = pre ++ pairsE i (nPairs d) ++ dataE rest ++ C := by
        simp
      rw [hE, heq, show (pre ++ pairsE i (nPairs d)).length + (dataE rest).length =
          pre.length + (pairsE i (nPairs d) ++ dataE rest).length by simp [Nat.add_assoc],
          List.append_assoc acc, List.singleton_append]

theorem hvm_tail {r : List Msg} (D C : List Entry) (hC : ∀ e ∈ C, e.ty ≠ .data) (acc : List Relay) :
    ∀ m k f, C.length = m + k → m < f → hvmLoop r (D ++ C) f ((D.length + k : Nat) : Int) acc = .ok acc := by
  intro m
  induction m with
  | zero =>
    intro k f hm hf
    obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by omega⟩
    simp only [hvmLoop]
    rw [if_pos (by simp; omega)]
  | succ m ih =>
    intro k f hm hf
    obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by omega⟩
    have hk : k < C.length := by omega
    have hget : (D ++ C)[D.length + k]? = some C[k] := by
      rw [List.getElem?_append_right (by omega)]; simp
    simp only [hvmLoop]
    rw [if_neg (by simp; omega)]
    simp only [Int.toNat_natCast, hget, ne_eq, hC C[k] (List.getElem_mem hk), not_false_eq_true,
      ite_true]
    rw [show ((D.length + k : Nat) : Int) + 1 = ((D.length + (k + 1) : Nat) : Int) by omega]
    exact ih (k + 1) f0 (by omega) (by omega)

/-- **The validated ingress is sound**: on a message list the fixed `getInputTypes`
accepts, `handleValidMessages` terminates and every `relay` call gets a non-negative
message count and stays inside `parts` (M1's hang and M2's read past the end are
impossible), for any header contents. -/
theorem fix_hvm_inBounds {r : List Msg} {es : List Entry} (hs : Small r)
    (h : getInputTypesFix r = .ok (some es)) :
    ∃ cs, hvm r es = .ok cs ∧ ∀ c ∈ cs, InB r c := by
  have hacc := getInputTypesFix_acc hs h
  have hty := hacc.ty
  have hinv : es.filter (·.ty = .invalid) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; simpa using hty e he
  let C := es.filter (·.ty = .sourceInfo) ++ es.filter (·.ty = .domainInfo)
  have hsort : sortEntries es = [] ++ dataE es ++ C := by
    simp only [sortEntries, hinv, dataE, C, List.append_assoc]
  have hC : ∀ e ∈ C, e.ty ≠ .data := by
    intro e he; simp only [C, List.mem_append, List.mem_filter] at he
    rcases he with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h <;> simp [h]
  have hlen : (sortEntries es).length = (dataE es).length + C.length := by rw [hsort]; simp
  obtain ⟨f', acc', hf', hin, heq⟩ := hvm_data hs hacc [] C ((sortEntries es).length + 1) [] (by omega)
  refine ⟨acc', ?_, hin⟩
  unfold hvm
  rw [hsort] at heq ⊢
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at heq ⊢
  have hf2 : C.length < f' := by rw [hsort] at hlen hf'; simp at hlen hf'; omega
  rw [show (0 : Int) = ((0 : Nat) : Int) by rfl, heq]
  have := hvm_tail (r := r) (dataE es) C hC acc' C.length 0 f' (by omega) hf2
  simpa using this

end DPL.Multipart
