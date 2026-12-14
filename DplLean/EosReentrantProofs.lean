import DplLean.EosReentrant

/-!
# The end-of-stream drain of a reentrant processor: what is proved

* `fix_no_pending_drop`, `fix_nothing_after_eos` (`Sys.fix`): with the proposed fix
  nothing which a pick would dispatch is cleared at the end of stream, and nothing
  goes out on the channel after the end of stream.
* `all_drops_only_incomplete`: `eos_drops_only_incomplete` (Complete.lean, which
  needs a processor which is not reentrant) re-checked for a reentrant
  consumeWhenAll processor with any number of streams, at the stack tip and with
  the fix: every slot `clear()` drops is incomplete.
* `drain_terminates`: from the end of stream on, every step decreases
  (dirty valid slots, stream work, phase) lexicographically, so the drain stops,
  at the stack tip and with the fix, whatever the policy.

"The stack tip" is the old tip ae4d36d2fb3d (`fix = false`); "the fix" (`fix = true`) is
the code of the rebased stack b3a495d5ee98, where it is part of 9e532ddd7915 (after PR 2;
not on dev). See `EosReentrant`.
-/

namespace DPL.EosR
open Sys

inductive Reach : Sys → Prop
  | init (fix : Bool) (pol : Pol) (n m : Nat) : Reach (mk fix pol n m)
  | step {s s' e} : Reach s → step s e = some s' → Reach s'

def late : Ph → Bool
  | .waitW | .held | .post2 | .post3 | .done => true
  | _ => false

def after : Ph → Bool
  | .held | .post2 | .post3 | .done => true
  | _ => false

def heldPh : Ph → Bool
  | .held | .post2 | .post3 => true
  | _ => false

theorem anyVis_false {s : Sys} (h : s.anyVis = false) : ∀ k, k < s.nSlots → s.vis k = false := by
  intro k hk
  simp only [anyVis, List.any_eq_false, List.mem_range] at h
  simpa using h k hk

theorem anyPicked_false {s : Sys} (h : s.anyPicked = false) : ∀ k, k < s.nSlots → (s.slots k).picked = false := by
  intro k hk
  simp only [anyPicked, List.any_eq_false, List.mem_range] at h
  simpa using h k hk

theorem allOut_true {s : Sys} (h : s.allOut = true) : ∀ i, i < s.nStreams → (s.streams i).inside = false := by
  intro i hi
  simp only [allOut, List.all_eq_true, List.mem_range] at h
  simpa using h i hi

theorem passSlots_novis {s : Sys} (h : ∀ k, k < s.nSlots → s.vis k = false) : s.passSlots = s.slots := by
  funext k; simp only [passSlots]; split
  · rename_i hc; rw [h k hc.1] at hc; simp at hc
  · rfl

theorem passBatch_novis {s : Sys} (h : ∀ k, k < s.nSlots → s.vis k = false) : s.passBatch = [] := by
  simp only [passBatch, List.filterMap_eq_nil_iff, List.mem_range]
  intro k hk; simp [h k hk]

theorem mem_passBatch {s : Sys} {x : Nat × Nat × Op} (h : x ∈ s.passBatch) :
    x.1 < s.nSlots ∧ s.vis x.1 = true ∧ x.2.2 = op s.pol (s.slots x.1) ∧ op s.pol (s.slots x.1) ≠ .wait := by
  simp only [passBatch, List.mem_filterMap, List.mem_range] at h
  obtain ⟨k, hk, hx⟩ := h
  split at hx
  · rename_i hc; cases hx; exact ⟨hk, hc.1, rfl, hc.2⟩
  · cases hx

/-! ## With the fix -/

structure JInv (s : Sys) : Prop where
  notIn : ∀ i, i < s.nStreams → (s.streams i).inside = false → (s.streams i).batch = [] ∧ (s.streams i).cur = none
  clean : late s.ph = true → ∀ k, k < s.nSlots → (s.slots k).valid = true → (s.slots k).dirty = false
  closed : after s.ph = true → s.closed = true ∧ ∀ i, i < s.nStreams → (s.streams i).batch = [] ∧ (s.streams i).cur = none
  wr : heldPh s.ph = true → s.writer = true
  eosPh : Out.eos ∈ s.out → s.ph = .post3 ∨ s.ph = .done
  dp : s.dropPending = []
  ord : s.out.Pairwise (fun a b => a = .eos → b = .eos)

theorem step_fixed {s s' : Sys} {e : Ev} (hs : step s e = some s') :
    s'.fix = s.fix ∧ s'.pol = s.pol ∧ s'.nSlots = s.nSlots ∧ s'.nStreams = s.nStreams := by
  cases e <;> simp only [step] at hs <;> (repeat' first | (split at hs) | (cases hs)) <;>
    simp [setSt]

theorem setSt_streams (s : Sys) (i j : Nat) (st : St) :
    (s.setSt i st).streams j = if j = i then st else s.streams j := rfl

theorem jinv_step {s s' : Sys} {e : Ev} (hfix : s.fix = true) (hI : JInv s) (hs : step s e = some s') : JInv s' := by
  cases e with
  | relay k t =>
    simp only [step] at hs; split at hs
    · rename_i hc
      have hne : Out.eos ∉ s.out := fun h => by rcases hI.eosPh h with h | h <;> simp [h] at hc
      split at hs
      · cases hs
        exact ⟨hI.notIn, fun h => by simp [hc.1, late] at h, fun h => by simp [hc.1, after] at h,
          fun h => by simp [hc.1, heldPh] at h, fun h => absurd h hne, hI.dp, hI.ord⟩
      · split at hs
        · cases hs
          exact ⟨hI.notIn, fun h => by simp [hc.1, late] at h, fun h => by simp [hc.1, after] at h,
            fun h => by simp [hc.1, heldPh] at h, fun h => absurd h hne, hI.dp, hI.ord⟩
        · cases hs
    · cases hs
  | eosIn =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      have hne : Out.eos ∉ s.out := fun h => by rcases hI.eosPh h with h | h <;> simp [h] at hc
      exact ⟨hI.notIn, fun h => by simp [late] at h, fun h => by simp [after] at h,
        fun h => by simp [heldPh] at h, fun h => absurd h hne, hI.dp, hI.ord⟩
    · cases hs
  | queue i =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      have hne : Out.eos ∉ s.out := fun h => by rcases hI.eosPh h with h | h <;> simp [h] at hc
      refine ⟨fun j hj hin => ?_, fun h => by simp [setSt, hc.1, late] at h, fun h => by simp [setSt, hc.1, after] at h,
        fun h => by simp [setSt, hc.1, heldPh] at h, fun h => absurd h hne, hI.dp, hI.ord⟩
      simp only [setSt_streams] at hin ⊢
      split <;> rename_i hji
      · subst hji; simp at hin ⊢; exact hI.notIn j hj (by simpa using hin)
      · simp only [hji, ite_false] at hin; exact hI.notIn j hj hin
    · cases hs
  | begin i =>
    simp only [step] at hs; split at hs
    · rename_i hc
      obtain ⟨hi, hin0, hw, _⟩ := hc
      have hnh : heldPh s.ph = false := by
        cases h : heldPh s.ph
        · rfl
        · rw [hI.wr h] at hw; cases hw
      have hold := hI.notIn i hi hin0
      split at hs
      · rename_i hov; cases hs
        refine ⟨fun j hj hin => ?_, fun h k hk hv => hI.clean h k hk hv, fun h => ⟨(hI.closed h).1, fun j hj => ?_⟩,
          fun h => (by simp [setSt] at h; rw [hnh] at h; cases h), hI.eosPh, hI.dp, hI.ord⟩
        · simp only [setSt_streams] at hin ⊢
          split <;> rename_i hji
          · simp [hji] at hin
          · simp only [hji, ite_false] at hin; exact hI.notIn j hj hin
        · simp only [setSt_streams]
          split <;> rename_i hji
          · subst hji; exact ⟨rfl, ((hI.closed h).2 j hj).2⟩
          · exact (hI.closed h).2 j hj
      · rename_i hov; cases hs
        have hnaft : after s.ph = false := by
          cases h : after s.ph
          · rfl
          · have := (hI.closed h).1
            simp [over, hfix, this] at hov
        -- in the late phase which is not `after` (waitW) nothing is visible
        have hpass : late s.ph = true → s.passSlots = s.slots ∧ s.passBatch = [] := fun hl => by
          have hnv : ∀ k, k < s.nSlots → s.vis k = false := fun k hk => by
            simp only [vis]; cases hv : (s.slots k).valid
            · rfl
            · simp [hI.clean hl k hk hv]
          exact ⟨passSlots_novis hnv, passBatch_novis hnv⟩
        refine ⟨fun j hj hin => ?_, fun h k hk hv => ?_, fun h => (by simp [setSt] at h; rw [hnaft] at h; cases h),
          fun h => (by simp [setSt] at h; rw [hnh] at h; cases h), hI.eosPh, hI.dp, hI.ord⟩
        · simp only [setSt_streams] at hin ⊢
          split <;> rename_i hji
          · simp [hji] at hin
          · simp only [hji, ite_false] at hin; exact hI.notIn j hj hin
        · simp only [setSt] at h hv ⊢
          rw [(hpass h).1] at hv ⊢; exact hI.clean h k hk hv
    · cases hs
  | act i =>
    simp only [step] at hs; split at hs
    · rename_i kb t o rest hb; split at hs
      · rename_i hc; cases hs
        obtain ⟨hi, hin, hcur⟩ := hc
        have hnaft : after s.ph = false := by
          cases h : after s.ph
          · rfl
          · have := ((hI.closed h).2 i hi).1; rw [hb] at this; cases this
        refine ⟨fun j hj hin' => ?_, fun h k' hk hv => ?_, fun h => (by simp [setSt] at h; rw [hnaft] at h; cases h),
          fun h => ?_, hI.eosPh, hI.dp, hI.ord⟩
        · simp only [setSt_streams] at hin' ⊢
          split <;> rename_i hji
          · subst hji; simp [hin] at hin'
          · simp only [hji, ite_false] at hin'; exact hI.notIn j hj hin'
        · simp only [setSt] at h hv ⊢
          by_cases hkk : k' = kb
          · subst hkk; simp only [upd, ite_true] at hv ⊢
            by_cases ho : o = .consume
            · simp [ho] at hv
            · simp only [ho, ite_false] at hv ⊢; exact hI.clean h _ hk hv
          · simp only [upd, hkk, ite_false] at hv ⊢; exact hI.clean h k' hk hv
        · simp only [setSt] at h
          have : after s.ph = true := by revert h; cases s.ph <;> simp [heldPh, after]
          rw [hnaft] at this; cases this
      · cases hs
    · cases hs
  | out i =>
    simp only [step] at hs; split at hs
    · rename_i t hcur; split at hs
      · rename_i hi; cases hs
        have hnaft : after s.ph = false := by
          cases h : after s.ph
          · rfl
          · have := ((hI.closed h).2 i hi).2; rw [hcur] at this; cases this
        have hne : Out.eos ∉ s.out := fun h => by
          rcases hI.eosPh h with h | h <;> simp [h, after] at hnaft
        refine ⟨fun j hj hin' => ?_, fun h k hk hv => hI.clean h k hk hv, fun h => (by simp [setSt] at h; rw [hnaft] at h; cases h),
          fun h => hI.wr h, fun h => ?_, hI.dp, ?_⟩
        · simp only [setSt_streams] at hin' ⊢
          split <;> rename_i hji
          · subst hji; simp at hin' ⊢; exact (hI.notIn j hj hin').1
          · simp only [hji, ite_false] at hin'; exact hI.notIn j hj hin'
        · simp only [setSt, List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact absurd h hne
          · cases h
        · simp only [setSt]
          refine List.pairwise_append.mpr ⟨hI.ord, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          intro hae; subst hae; exact absurd ha hne
      · cases hs
    · cases hs
  | fin i =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      obtain ⟨hi, _, hb, hcur⟩ := hc
      refine ⟨fun j hj hin' => ?_, fun h k hk hv => hI.clean h k hk hv, fun h => ⟨(hI.closed h).1, fun j hj => ?_⟩,
        fun h => hI.wr h, hI.eosPh, hI.dp, hI.ord⟩
      · simp only [setSt_streams] at hin' ⊢
        split <;> rename_i hji
        · subst hji; exact ⟨hb, hcur⟩
        · simp only [hji, ite_false] at hin'; exact hI.notIn j hj hin'
      · simp only [setSt_streams]
        split <;> rename_i hji
        · subst hji; exact ⟨hb, hcur⟩
        · exact (hI.closed h).2 j hj
    · cases hs
  | exitDrain =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      obtain ⟨hph, _, hvis, hpk⟩ := hc
      have hne : Out.eos ∉ s.out := fun h => by rcases hI.eosPh h with h | h <;> simp [h] at hph
      refine ⟨hI.notIn, fun _ k hk hv => ?_, fun h => by simp [after] at h, fun h => by simp [heldPh] at h,
        fun h => absurd h hne, hI.dp, hI.ord⟩
      have h1 := anyVis_false hvis k hk
      have h2 := anyPicked_false (hpk hfix) k hk
      simp only at hv ⊢
      cases hd : (s.slots k).dirty
      · rfl
      · simp [vis, hv, hd, h2] at h1
    · cases hs
  | lockW =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      obtain ⟨hph, hall⟩ := hc
      have hne : Out.eos ∉ s.out := fun h => by rcases hI.eosPh h with h | h <;> simp [h] at hph
      refine ⟨hI.notIn, fun _ k hk hv => hI.clean (by simp [hph, late]) k hk hv,
        fun _ => ⟨hfix, fun i hi => hI.notIn i hi (allOut_true hall i hi)⟩, fun _ => rfl,
        fun h => absurd h hne, hI.dp, hI.ord⟩
    · cases hs
  | cb =>
    simp only [step] at hs; split at hs
    · rename_i hph; cases hs
      have hne : Out.eos ∉ s.out := fun h => by rcases hI.eosPh h with h | h <;> simp [h] at hph
      refine ⟨hI.notIn, fun _ k hk hv => hI.clean (by simp [hph, late]) k hk hv,
        fun _ => hI.closed (by simp [hph, after]), fun _ => hfix, fun h => absurd h hne, hI.dp, hI.ord⟩
    · cases hs
  | sendEos =>
    simp only [step] at hs; split at hs
    · rename_i hph; cases hs
      refine ⟨hI.notIn, fun _ k hk hv => hI.clean (by simp [hph, late]) k hk hv,
        fun _ => hI.closed (by simp [hph, after]), fun _ => hI.wr (by simp [hph, heldPh]),
        fun _ => Or.inl rfl, hI.dp, ?_⟩
      exact List.pairwise_append.mpr ⟨hI.ord, List.pairwise_singleton _ _, fun _ _ b hb _ => by
        simpa using hb⟩
    · cases hs
  | clear =>
    simp only [step] at hs; split at hs
    · rename_i hph; cases hs
      refine ⟨hI.notIn, fun _ k _ hv => by simp at hv, fun _ => hI.closed (by simp [hph, after]),
        fun h => by simp [heldPh] at h, fun _ => Or.inr rfl, ?_, hI.ord⟩
      simp only [List.filter_eq_nil_iff, List.mem_range]
      intro k hk
      cases hv : (s.slots k).valid
      · simp
      · simp [hI.clean (by simp [hph, late]) k hk hv]
    · cases hs

theorem mk_jinv (fix : Bool) (pol : Pol) (n m : Nat) : JInv (mk fix pol n m) :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun h => by simp [mk, late] at h, fun h => by simp [mk, after] at h,
    fun h => by simp [mk, heldPh] at h, fun h => by simp [mk] at h, rfl, List.Pairwise.nil⟩

theorem reach_jinv {s : Sys} (h : Reach s) (hfix : s.fix = true) : JInv s := by
  induction h with
  | init fix pol n m => exact mk_jinv fix pol n m
  | step _ hs ih =>
    have hf := (step_fixed hs).1; rw [hf] at hfix
    exact jinv_step hfix (ih hfix) hs

/-- **With the fix, nothing which a pick would dispatch is dropped at the end of stream.** -/
theorem fix_no_pending_drop {s : Sys} (h : Reach s) (hfix : s.fix = true) : s.dropPending = [] :=
  (reach_jinv h hfix).dp

/-- **With the fix, the end of stream is the last thing on the channel**: no data goes
out after it. -/
theorem fix_nothing_after_eos {s : Sys} (h : Reach s) (hfix : s.fix = true) :
    s.out.Pairwise (fun a b => a = .eos → b = .eos) :=
  (reach_jinv h hfix).ord


/-! ## consumeWhenAll, reentrant, at the stack tip and with the fix -/

structure AInv (s : Sys) : Prop where
  a1 : ∀ k, k < s.nSlots → (s.slots k).valid = true → 2 ≤ (s.slots k).has →
    (s.slots k).dirty = true ∨ (s.slots k).picked = true
  a2 : ∀ k, k < s.nSlots → (s.slots k).picked = true →
    ∃ i, i < s.nStreams ∧ (s.streams i).inside = true ∧ k ∈ (s.streams i).batch.map (·.1)
  a3 : late s.ph = true → ∀ k, k < s.nSlots → (s.slots k).valid = true → (s.slots k).dirty = true →
    (s.slots k).picked = true
  a4 : after s.ph = true → ∀ k, k < s.nSlots → (s.slots k).picked = false
  a5 : ∀ i, i < s.nStreams → ∀ x ∈ (s.streams i).batch, x.2.2 = .consume
  dr : s.dropReady = []

theorem after_late {p : Ph} (h : after p = true) : late p = true := by cases p <;> simp_all [after, late]

theorem op_all_ne_wait {sl : Slot} : op .all sl ≠ .wait ↔ 2 ≤ sl.has := by
  simp only [op]; split <;> simp_all

theorem ainv_step {s s' : Sys} {e : Ev} (hpol : s.pol = .all) (hI : AInv s) (hs : step s e = some s') : AInv s' := by
  -- a step which changes neither slots, nor `inside`/`batch` of any stream, nor the phase's class
  cases e with
  | relay k t =>
    simp only [step] at hs; split at hs
    · rename_i hc
      have nl : late s.ph = false := by simp [hc.1, late]
      have na : after s.ph = false := by simp [hc.1, after]
      split at hs
      · rename_i hc2; cases hs
        refine ⟨fun j hj hv hh => ?_, fun j hj hp => ?_, fun h => by simp [nl] at h, fun h => by simp [na] at h,
          hI.a5, hI.dr⟩
        · by_cases hjk : j = k
          · subst hjk; simp [upd]
          · simp only [upd, hjk, ite_false] at hv hh ⊢; exact hI.a1 j hj hv hh
        · by_cases hjk : j = k
          · subst hjk; simp only [upd, ite_true] at hp; exact hI.a2 j hj hp
          · simp only [upd, hjk, ite_false] at hp; exact hI.a2 j hj hp
      · split at hs
        · cases hs
          refine ⟨fun j hj hv hh => ?_, fun j hj hp => ?_, fun h => by simp [nl] at h, fun h => by simp [na] at h,
            hI.a5, hI.dr⟩
          · by_cases hjk : j = k
            · subst hjk; simp [upd] at hh
            · simp only [upd, hjk, ite_false] at hv hh ⊢; exact hI.a1 j hj hv hh
          · by_cases hjk : j = k
            · subst hjk; simp [upd] at hp
            · simp only [upd, hjk, ite_false] at hp; exact hI.a2 j hj hp
        · cases hs
    · cases hs
  | eosIn =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      exact ⟨hI.a1, hI.a2, fun h => by simp [late] at h, fun h => by simp [after] at h, hI.a5, hI.dr⟩
    · cases hs
  | queue i =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      refine ⟨hI.a1, fun k hk hp => ?_, fun h => by simp [setSt, hc.1, late] at h,
        fun h => by simp [setSt, hc.1, after] at h, fun j hj x hx => ?_, hI.dr⟩
      · obtain ⟨j, hj, hin, hm⟩ := hI.a2 k hk hp
        refine ⟨j, hj, ?_, ?_⟩ <;> simp only [setSt_streams] <;> split <;> rename_i hji <;>
          (try subst hji) <;> simp_all
      · simp only [setSt_streams] at hx; split at hx
        · rename_i hji; subst hji; exact hI.a5 j hj x hx
        · exact hI.a5 j hj x hx
    · cases hs
  | begin i =>
    simp only [step] at hs; split at hs
    · rename_i hc
      obtain ⟨hi, hin0, _, _⟩ := hc
      have own : ∀ k, k < s.nSlots → (s.slots k).picked = true →
          ∃ j, j < s.nStreams ∧ j ≠ i ∧ (s.streams j).inside = true ∧ k ∈ (s.streams j).batch.map (·.1) := by
        intro k hk hp
        obtain ⟨j, hj, hin, hm⟩ := hI.a2 k hk hp
        refine ⟨j, hj, fun hji => ?_, hin, hm⟩
        subst hji; rw [hin0] at hin; cases hin
      split at hs
      · cases hs
        refine ⟨hI.a1, fun k hk hp => ?_, hI.a3, hI.a4, fun j hj x hx => ?_, hI.dr⟩
        · obtain ⟨j, hj, hji, hin, hm⟩ := own k hk hp
          exact ⟨j, hj, by simp [setSt_streams, hji, hin], by simpa [setSt_streams, hji] using hm⟩
        · simp only [setSt_streams] at hx; split at hx
          · simp at hx
          · exact hI.a5 j hj x hx
      · cases hs
        have hps : ∀ k, s.passSlots k = if k < s.nSlots ∧ s.vis k = true then
            { s.slots k with dirty := false, picked := op s.pol (s.slots k) != .wait } else s.slots k := fun _ => rfl
        refine ⟨fun k hk hv hh => ?_, fun k hk hp => ?_, fun h k hk hv hd => ?_, fun h k hk => ?_,
          fun j hj x hx => ?_, hI.dr⟩
        · simp only [hps] at hv hh ⊢
          by_cases hvis : k < s.nSlots ∧ s.vis k = true
          · simp only [if_pos hvis] at hv hh ⊢; right; rw [hpol]; simp [op, hh]
          · simp only [if_neg hvis] at hv hh ⊢; exact hI.a1 k hk hv hh
        · simp only [hps] at hp; split at hp <;> rename_i hvis
          · refine ⟨i, hi, by simp [setSt_streams], ?_⟩
            simp only [setSt_streams, ite_true, List.mem_map]
            refine ⟨(k, (s.slots k).ts, op s.pol (s.slots k)), ?_, rfl⟩
            simp only [passBatch, List.mem_filterMap, List.mem_range]
            refine ⟨k, hvis.1, ?_⟩
            have : op s.pol (s.slots k) ≠ .wait := by simpa using hp
            simp [hvis.2, this]
          · obtain ⟨j, hj, hji, hin, hm⟩ := own k hk hp
            exact ⟨j, hj, by simp [setSt_streams, hji, hin], by simpa [setSt_streams, hji] using hm⟩
        · simp only [hps, setSt] at hv hd h ⊢
          by_cases hvis : k < s.nSlots ∧ s.vis k = true
          · simp only [if_pos hvis] at hd; simp at hd
          · simp only [if_neg hvis] at hv hd ⊢; exact hI.a3 h k hk hv hd
        · simp only [hps, setSt] at h ⊢; split <;> rename_i hvis
          · exfalso
            have hv := hvis.2; simp only [vis, Bool.and_eq_true, Bool.not_eq_true'] at hv
            have := hI.a3 (after_late h) k hk hv.1.1 hv.1.2; rw [hv.2] at this; cases this
          · exact hI.a4 h k hk
        · simp only [setSt_streams] at hx; split at hx
          · have := (mem_passBatch hx).2.2; rw [this.1, hpol]
            have hne := this.2; rw [hpol] at hne
            simp only [op] at hne ⊢; split <;> simp_all
          · exact hI.a5 j hj x hx
    · cases hs
  | act i =>
    simp only [step] at hs; split at hs
    · rename_i kb t o rest hb; split at hs
      · rename_i hc; cases hs
        obtain ⟨hi, hin, _⟩ := hc
        have ho : o = .consume := hI.a5 i hi (kb, t, o) (by rw [hb]; simp)
        subst ho
        refine ⟨fun k hk hv hh => ?_, fun k hk hp => ?_, fun h k hk hv hd => ?_, fun h k hk => ?_,
          fun j hj x hx => ?_, hI.dr⟩
        · simp only [setSt, upd] at hv hh ⊢
          by_cases hkk : k = kb
          · simp [hkk] at hv
          · simp only [hkk, ite_false] at hv hh ⊢; exact hI.a1 k hk hv hh
        · simp only [setSt, upd] at hp; split at hp
          · simp at hp
          · rename_i hkk
            obtain ⟨j, hj, hin', hm⟩ := hI.a2 k hk hp
            refine ⟨j, hj, ?_, ?_⟩
            · simp only [setSt_streams]; split
              · rename_i hji; subst hji; exact hin
              · exact hin'
            · simp only [setSt_streams]; split
              · rename_i hji; subst hji; rw [hb] at hm
                simp only [List.map_cons, List.mem_cons] at hm
                rcases hm with hm | hm
                · exact absurd hm hkk
                · exact hm
              · exact hm
        · simp only [setSt, upd] at hv hd h ⊢
          by_cases hkk : k = kb
          · simp [hkk] at hv
          · simp only [hkk, ite_false] at hv hd ⊢; exact hI.a3 h k hk hv hd
        · simp only [setSt, upd] at h ⊢; split
          · rfl
          · exact hI.a4 h k hk
        · simp only [setSt_streams] at hx; split at hx
          · rename_i hji; subst hji; exact hI.a5 j hj x (by rw [hb]; exact List.mem_cons_of_mem _ hx)
          · exact hI.a5 j hj x hx
      · cases hs
    · cases hs
  | out i =>
    simp only [step] at hs; split at hs
    · split at hs
      · cases hs
        refine ⟨hI.a1, fun k hk hp => ?_, hI.a3, hI.a4, fun j hj x hx => ?_, hI.dr⟩
        · obtain ⟨j, hj, hin, hm⟩ := hI.a2 k hk hp
          refine ⟨j, hj, ?_, ?_⟩ <;> simp only [setSt_streams] <;> split <;> rename_i hji <;>
            (try subst hji) <;> simp_all
        · simp only [setSt_streams] at hx; split at hx
          · rename_i hji; subst hji; exact hI.a5 j hj x hx
          · exact hI.a5 j hj x hx
      · cases hs
    · cases hs
  | fin i =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      obtain ⟨hi, _, hb, _⟩ := hc
      refine ⟨hI.a1, fun k hk hp => ?_, hI.a3, hI.a4, fun j hj x hx => ?_, hI.dr⟩
      · obtain ⟨j, hj, hin, hm⟩ := hI.a2 k hk hp
        have hji : j ≠ i := fun hji => by subst hji; rw [hb] at hm; simp at hm
        exact ⟨j, hj, by simp [setSt_streams, hji, hin], by simpa [setSt_streams, hji] using hm⟩
      · simp only [setSt_streams] at hx; split at hx
        · rename_i hji; subst hji; exact hI.a5 j hj x hx
        · exact hI.a5 j hj x hx
    · cases hs
  | exitDrain =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      refine ⟨hI.a1, hI.a2, fun _ k hk hv hd => ?_, fun h => by simp [after] at h, hI.a5, hI.dr⟩
      have h1 := anyVis_false hc.2.2.1 k hk
      simp only at hv hd ⊢
      cases hp : (s.slots k).picked
      · simp [vis, hv, hd, hp] at h1
      · rfl
    · cases hs
  | lockW =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      refine ⟨hI.a1, hI.a2, fun _ => hI.a3 (by simp [hc.1, late]), fun _ k hk => ?_, hI.a5, hI.dr⟩
      cases hp : (s.slots k).picked
      · rfl
      · obtain ⟨j, hj, hin, _⟩ := hI.a2 k hk hp
        rw [allOut_true hc.2 j hj] at hin; cases hin
    · cases hs
  | cb =>
    simp only [step] at hs; split at hs
    · rename_i hph; cases hs
      exact ⟨hI.a1, hI.a2, fun _ => hI.a3 (by simp [hph, late]), fun _ => hI.a4 (by simp [hph, after]), hI.a5, hI.dr⟩
    · cases hs
  | sendEos =>
    simp only [step] at hs; split at hs
    · rename_i hph; cases hs
      exact ⟨hI.a1, hI.a2, fun _ => hI.a3 (by simp [hph, late]), fun _ => hI.a4 (by simp [hph, after]), hI.a5, hI.dr⟩
    · cases hs
  | clear =>
    simp only [step] at hs; split at hs
    · rename_i hph; cases hs
      refine ⟨fun _ _ hv => by simp at hv, fun _ _ hp => by simp at hp, fun _ _ _ hv => by simp at hv,
        fun _ _ _ => rfl, hI.a5, ?_⟩
      simp only [List.filter_eq_nil_iff, List.mem_range]
      intro k hk
      cases hv : (s.slots k).valid
      · simp
      · have hp := hI.a4 (by simp [hph, after]) k hk
        have hd : (s.slots k).dirty = false := by
          cases hd : (s.slots k).dirty
          · rfl
          · have := hI.a3 (by simp [hph, late]) k hk hv hd; rw [hp] at this; cases this
        have : ¬ 2 ≤ (s.slots k).has := fun h2 => by
          rcases hI.a1 k hk hv h2 with h | h
          · rw [hd] at h; cases h
          · rw [hp] at h; cases h
        rw [hpol]; simp [op, this]
    · cases hs

theorem mk_ainv (fix : Bool) (n m : Nat) : AInv (mk fix .all n m) :=
  ⟨fun _ _ hv => by simp [mk] at hv, fun _ _ hp => by simp [mk] at hp, fun h => by simp [mk, late] at h,
    fun h => by simp [mk, after] at h, fun _ _ _ hx => by simp [mk] at hx, rfl⟩

/-- **`eos_drops_only_incomplete`, re-checked with a reentrant processor** (consumeWhenAll,
any number of streams, at the stack tip and with the fix): every slot which
`DataRelayer::clear` drops at the end of stream is incomplete. -/
theorem all_drops_only_incomplete {s : Sys} (h : Reach s) (hpol : s.pol = .all) : s.dropReady = [] := by
  suffices AInv s from this.dr
  induction h with
  | init fix pol n m => simp only [mk] at hpol; subst hpol; exact mk_ainv fix n m
  | step _ hs ih =>
    have hp := (step_fixed hs).2.1; rw [hp] at hpol
    exact ainv_step hpol (ih hpol) hs


/-! ## The drain terminates (stack tip and fix, any policy) -/

def msum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => msum f n + f n

theorem msum_le {f g : Nat → Nat} : ∀ n, (∀ k, k < n → f k ≤ g k) → msum f n ≤ msum g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (msum_le n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

theorem msum_lt {f g : Nat → Nat} : ∀ n, (∀ k, k < n → f k ≤ g k) → ∀ k, k < n → f k < g k → msum f n < msum g n
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk, hlt => by
    simp only [msum]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact Nat.add_lt_add_of_lt_of_le (msum_lt n (fun j hj => h j (Nat.lt_succ_of_lt hj)) k hk hlt) (h n (Nat.lt_succ_self n))
    · exact Nat.add_lt_add_of_le_of_lt (msum_le k fun j hj => h j (Nat.lt_succ_of_lt hj)) hlt

def dval (sl : Slot) : Nat := if sl.valid && sl.dirty then 1 else 0

def wst (st : St) : Nat :=
  3 * (if st.queued then 1 else 0) + 2 * st.batch.length + (if st.cur.isSome then 1 else 0) + (if st.inside then 1 else 0)

def rank : Ph → Nat
  | .streaming => 6 | .draining => 5 | .waitW => 4 | .held => 3 | .post2 => 2 | .post3 => 1 | .done => 0

/-- (dirty valid slots, work of the streams, phase). -/
def measure (s : Sys) : Nat × Nat × Nat :=
  (msum (fun k => dval (s.slots k)) s.nSlots, msum (fun i => wst (s.streams i)) s.nStreams, rank s.ph)

def LexR : Nat × Nat × Nat → Nat × Nat × Nat → Prop := Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

theorem lexR_wf : WellFounded LexR :=
  (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩)).wf

theorem lex_mk {d d' w w' r r' : Nat} (hd : d' ≤ d) (h : d' < d ∨ w' < w ∨ (w' = w ∧ r' < r)) :
    LexR (d', w', r') (d, w, r) := by
  rcases Nat.lt_or_eq_of_le hd with h1 | rfl
  · exact Prod.Lex.left _ _ h1
  · rcases h with h | h | ⟨rfl, h⟩
    · exact absurd h (Nat.lt_irrefl _)
    · exact Prod.Lex.right _ (Prod.Lex.left _ _ h)
    · exact Prod.Lex.right _ (Prod.Lex.right _ h)

structure TInv (s : Sys) : Prop where
  notIn : ∀ i, i < s.nStreams → (s.streams i).inside = false → (s.streams i).batch = [] ∧ (s.streams i).cur = none
  cl : after s.ph = false → s.closed = false

theorem tinv_step {s s' : Sys} {e : Ev} (hI : TInv s) (hs : step s e = some s') : TInv s' := by
  have keep : ∀ i (st : St), (st.inside = false → st.batch = [] ∧ st.cur = none) →
      ∀ j, j < s.nStreams → ((s.setSt i st).streams j).inside = false →
        ((s.setSt i st).streams j).batch = [] ∧ ((s.setSt i st).streams j).cur = none := by
    intro i st hst j hj hin
    simp only [setSt_streams] at hin ⊢
    split <;> rename_i hji
    · simp only [hji, ite_true] at hin; exact hst hin
    · simp only [hji, ite_false] at hin; exact hI.notIn j hj hin
  cases e with
  | relay k t =>
    simp only [step] at hs; split at hs
    · split at hs
      · cases hs; exact ⟨hI.notIn, hI.cl⟩
      · split at hs
        · cases hs; exact ⟨hI.notIn, hI.cl⟩
        · cases hs
    · cases hs
  | eosIn =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs; exact ⟨hI.notIn, fun _ => hI.cl (by simp [hc, after])⟩
    · cases hs
  | queue i =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      exact ⟨keep i _ (fun h => hI.notIn i hc.2.2.1 (by simpa using h)), hI.cl⟩
    · cases hs
  | begin i =>
    simp only [step] at hs; split at hs
    · split at hs
      · cases hs; exact ⟨keep i _ (fun h => by simp at h), hI.cl⟩
      · cases hs; exact ⟨fun j hj hin => keep i _ (fun h => by simp at h) j hj hin, hI.cl⟩
    · cases hs
  | act i =>
    simp only [step] at hs; split at hs
    · split at hs
      · rename_i hc; cases hs
        exact ⟨fun j hj hin => keep i _ (fun h => by simp [hc.2.1] at h) j hj hin, hI.cl⟩
      · cases hs
    · cases hs
  | out i =>
    simp only [step] at hs; split at hs
    · rename_i t hcur; split at hs
      · rename_i hi; cases hs
        refine ⟨keep i _ (fun h => ?_), hI.cl⟩
        have := (hI.notIn i hi (by simpa using h)).2; rw [hcur] at this; cases this
      · cases hs
    · cases hs
  | fin i =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs; exact ⟨keep i _ (fun _ => ⟨hc.2.2.1, hc.2.2.2⟩), hI.cl⟩
    · cases hs
  | exitDrain =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs; exact ⟨hI.notIn, fun _ => hI.cl (by simp [hc.1, after])⟩
    · cases hs
  | lockW =>
    simp only [step] at hs; split at hs
    · cases hs; exact ⟨hI.notIn, fun h => by simp [after] at h⟩
    · cases hs
  | cb =>
    simp only [step] at hs; split at hs
    · cases hs; exact ⟨hI.notIn, fun h => by simp [after] at h⟩
    · cases hs
  | sendEos =>
    simp only [step] at hs; split at hs
    · cases hs; exact ⟨hI.notIn, fun h => by simp [after] at h⟩
    · cases hs
  | clear =>
    simp only [step] at hs; split at hs
    · cases hs; exact ⟨hI.notIn, fun h => by simp [after] at h⟩
    · cases hs

theorem reach_tinv {s : Sys} (h : Reach s) : TInv s := by
  induction h with
  | init => exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | step _ hs ih => exact tinv_step ih hs

theorem step_not_streaming {s s' : Sys} {e : Ev} (hs : step s e = some s') (hph : s.ph ≠ .streaming) :
    s'.ph ≠ .streaming := by
  cases e <;> simp only [step] at hs <;> (repeat' first | (split at hs) | (cases hs)) <;>
    simp_all [setSt]

/-- The weight of one stream changes, and drops. -/
theorem msum_setSt_lt {s : Sys} {i : Nat} {st : St} (hi : i < s.nStreams) (hlt : wst st < wst (s.streams i)) :
    msum (fun j => wst ((s.setSt i st).streams j)) s.nStreams < msum (fun j => wst (s.streams j)) s.nStreams := by
  refine msum_lt _ (fun j _ => ?_) i hi (by simpa [setSt_streams] using hlt)
  simp only [setSt_streams]; split
  · rename_i hji; subst hji; exact Nat.le_of_lt hlt
  · exact Nat.le_refl _

theorem step_decreases {s s' : Sys} {e : Ev} (hI : TInv s) (hph : s.ph ≠ .streaming) (hs : step s e = some s') :
    LexR (measure s') (measure s) := by
  cases e with
  | relay k t =>
    simp only [step] at hs; split at hs
    · rename_i hc; exact absurd hc.1 hph
    · cases hs
  | eosIn =>
    simp only [step] at hs; split at hs
    · rename_i hc; exact absurd hc hph
    · cases hs
  | queue i =>
    simp only [step] at hs; split at hs
    · rename_i hc; exact absurd hc.1 hph
    · cases hs
  | begin i =>
    simp only [step] at hs; split at hs
    · rename_i hc
      obtain ⟨hi, hin0, _, hsel⟩ := hc
      have hold := hI.notIn i hi hin0
      have hqueued : i ≠ 0 → (s.streams i).queued = true := fun h0 => by
        rcases hsel with h | h
        · exact absurd h.1 h0
        · exact h.2
      split at hs
      · rename_i hov; cases hs
        have hi0 : i ≠ 0 := by
          rintro rfl
          rcases hsel with ⟨_, hd, _⟩ | ⟨h, _⟩
          · have := hI.cl (by simp [hd, after]); simp [over, hd, this] at hov
          · exact h rfl
        refine lex_mk (Nat.le_refl _) (Or.inr (Or.inl (msum_setSt_lt hi ?_)))
        simp [wst, hold.1, hold.2, hqueued hi0, hin0]
      · rename_i hov; cases hs
        have hdle : ∀ k, k < s.nSlots → dval (s.passSlots k) ≤ dval (s.slots k) := fun k _ => by
          simp only [passSlots]; split
          · simp [dval]
          · exact Nat.le_refl _
        by_cases hv : s.anyVis = true
        · simp only [anyVis, List.any_eq_true, List.mem_range] at hv
          obtain ⟨k, hk, hvk⟩ := hv
          have hd : msum (fun k => dval (s.passSlots k)) s.nSlots < msum (fun k => dval (s.slots k)) s.nSlots := by
            refine msum_lt _ hdle k hk ?_
            simp only [passSlots, hk, hvk, and_self, ite_true]
            simp only [vis, Bool.and_eq_true, Bool.not_eq_true'] at hvk
            simp [dval, hvk.1.1, hvk.1.2]
          exact lex_mk (Nat.le_of_lt hd) (Or.inl hd)
        · have hnv := anyVis_false (by simpa using hv)
          have hi0 : i ≠ 0 := by
            rintro rfl; rcases hsel with ⟨_, _, h⟩ | ⟨h, _⟩
            · exact hv h
            · exact h rfl
          simp only [measure, setSt, passSlots_novis hnv, passBatch_novis hnv]
          refine lex_mk (Nat.le_refl _) (Or.inr (Or.inl (msum_setSt_lt hi ?_)))
          simp [wst, hold.1, hold.2, hqueued hi0, hin0]
    · cases hs
  | act i =>
    simp only [step] at hs; split at hs
    · rename_i kb t o rest hb; split at hs
      · rename_i hc; cases hs
        obtain ⟨hi, hin, hcur⟩ := hc
        have hdle : ∀ k, k < s.nSlots → dval (upd s.slots kb (if o = .consume then ({} : Slot)
            else { s.slots kb with picked := false, fresh := 0 }) k) ≤ dval (s.slots k) := fun k _ => by
          simp only [upd]; split
          · rename_i hkk; subst hkk; split
            · simp [dval]
            · simp [dval]
          · exact Nat.le_refl _
        refine lex_mk (msum_le _ hdle) ?_
        rcases Nat.lt_or_eq_of_le (msum_le _ hdle) with h | h
        · exact Or.inl h
        · refine Or.inr (Or.inl (msum_setSt_lt hi ?_))
          simp only [wst, hb, hcur, List.length_cons]; simp; omega
      · cases hs
    · cases hs
  | out i =>
    simp only [step] at hs; split at hs
    · rename_i t hcur; split at hs
      · rename_i hi; cases hs
        refine lex_mk (Nat.le_refl _) (Or.inr (Or.inl (msum_setSt_lt hi ?_)))
        simp [wst, hcur]
      · cases hs
    · cases hs
  | fin i =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      refine lex_mk (Nat.le_refl _) (Or.inr (Or.inl (msum_setSt_lt hc.1 ?_)))
      simp [wst, hc.2.1]
    · cases hs
  | exitDrain =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs; exact lex_mk (Nat.le_refl _) (Or.inr (Or.inr ⟨rfl, by simp [rank, hc.1]⟩))
    · cases hs
  | lockW =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs; exact lex_mk (Nat.le_refl _) (Or.inr (Or.inr ⟨rfl, by simp [rank, hc.1]⟩))
    · cases hs
  | cb =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs; exact lex_mk (Nat.le_refl _) (Or.inr (Or.inr ⟨rfl, by simp [rank, hc]⟩))
    · cases hs
  | sendEos =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs; exact lex_mk (Nat.le_refl _) (Or.inr (Or.inr ⟨rfl, by simp [rank, hc]⟩))
    · cases hs
  | clear =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      have h0 : msum (fun _ => dval ({} : Slot)) s.nSlots ≤ msum (fun k => dval (s.slots k)) s.nSlots :=
        msum_le _ fun _ _ => by simp [dval]
      refine lex_mk h0 ?_
      rcases Nat.lt_or_eq_of_le h0 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨rfl, by simp [rank, hc]⟩)
    · cases hs

theorem no_desc {α : Type} {r : α → α → Prop} (wf : WellFounded r) (g : Nat → α)
    (h : ∀ n, r (g (n + 1)) (g n)) : False := by
  have : ∀ x, ∀ n, g n ≠ x := fun x =>
    wf.induction x (C := fun x => ∀ n, g n ≠ x) (fun x ih n hn => ih (g (n + 1)) (hn ▸ h n) (n + 1) rfl)
  exact this (g 0) 0 rfl

/-- **The end-of-stream drain terminates**, at the stack tip and with the fix, for any
policy and any number of streams: from any reachable state after the end of stream
there is no infinite sequence of steps. -/
theorem drain_terminates {s : Sys} (h : Reach s) (hph : s.ph ≠ .streaming) :
    ¬ ∃ f : Nat → Sys, f 0 = s ∧ ∀ n, ∃ e, step (f n) e = some (f (n + 1)) := by
  rintro ⟨f, h0, hf⟩
  have hr : ∀ n, Reach (f n) ∧ (f n).ph ≠ .streaming := by
    intro n; induction n with
    | zero => rw [h0]; exact ⟨h, hph⟩
    | succ n ih =>
      obtain ⟨e, he⟩ := hf n
      exact ⟨.step ih.1 he, step_not_streaming he ih.2⟩
  refine no_desc lexR_wf (fun n => measure (f n)) (fun n => ?_)
  obtain ⟨e, he⟩ := hf n
  exact step_decreases (reach_tinv (hr n).1) (hr n).2 he

end DPL.EosR
