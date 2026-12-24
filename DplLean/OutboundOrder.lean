import DplLean.Outbound

/-!
# Ordering of the outbound queue: announcements never overtake the data they describe

`no_overtake` extends `announce_never_overtakes` (Reach.lean, one stream, no queue)
through the outbound queue, with several streams of a reentrant processor and any
number of announcing threads: per channel, an oldest possible announcement `v`
is queued, and so sent (`fifo`), after every data item of a timeslice `< v`.
It needs `Flags.hold` (02b4c4998837) and `Flags.markFirst` (getInputSpan marks the
dispatch before `completeSlot` frees the slot), and that a picked slot is neither dropped
(`Flags.keepPicked`, 8237733a0738) nor handed to a second stream (`Flags.noRepick`, the F1
fix 9e532ddd7915 and the `dispatchMutex` of 61e9fff9e543). The last two come after PR 2:
OutboundPR2.lean has the traces without them. That the scan
in `TimesliceIndex::updateOldestPossibleOutput` reads the slots *before*
`mDispatching` is what makes the two-step read sound: a timeslice moves from its
slot into `mDispatching` (mark, then free), never back.

`ann_monotone`: with `Flags.cas` (683e8ebcb2df) the announced values on a channel
are strictly increasing, whatever the announcing threads and whatever stale
values they hold.

The refutations without each flag are in OutboundFindings.lean.

**In O2 #16376** (MT PR 3, merged as 828b3dec855a..97ae25d428d9) the commits of ktf's stack cited here are:
8237733a0738 → 9e2b6ce72857, 61e9fff9e543 → c00fec70e13d. The patches are the same; the analysis
above stays at the revisions it names.
-/

namespace DPL.Outbound
open Sys

/-- `v` is safe to announce: nothing older can still be relayed, is in a slot, or is
being dispatched. Once safe, always safe (`safe_grows`). -/
def safe (s : Sys) (v : Nat) : Prop :=
  v ≤ s.oldestIn ∧ (∀ k, k < s.nSlots → (s.slots k).valid = true → v ≤ (s.slots k).ts) ∧
  (∀ i, i < s.nStreams → (s.streams i).ph ≠ .idle → v ≤ (s.streams i).ts)

/-- What a step may do to what `safe` looks at: the oldest input grows, a slot is
either kept or (re)filled with nothing older than the oldest input, a stream is
either kept (and keeps its mark) or takes the timeslice of a valid slot. -/
def Grows (s s' : Sys) : Prop :=
  s.oldestIn ≤ s'.oldestIn ∧ s'.nSlots = s.nSlots ∧ s'.nStreams = s.nStreams ∧ s'.f = s.f ∧
  (∀ k, k < s.nSlots → (s'.slots k).valid = true →
    ((s.slots k).valid = true ∧ (s.slots k).ts = (s'.slots k).ts) ∨ s.oldestIn ≤ (s'.slots k).ts) ∧
  (∀ i, i < s.nStreams → (s'.streams i).ph ≠ .idle →
    ((s.streams i).ph ≠ .idle ∧ (s.streams i).ts = (s'.streams i).ts ∧
      ((s.streams i).mark = some (s.streams i).ts → (s'.streams i).mark = some (s'.streams i).ts)) ∨
    (∃ k, k < s.nSlots ∧ (s.slots k).valid = true ∧ (s.slots k).ts = (s'.streams i).ts))

theorem safe_grows {s s' : Sys} {v : Nat} (hg : Grows s s') (h : safe s v) : safe s' v := by
  obtain ⟨hin, hns, hnst, _, hsl, hst⟩ := hg
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.le_trans h1 hin, fun k hk hv => ?_, fun i hi hp => ?_⟩
  · rw [hns] at hk
    rcases hsl k hk hv with ⟨hv0, ht⟩ | ht
    · rw [← ht]; exact h2 k hk hv0
    · exact Nat.le_trans h1 ht
  · rw [hnst] at hi
    rcases hst i hi hp with ⟨hp0, ht, _⟩ | ⟨k, hk, hv, ht⟩
    · rw [← ht]; exact h3 i hi hp0
    · rw [← ht]; exact h2 k hk hv

theorem Grows.push {s : Sys} (it : Item) : Grows s (s.push it) := by
  refine ⟨Nat.le_refl _, rfl, rfl, rfl, fun k _ hv => Or.inl ⟨hv, rfl⟩, fun i _ hp => Or.inl ⟨hp, rfl, id⟩⟩

theorem step_grows {s s' : Sys} {e : Ev} (hs : step s e = some s') : Grows s s' := by
  cases e with
  | relay k t =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      refine ⟨Nat.le_refl _, rfl, rfl, rfl, fun j _ hv => ?_, fun i _ hp => Or.inl ⟨hp, rfl, id⟩⟩
      by_cases hj : j = k
      · subst hj; right; simp [upd]; exact hc.2.2.2
      · left; simp only [upd, hj, ite_false] at hv ⊢; simp_all
    · cases hs
  | upIn v =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      exact ⟨hc, rfl, rfl, rfl, fun k _ hv => Or.inl ⟨hv, rfl⟩, fun i _ hp => Or.inl ⟨hp, rfl, id⟩⟩
    · cases hs
  | drop k =>
    simp only [step] at hs; split at hs
    · cases hs
      refine ⟨Nat.le_refl _, rfl, rfl, rfl, fun j _ hv => ?_, fun i _ hp => Or.inl ⟨hp, rfl, id⟩⟩
      by_cases hj : j = k
      · subst hj; simp [upd] at hv
      · left; simp only [upd, hj, ite_false] at hv ⊢; simp_all
    · cases hs
  | pick i k =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      refine ⟨Nat.le_refl _, rfl, rfl, rfl, fun j _ hv => ?_, fun j _ hp => ?_⟩
      · by_cases hj : j = k
        · subst hj; left; simp only [upd, ite_true] at hv ⊢; simp_all
        · left; simp only [upd, hj, ite_false] at hv ⊢; simp_all
      · by_cases hj : j = i
        · subst hj; right; exact ⟨k, hc.2.1, hc.2.2.2.1, by simp [upd]⟩
        · left; simp only [upd, hj, ite_false] at hp ⊢; simp_all
    · cases hs
  | mark i =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      refine ⟨Nat.le_refl _, rfl, rfl, rfl, fun k _ hv => Or.inl ⟨hv, rfl⟩, fun j _ hp => ?_⟩
      by_cases hj : j = i
      · subst hj; left
        refine ⟨?_, by simp [upd], fun _ => by simp [upd]⟩
        rcases hc.2.2 with h | h <;> simp [h]
      · left; simp only [upd, hj, ite_false] at hp ⊢; simp_all
    · cases hs
  | free i =>
    simp only [step] at hs; split at hs
    · cases hs
      refine ⟨Nat.le_refl _, rfl, rfl, rfl, fun j _ hv => ?_, fun j _ hp => ?_⟩
      · by_cases hj : j = (s.streams i).slot
        · subst hj; simp [upd] at hv
        · left; simp only [upd, hj, ite_false] at hv ⊢; simp_all
      · by_cases hj : j = i
        · subst hj; left; rename_i hc
          rcases hc.2 with h | ⟨h, _⟩ <;> simp [upd, h]
        · left; simp only [upd, hj, ite_false] at hp ⊢; simp_all
    · cases hs
  | out i ch =>
    simp only [step] at hs; split at hs
    · cases hs; exact Grows.push _
    · cases hs
  | fin i =>
    simp only [step] at hs; split at hs
    · cases hs
      refine ⟨Nat.le_refl _, rfl, rfl, rfl, fun k _ hv => Or.inl ⟨hv, rfl⟩, fun j _ hp => ?_⟩
      by_cases hj : j = i
      · subst hj; simp [upd] at hp
      · left; simp only [upd, hj, ite_false] at hp ⊢; simp_all
    · cases hs
  | eos ch => simp only [step] at hs; cases hs; exact Grows.push _
  | drain d =>
    simp only [step] at hs; split at hs
    · cases hs
      exact ⟨Nat.le_refl _, rfl, rfl, rfl, fun k _ hv => Or.inl ⟨hv, rfl⟩, fun i _ hp => Or.inl ⟨hp, rfl, id⟩⟩
    · cases hs
  | ann a ch =>
    simp only [step] at hs; split at hs
    · split at hs
      · cases hs
        exact ⟨Nat.le_refl _, rfl, rfl, rfl, fun k _ hv => Or.inl ⟨hv, rfl⟩, fun i _ hp => Or.inl ⟨hp, rfl, id⟩⟩
      · cases hs
    · cases hs
  | _ =>
    simp only [step] at hs
    (repeat' first | (split at hs) | (cases hs)) <;>
      exact ⟨Nat.le_refl _, rfl, rfl, rfl, fun k _ hv => Or.inl ⟨hv, rfl⟩, fun i _ hp => Or.inl ⟨hp, rfl, id⟩⟩

def annVal : APh → Option Nat
  | .computed v => some v
  | .checked _ v => some v
  | .pushed _ v => some v
  | _ => none

/-- The stream holds a picked slot. -/
def Owns (s : Sys) (i : Nat) : Prop := (s.streams i).ph = .picked ∨ (s.streams i).ph = .marked

/-- What a scanned (not yet completed) announcement `m` knows. -/
def ScanOk (s : Sys) (m : Nat) : Prop :=
  m ≤ s.oldestIn ∧ (∀ k, k < s.nSlots → (s.slots k).valid = true → m ≤ (s.slots k).ts) ∧
  (∀ i, i < s.nStreams → (s.streams i).ph ≠ .idle →
    m ≤ (s.streams i).ts ∨ (s.streams i).mark = some (s.streams i).ts)

def OrdR (a b : Item) : Prop := a.kind = .oldest → b.kind = .data → a.ch = b.ch → a.v ≤ b.v

structure OInv (s : Sys) : Prop where
  log : ∀ it ∈ s.log, it.kind = .oldest → safe s it.v
  ann : ∀ a v, annVal (s.anns a) = some v → safe s v
  scan : ∀ a m, s.anns a = .scanned m → ScanOk s m
  own : ∀ i, i < s.nStreams → Owns s i → (s.streams i).slot < s.nSlots ∧
    (s.slots (s.streams i).slot).valid = true ∧ (s.slots (s.streams i).slot).picked = true ∧
    (s.slots (s.streams i).slot).ts = (s.streams i).ts
  uniq : ∀ i j, i < s.nStreams → j < s.nStreams → Owns s i → Owns s j →
    (s.streams i).slot = (s.streams j).slot → i = j
  mkd : ∀ i, i < s.nStreams → ((s.streams i).ph = .marked ∨ (s.streams i).ph = .freed) →
    (s.streams i).mark = some (s.streams i).ts
  ord : s.log.Pairwise OrdR

theorem scanOk_grows {s s' : Sys} {m : Nat} (hg : Grows s s') (h : ScanOk s m) : ScanOk s' m := by
  obtain ⟨hin, hns, hnst, _, hsl, hst⟩ := hg
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.le_trans h1 hin, fun k hk hv => ?_, fun i hi hp => ?_⟩
  · rw [hns] at hk
    rcases hsl k hk hv with ⟨hv0, ht⟩ | ht
    · rw [← ht]; exact h2 k hk hv0
    · exact Nat.le_trans h1 ht
  · rw [hnst] at hi
    rcases hst i hi hp with ⟨hp0, ht, hmk⟩ | ⟨k, hk, hv, ht⟩
    · rcases h3 i hi hp0 with h | h
      · left; rw [← ht]; exact h
      · right; exact hmk h
    · left; rw [← ht]; exact h2 k hk hv

theorem Init.oinv {s : Sys} (h : Init s) : OInv s := by
  obtain ⟨hsl, hst, han, _, _, _, hl⟩ := h
  refine ⟨by simp [hl], fun a v hv => by simp [han a, annVal] at hv, fun a m hm => by simp [han a] at hm,
    fun i _ ho => ?_, fun i _ _ _ ho => ?_, fun i _ hp => ?_, by simp [hl]⟩
  · rcases ho with h | h <;> simp [(hst i).1] at h
  · rcases ho with h | h <;> simp [(hst i).1] at h
  · rcases hp with h | h <;> simp [(hst i).1] at h

theorem pairwise_snoc {l : List Item} {x : Item} (h : l.Pairwise OrdR) (hx : ∀ a ∈ l, OrdR a x) :
    (l ++ [x]).Pairwise OrdR :=
  List.pairwise_append.mpr ⟨h, List.pairwise_singleton _ _, fun a ha b hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact hx a ha⟩

/-- `OInv` is preserved: the inductive step of `no_overtake`. -/
theorem oinv_step {s s' : Sys} {e : Ev} (hmf : s.f.markFirst = true) (hh : s.f.hold = true)
    (hkp : s.f.keepPicked = true) (hnr : s.f.noRepick = true) (hI : OInv s) (hs : step s e = some s') : OInv s' := by
  have hg := step_grows hs
  -- the parts which only need `Grows`
  have hlog : ∀ it ∈ s.log, it.kind = .oldest → safe s' it.v := fun it h k => safe_grows hg (hI.log it h k)
  cases e with
  | relay k t =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      refine ⟨hlog, fun a v h => safe_grows hg (hI.ann a v h), fun a m h => scanOk_grows hg (hI.scan a m h),
        fun i hi ho => ?_, fun i j hi hj hoi hoj => hI.uniq i j hi hj hoi hoj, hI.mkd, hI.ord⟩
      obtain ⟨h1, h2, h3, h4⟩ := hI.own i hi ho
      have hne : (s.streams i).slot ≠ k := fun he => by rw [he] at h2; simp [hc.2.1] at h2
      simp only [upd, hne, ite_false]; exact ⟨h1, h2, h3, h4⟩
    · cases hs
  | upIn v =>
    simp only [step] at hs; split at hs
    · cases hs
      exact ⟨hlog, fun a v h => safe_grows hg (hI.ann a v h), fun a m h => scanOk_grows hg (hI.scan a m h),
        hI.own, hI.uniq, hI.mkd, hI.ord⟩
    · cases hs
  | drop k =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      refine ⟨hlog, fun a v h => safe_grows hg (hI.ann a v h), fun a m h => scanOk_grows hg (hI.scan a m h),
        fun i hi ho => ?_, hI.uniq, hI.mkd, hI.ord⟩
      obtain ⟨h1, h2, h3, h4⟩ := hI.own i hi ho
      have hnp : (s.slots k).picked = false := by
        rcases hc.2.2.1 with h | h
        · exact h
        · rw [hkp] at h; cases h
      have hne : (s.streams i).slot ≠ k := fun he => by rw [he] at h3; simp [hnp] at h3
      simp only [upd, hne, ite_false]; exact ⟨h1, h2, h3, h4⟩
    · cases hs
  | pick i k =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      obtain ⟨hi, hk, hidle, hv, hnp⟩ := hc
      replace hnp : (s.slots k).picked = false := by
        rcases hnp with h | h
        · exact h
        · rw [hnr] at h; cases h
      have hne : ∀ j, j < s.nStreams → Owns s j → (s.streams j).slot ≠ k := fun j hj ho he => by
        have := (hI.own j hj ho).2.2.1; rw [he] at this; simp [hnp] at this
      have hni : ¬ Owns s i := fun h => by rcases h with h | h <;> simp [hidle] at h
      refine ⟨hlog, fun a v h => safe_grows hg (hI.ann a v h), fun a m h => scanOk_grows hg (hI.scan a m h),
        fun j hj ho => ?_, fun j l hj hl hoj hol he => ?_, fun j hj hp => ?_, hI.ord⟩
      · by_cases hji : j = i
        · subst hji; simp [upd]; exact ⟨hk, hv⟩
        · have ho' : Owns s j := by simpa [Owns, upd, hji] using ho
          obtain ⟨h1, h2, h3, h4⟩ := hI.own j hj ho'
          simp only [upd, hji, ite_false, hne j hj ho', ite_false]; exact ⟨h1, h2, h3, h4⟩
      · by_cases hji : j = i <;> by_cases hli : l = i
        · rw [hji, hli]
        · subst hji
          have ho' : Owns s l := by simpa [Owns, upd, hli] using hol
          simp [upd, hli] at he; exact absurd he.symm (hne l hl ho')
        · subst hli
          have ho' : Owns s j := by simpa [Owns, upd, hji] using hoj
          simp [upd, hji] at he; exact absurd he (hne j hj ho')
        · have hoj' : Owns s j := by simpa [Owns, upd, hji] using hoj
          have hol' : Owns s l := by simpa [Owns, upd, hli] using hol
          simp only [upd, hji, hli, ite_false] at he
          exact hI.uniq j l hj hl hoj' hol' he
      · by_cases hji : j = i
        · subst hji; simp [upd] at hp
        · simp only [upd, hji, ite_false] at hp ⊢; exact hI.mkd j hj hp
    · cases hs
  | mark i =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      obtain ⟨hi, hnone, hph⟩ := hc
      have hpick : (s.streams i).ph = .picked := by
        rcases hph with h | h
        · exact h
        · have := hI.mkd i hi (Or.inr h); rw [hnone] at this; cases this
      refine ⟨hlog, fun a v h => safe_grows hg (hI.ann a v h), fun a m h => scanOk_grows hg (hI.scan a m h),
        fun j hj ho => ?_, fun j l hj hl hoj hol he => ?_, fun j hj hp => ?_, hI.ord⟩
      · by_cases hji : j = i
        · subst hji; simpa [upd] using hI.own j hj (Or.inl hpick)
        · have ho' : Owns s j := by simpa [Owns, upd, hji] using ho
          simpa [upd, hji] using hI.own j hj ho'
      · have own' : ∀ x, Owns { s with streams := upd s.streams i (markSt (s.streams i)) } x → Owns s x := by
          intro x hx
          by_cases hxi : x = i
          · subst hxi; exact Or.inl hpick
          · simpa [Owns, upd, hxi] using hx
        have hslot : ∀ x, (upd s.streams i (markSt (s.streams i)) x).slot = (s.streams x).slot := by
          intro x; by_cases hxi : x = i
          · subst hxi; simp [upd, markSt]
          · simp [upd, hxi]
        rw [hslot, hslot] at he
        exact hI.uniq j l hj hl (own' j hoj) (own' l hol) he
      · by_cases hji : j = i
        · subst hji; simp [upd]
        · simp only [upd, hji, ite_false] at hp ⊢; exact hI.mkd j hj hp
    · cases hs
  | free i =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      obtain ⟨hi, hph⟩ := hc
      have hmarked : (s.streams i).ph = .marked := by
        rcases hph with h | ⟨_, h⟩
        · exact h
        · rw [hmf] at h; cases h
      have hoi : Owns s i := Or.inr hmarked
      refine ⟨hlog, fun a v h => safe_grows hg (hI.ann a v h), fun a m h => scanOk_grows hg (hI.scan a m h),
        fun j hj ho => ?_, fun j l hj hl hoj hol he => ?_, fun j hj hp => ?_, hI.ord⟩
      · by_cases hji : j = i
        · subst hji; simp [Owns, upd] at ho
        · have ho' : Owns s j := by simpa [Owns, upd, hji] using ho
          have hne : (s.streams j).slot ≠ (s.streams i).slot := fun he => hji (hI.uniq j i hj hi ho' hoi he)
          obtain ⟨h1, h2, h3, h4⟩ := hI.own j hj ho'
          simp only [upd, hji, ite_false, hne]; exact ⟨h1, h2, h3, h4⟩
      · by_cases hji : j = i
        · subst hji; simp [Owns, upd] at hoj
        · by_cases hli : l = i
          · subst hli; simp [Owns, upd] at hol
          · have hoj' : Owns s j := by simpa [Owns, upd, hji] using hoj
            have hol' : Owns s l := by simpa [Owns, upd, hli] using hol
            simp only [upd, hji, hli, ite_false] at he
            exact hI.uniq j l hj hl hoj' hol' he
      · by_cases hji : j = i
        · subst hji; simpa [upd] using hI.mkd j hj (Or.inl hmarked)
        · simp only [upd, hji, ite_false] at hp ⊢; exact hI.mkd j hj hp
    · cases hs
  | out i ch =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      obtain ⟨hi, hph, _⟩ := hc
      refine ⟨fun it h k => ?_, fun a v h => safe_grows hg (hI.ann a v h), fun a m h => scanOk_grows hg (hI.scan a m h),
        hI.own, hI.uniq, hI.mkd, ?_⟩
      · simp only [Sys.push, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact hlog it h k
        · simp at k
      · refine pairwise_snoc hI.ord (fun a ha hk _ _ => ?_)
        exact (hI.log a ha hk).2.2 i hi (by rw [hph]; simp)
    · cases hs
  | fin i =>
    simp only [step] at hs; split at hs
    · cases hs
      refine ⟨hlog, fun a v h => safe_grows hg (hI.ann a v h), fun a m h => scanOk_grows hg (hI.scan a m h),
        fun j hj ho => ?_, fun j l hj hl hoj hol he => ?_, fun j hj hp => ?_, hI.ord⟩
      · by_cases hji : j = i
        · subst hji; simp [Owns, upd] at ho
        · have ho' : Owns s j := by simpa [Owns, upd, hji] using ho
          simpa [upd, hji] using hI.own j hj ho'
      · by_cases hji : j = i
        · subst hji; simp [Owns, upd] at hoj
        · by_cases hli : l = i
          · subst hli; simp [Owns, upd] at hol
          · have hoj' : Owns s j := by simpa [Owns, upd, hji] using hoj
            have hol' : Owns s l := by simpa [Owns, upd, hli] using hol
            simp only [upd, hji, hli, ite_false] at he
            exact hI.uniq j l hj hl hoj' hol' he
      · by_cases hji : j = i
        · subst hji; simp [upd] at hp
        · simp only [upd, hji, ite_false] at hp ⊢; exact hI.mkd j hj hp
    · cases hs
  | scan a =>
    simp only [step] at hs; split at hs
    · rename_i hc; cases hs
      refine ⟨hlog, fun b v h => ?_, fun b m h => ?_, hI.own, hI.uniq, hI.mkd, hI.ord⟩
      · by_cases hb : b = a
        · subst hb; simp [upd, annVal] at h
        · simp only [upd, hb, ite_false] at h; exact safe_grows hg (hI.ann b v h)
      · by_cases hb : b = a
        · subst hb; simp only [upd, ite_true, APh.scanned.injEq] at h; subst h
          refine ⟨fmin_le_init _ _ _, fun k hk hv => fmin_le _ _ _ k _ hk (by simp only [slotTs] at hv ⊢; simp [hv]),
            fun i hi hp => ?_⟩
          by_cases ho : Owns s i
          · obtain ⟨h1, h2, _, h4⟩ := hI.own i hi ho
            left; rw [← h4]; exact fmin_le _ _ _ _ _ h1 (by simp [slotTs, h2])
          · right; apply hI.mkd i hi
            cases hph : (s.streams i).ph <;> simp_all [Owns]
        · simp only [upd, hb, ite_false] at h; exact scanOk_grows hg (hI.scan b m h)
    · cases hs
  | readD a =>
    simp only [step] at hs; split at hs
    · rename_i m hm; cases hs
      refine ⟨hlog, fun b v h => ?_, fun b m' h => ?_, hI.own, hI.uniq, hI.mkd, hI.ord⟩
      · by_cases hb : b = a
        · subst hb; simp only [upd, ite_true, annVal, Option.some.injEq, hh, ite_true] at h; subst h
          obtain ⟨h1, h2, h3⟩ := hI.scan b m hm
          have hle := fmin_le_init (fun i => (s.streams i).mark) s.nStreams m
          refine ⟨Nat.le_trans hle h1, fun k hk hv => Nat.le_trans hle (h2 k hk hv), fun i hi hp => ?_⟩
          rcases h3 i hi hp with h | h
          · exact Nat.le_trans hle h
          · exact fmin_le _ _ _ i _ hi h
        · simp only [upd, hb, ite_false] at h; exact hI.ann b v h
      · by_cases hb : b = a
        · subst hb; simp [upd] at h
        · simp only [upd, hb, ite_false] at h; exact hI.scan b m' h
    · cases hs
  | ann a ch =>
    simp only [step] at hs; split at hs
    · rename_i v hv; split at hs
      · cases hs
        have hsafe : safe s v := hI.ann a v (by simp [hv, annVal])
        refine ⟨fun it h k => ?_, fun b w h => ?_, fun b m h => ?_, hI.own, hI.uniq, hI.mkd, ?_⟩
        · simp only [Sys.push, List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl
          · exact hlog it h k
          · exact safe_grows hg hsafe
        · exact safe_grows hg (hI.ann b w h)
        · exact scanOk_grows hg (hI.scan b m h)
        · exact pairwise_snoc hI.ord (fun _ _ _ hk => by simp at hk)
      · cases hs
    · cases hs
  | check a ch =>
    simp only [step] at hs; split at hs
    · rename_i v hv; split at hs
      · cases hs
        refine ⟨hlog, fun b w h => ?_, fun b m h => ?_, hI.own, hI.uniq, hI.mkd, hI.ord⟩
        · by_cases hb : b = a
          · subst hb; simp only [upd, ite_true, annVal, Option.some.injEq] at h; subst h
            exact hI.ann b _ (by simp [hv, annVal])
          · simp only [upd, hb, ite_false] at h; exact hI.ann b w h
        · by_cases hb : b = a
          · subst hb; simp [upd] at h
          · simp only [upd, hb, ite_false] at h; exact hI.scan b m h
      · cases hs
    · cases hs
  | pushA a =>
    simp only [step] at hs; split at hs
    · rename_i ch v hv; cases hs
      have hsafe : safe s v := hI.ann a v (by simp [hv, annVal])
      refine ⟨fun it h k => ?_, fun b w h => ?_, fun b m h => ?_, hI.own, hI.uniq, hI.mkd, ?_⟩
      · simp only [Sys.push, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact hlog it h k
        · exact safe_grows hg hsafe
      · by_cases hb : b = a
        · subst hb; simp only [upd, ite_true, annVal, Option.some.injEq] at h; subst h
          exact safe_grows hg hsafe
        · simp only [upd, hb, ite_false] at h; exact safe_grows hg (hI.ann b w h)
      · by_cases hb : b = a
        · subst hb; simp [upd] at h
        · simp only [upd, hb, ite_false] at h; exact scanOk_grows hg (hI.scan b m h)
      · exact pairwise_snoc hI.ord (fun _ _ _ hk => by simp at hk)
    · cases hs
  | setA a =>
    simp only [step] at hs; split at hs
    · rename_i ch v hv; cases hs
      refine ⟨hlog, fun b w h => ?_, fun b m h => ?_, hI.own, hI.uniq, hI.mkd, hI.ord⟩
      · by_cases hb : b = a
        · subst hb; simp only [upd, ite_true, annVal, Option.some.injEq] at h; subst h
          exact hI.ann b _ (by simp [hv, annVal])
        · simp only [upd, hb, ite_false] at h; exact hI.ann b w h
      · by_cases hb : b = a
        · subst hb; simp [upd] at h
        · simp only [upd, hb, ite_false] at h; exact hI.scan b m h
    · cases hs
  | done a =>
    simp only [step] at hs; split at hs
    · cases hs
      refine ⟨hlog, fun b w h => ?_, fun b m h => ?_, hI.own, hI.uniq, hI.mkd, hI.ord⟩
      · by_cases hb : b = a
        · subst hb; simp [upd, annVal] at h
        · simp only [upd, hb, ite_false] at h; exact hI.ann b w h
      · by_cases hb : b = a
        · subst hb; simp [upd] at h
        · simp only [upd, hb, ite_false] at h; exact hI.scan b m h
    · cases hs
  | eos ch =>
    simp only [step] at hs; cases hs
    refine ⟨fun it h k => ?_, fun a v h => safe_grows hg (hI.ann a v h), fun a m h => scanOk_grows hg (hI.scan a m h),
      hI.own, hI.uniq, hI.mkd, pairwise_snoc hI.ord (fun _ _ _ hk => by simp at hk)⟩
    simp only [Sys.push, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact hlog it h k
    · simp at k
  | drain d =>
    simp only [step] at hs; split at hs
    · cases hs
      exact ⟨hlog, fun a v h => safe_grows hg (hI.ann a v h), fun a m h => scanOk_grows hg (hI.scan a m h),
        hI.own, hI.uniq, hI.mkd, hI.ord⟩
    · cases hs


/-- The flags never change. -/
theorem step_f {s s' : Sys} {e : Ev} (hs : step s e = some s') : s'.f = s.f := (step_grows hs).2.2.2.1

/-- All reachable states with `f` fixed satisfy `OInv`. -/
theorem reach_oinv {s : Sys} (h : Reach s) (hmf : s.f.markFirst = true) (hh : s.f.hold = true)
    (hkp : s.f.keepPicked = true) (hnr : s.f.noRepick = true) : OInv s := by
  induction h with
  | init hi => exact Init.oinv hi
  | step _ hs ih =>
    have hf := step_f hs
    rw [hf] at hmf hh hkp hnr
    exact oinv_step hmf hh hkp hnr (ih hmf hh hkp hnr) hs

/-- **No announcement overtakes the data it describes** (02b4c4998837 with the mark
before `completeSlot`): per channel, a data item queued after an oldest possible
announcement `v` has timeslice `≥ v`. With `fifo`, the same holds for what went out
on the channel, in the order it went out. -/
theorem no_overtake {s : Sys} (h : Reach s) (hmf : s.f.markFirst = true) (hh : s.f.hold = true)
    (hkp : s.f.keepPicked = true) (hnr : s.f.noRepick = true) :
    s.log.Pairwise OrdR := (reach_oinv h hmf hh hkp hnr).ord

theorem no_overtake_sent {s : Sys} (h : Reach s) (hmf : s.f.markFirst = true) (hh : s.f.hold = true)
    (hkp : s.f.keepPicked = true) (hnr : s.f.noRepick = true) :
    (s.sent.map Prod.snd).Pairwise OrdR := by
  have := no_overtake h hmf hh hkp hnr
  rw [← fifo h] at this
  exact (List.pairwise_append.mp this).1

/-- **"Do not announce a timeslice past one whose outputs are still to come"**
(02b4c4998837), as the property it enforces: every oldest possible value ever queued
is at most the timeslice of every dispatch still in flight (picked, marked, or freed
with outputs still to queue), of every valid slot, and of the oldest possible input.
So no data a stream has yet to queue can be older than an announcement already queued. -/
theorem announced_le_pending {s : Sys} (h : Reach s) (hmf : s.f.markFirst = true) (hh : s.f.hold = true)
    (hkp : s.f.keepPicked = true) (hnr : s.f.noRepick = true) :
    ∀ it ∈ s.log, it.kind = .oldest →
      (∀ i, i < s.nStreams → (s.streams i).ph ≠ .idle → it.v ≤ (s.streams i).ts) ∧
      (∀ k, k < s.nSlots → (s.slots k).valid = true → it.v ≤ (s.slots k).ts) ∧ it.v ≤ s.oldestIn :=
  fun it hit hk => let h := (reach_oinv h hmf hh hkp hnr).log it hit hk; ⟨h.2.2, h.2.1, h.1⟩

/-- Index form: if the `i`-th item sent is an announcement of `v` on channel `ch` and the
`j`-th a data item of timeslice `t < v` on the same channel, then `j < i`. -/
theorem no_overtake_idx {s : Sys} (h : Reach s) (hmf : s.f.markFirst = true) (hh : s.f.hold = true)
    (hkp : s.f.keepPicked = true) (hnr : s.f.noRepick = true)
    (i j : Nat) (a b : Item) (hi : (s.sent.map Prod.snd)[i]? = some a) (hj : (s.sent.map Prod.snd)[j]? = some b)
    (ha : a.kind = .oldest) (hb : b.kind = .data) (hch : a.ch = b.ch) (hlt : b.v < a.v) : j < i := by
  have hp := no_overtake_sent h hmf hh hkp hnr
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_trichotomy j i with hji | rfl | hji
  · exact hji
  · rw [hi] at hj; cases hj; rw [ha] at hb; cases hb
  · obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
    exact absurd (hp i j hil hjl hji ha hb hch) (Nat.not_le.mpr hlt)

/-- **The end of stream goes out behind everything queued before it** (970ff54cdb0d): the
`i`-th item sent is the `i`-th item pushed, so when the end of stream pushed at position
`j` has gone out, every item pushed before it went out before it. (That nothing is
pushed after it is a property of the end-of-stream protocol, EosReentrant.lean.) -/
theorem sent_in_push_order {s : Sys} (h : Reach s) (i : Nat) (hi : i < s.sent.length) :
    (s.sent.map Prod.snd)[i]? = s.log[i]? := by
  rw [← fifo h, List.getElem?_append_left (by simpa using hi)]

/-! ## Monotone announcements per channel (683e8ebcb2df) -/

def MonoR (a b : Item) : Prop := a.kind = .oldest → b.kind = .oldest → a.ch = b.ch → a.v < b.v

structure MInv (s : Sys) : Prop where
  le : ∀ it ∈ s.log, it.kind = .oldest → it.v ≤ s.lastSent it.ch
  mono : s.log.Pairwise MonoR
  nochk : ∀ a ch v, s.anns a ≠ .checked ch v ∧ s.anns a ≠ .pushed ch v

theorem minv_upd_anns {s : Sys} (hI : MInv s) (a : Nat) (x : APh)
    (hx : ∀ ch v, x ≠ .checked ch v ∧ x ≠ .pushed ch v) : MInv { s with anns := upd s.anns a x } :=
  ⟨hI.le, hI.mono, fun b ch v => by
    by_cases hb : b = a
    · subst hb; simp only [upd, ite_true]; exact hx ch v
    · simp only [upd, hb, ite_false]; exact hI.nochk b ch v⟩

theorem minv_push {s : Sys} (hI : MInv s) (x : Item) (hx : x.kind ≠ .oldest) : MInv (s.push x) :=
  ⟨fun it hit hk => by
      rcases List.mem_append.mp hit with h | h
      · exact hI.le it h hk
      · simp only [List.mem_singleton] at h; subst h; exact absurd hk hx,
   List.pairwise_append.mpr ⟨hI.mono, List.pairwise_singleton _ _, fun a _ b hb => by
      simp only [List.mem_singleton] at hb; subst hb; intro _ hk; exact absurd hk hx⟩,
   hI.nochk⟩

theorem step_mono {s s' : Sys} {e : Ev} (hcas : s.f.cas = true) (hI : MInv s)
    (hs : step s e = some s') : MInv s' := by
  cases e with
  | out i ch =>
    simp only [step] at hs; split at hs
    · cases hs; exact minv_push hI _ (by simp)
    · cases hs
  | eos ch => simp only [step] at hs; cases hs; exact minv_push hI _ (by simp)
  | scan a =>
    simp only [step] at hs; split at hs
    · cases hs; exact minv_upd_anns hI a _ (fun _ _ => by simp)
    · cases hs
  | readD a =>
    simp only [step] at hs; split at hs
    · cases hs; exact minv_upd_anns hI a _ (fun _ _ => by simp)
    · cases hs
  | done a =>
    simp only [step] at hs; split at hs
    · cases hs; exact minv_upd_anns hI a _ (fun _ _ => by simp)
    · cases hs
  | check a ch =>
    simp only [step] at hs; split at hs
    · split at hs
      · rename_i hc; rw [hcas] at hc; simp at hc
      · cases hs
    · cases hs
  | pushA a =>
    simp only [step] at hs; split at hs
    · rename_i ch v hv; exact absurd hv (hI.nochk a ch v).1
    · cases hs
  | setA a =>
    simp only [step] at hs; split at hs
    · rename_i ch v hv; exact absurd hv (hI.nochk a ch v).2
    · cases hs
  | ann a ch =>
    simp only [step] at hs; split at hs
    · split at hs
      · rename_i v _ hc; cases hs
        refine ⟨fun it hit hk => ?_, List.pairwise_append.mpr ⟨hI.mono, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩, hI.nochk⟩
        · rcases List.mem_append.mp hit with h | h
          · by_cases hch : it.ch = ch
            · simp only [upd, hch, ite_true]; have := hI.le it h hk; rw [hch] at this; omega
            · simp only [upd, hch, ite_false]; exact hI.le it h hk
          · simp only [List.mem_singleton] at h; subst h; simp [upd]
        · simp only [List.mem_singleton] at hy; subst hy
          intro hk _ hch; have := hI.le x hx hk; simp only at hch; rw [hch] at this; simp only; omega
      · cases hs
    · cases hs
  | _ =>
    simp only [step] at hs
    (repeat' first | (split at hs) | (cases hs)) <;> exact ⟨hI.le, hI.mono, hI.nochk⟩

/-- **The oldest possible values announced on a channel strictly increase** once the
check and the record are one step under the queue lock (683e8ebcb2df), whatever the
announcing threads and the values they hold. -/
theorem ann_monotone {s : Sys} (h : Reach s) (hcas : s.f.cas = true) : s.log.Pairwise MonoR := by
  suffices MInv s from this.mono
  induction h with
  | init hi =>
    obtain ⟨_, _, han, _, _, _, hl⟩ := hi
    exact ⟨by simp [hl], by simp [hl], fun a ch v => by simp [han a]⟩
  | step _ hs ih =>
    have hf := step_f hs; rw [hf] at hcas
    exact step_mono hcas (ih hcas) hs

end DPL.Outbound
