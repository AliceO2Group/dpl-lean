import DplLean.Step

/-!
# Invariants of one data processor

* `InvIn`: the oldest possible input is at most the oldest possible timeslice of
  every channel which can still send — and so it never decreases
  (`pstep_oldestIn_mono`).
* `InvM`: for a processor which is not reentrant, every action picked and not
  yet completed refers to a slot which is valid, still holds the timeslice and
  generation it was picked with, and is marked picked; every picked slot has
  such an action; slots queued for pruning are invalid; at most one stream
  dispatches (`pstep_InvM`). Consequence: `completeSlot` always finds the slot as
  it was picked (`complete_finds_picked_slot`), so a slot is dispatched at most
  once per association and nothing is run under another timeslice's name.
-/

namespace DPL
open Relayer

/-! ## Channel bookkeeping -/

/-- What only `setOldest` and the end of stream of a channel change. -/
def ChanSame (r r' : Relayer) : Prop :=
  r'.nCh = r.nCh ∧ r'.chanOldest = r.chanOldest ∧ r'.chanDone = r.chanDone ∧ r'.oldestIn = r.oldestIn

theorem ChanSame.trans {a b c : Relayer} (h1 : ChanSame a b) (h2 : ChanSame b c) : ChanSame a c := by
  obtain ⟨a1, a2, a3, a4⟩ := h1; obtain ⟨b1, b2, b3, b4⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩

theorem chanSame_relay {r r' : Relayer} {p i t : Nat} {l : List Log} (h : r.relay p i t = some (r', l)) :
    ChanSame r r' := by
  unfold Relayer.relay at h
  split at h
  · simp at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  · split at h
    · simp at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp at h

theorem chanSame_invalidateOld (r : Relayer) : ChanSame r r.invalidateOld := ⟨rfl, rfl, rfl, rfl⟩
theorem chanSame_prune (r : Relayer) (p : Nat) : ChanSame r (r.prunePending p).1 := ⟨rfl, rfl, rfl, rfl⟩
theorem chanSame_rescan (r : Relayer) : ChanSame r r.rescan := ⟨rfl, rfl, rfl, rfl⟩
theorem chanSame_getReady (r : Relayer) : ChanSame r r.getReady.1 := ⟨rfl, rfl, rfl, rfl⟩
theorem chanSame_clear (r : Relayer) (p : Nat) : ChanSame r (r.clear p).1 := ⟨rfl, rfl, rfl, rfl⟩
theorem chanSame_next (r : Relayer) (o : TS) : ChanSame r ({ r with nextTs := o }.rescan) := ⟨rfl, rfl, rfl, rfl⟩
theorem chanSame_complete (r : Relayer) (k : Nat) (op : Op) : ChanSame r (r.completeSlot k op) := by
  unfold completeSlot; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The oldest possible input is a lower bound of the channels which can still send. -/
def InvIn (r : Relayer) : Prop :=
  ∀ c, c < r.nCh → r.chanDone c = false → r.oldestIn ≤ r.chanOldest c

theorem InvIn.of_chanSame {r r' : Relayer} (h : ChanSame r r') (hi : InvIn r) : InvIn r' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro c hc hd; rw [h4, h2]; rw [h1] at hc; rw [h3] at hd; exact hi c hc hd

theorem setOldest_in (r : Relayer) (c t : Nat) (hc : c < r.nCh) (hok : Device.oldestOk r c t = true)
    (hi : InvIn r) : InvIn (r.setOldest c t) ∧ r.oldestIn ≤ (r.setOldest c t).oldestIn := by
  simp only [Device.oldestOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  let r1 : Relayer := { r with chanOldest := upd r.chanOldest c t }
  have hcs : ChanSame { r1 with oldestIn := r1.recomputeOldest } (r.setOldest c t) := chanSame_invalidateOld _
  obtain ⟨e1, e2, e3, e4⟩ := hcs
  -- the per-channel values only grow
  have hgrow : ∀ x, r.chanOldest x ≤ r1.chanOldest x := by
    intro x; simp only [r1, upd_apply]; split
    · subst_vars; exact hok.2
    · exact Nat.le_refl _
  unfold recomputeOldest at e4
  split at e4
  · rename_i m hm
    have hle := optMin_le hm
    obtain ⟨x, hx, hlx, hfx⟩ := optMin_mem hm
    refine ⟨?_, ?_⟩
    · intro c' hc' hd'
      rw [e4, e2]; rw [e1] at hc'; rw [e3] at hd'
      exact hle c' (List.mem_range.mpr hc') (by simpa using hd')
    · rw [e4, ← hfx]
      exact Nat.le_trans (hi x (List.mem_range.mp hx) (by simpa using hlx)) (hgrow x)
  · rename_i hm
    have hnone := optMin_none hm
    refine ⟨?_, by rw [e4]; exact Nat.le_refl _⟩
    intro c' hc' hd'
    rw [e1] at hc'; rw [e3] at hd'
    have := hnone c' (List.mem_range.mpr hc')
    simp only [r1] at this hd'
    simp [hd'] at this

theorem pstep_oldestIn {p : Nat} {P P' : Proc} (h : PStep p P P') (hi : InvIn P.r) :
    InvIn P'.r ∧ P.r.oldestIn ≤ P'.r.oldestIn := by
  have same : ∀ r', ChanSame P.r r' → InvIn r' ∧ P.r.oldestIn ≤ r'.oldestIn :=
    fun r' hs => ⟨hi.of_chanSame hs, by rw [hs.2.2.2]; exact Nat.le_refl _⟩
  cases h with
  | relay _ _ hr => exact same _ (chanSame_relay hr)
  | oldest hc hok => exact setOldest_in _ _ _ hc hok hi
  | chanEos =>
    refine ⟨?_, Nat.le_refl _⟩
    intro c hc hd
    simp only [upd_apply] at hd
    split at hd
    · simp at hd
    · exact hi c hc hd
  | prune => exact same _ (chanSame_prune _ p)
  | redrop => exact same _ (chanSame_invalidateOld _)
  | rescan => exact same _ (chanSame_rescan _)
  | announce _ _ hr =>
    rcases hr with rfl | rfl
    · exact ⟨hi, Nat.le_refl _⟩
    · exact same _ (chanSame_next _ _)
  | pickNone _ => exact same _ (chanSame_getReady _)
  | pick _ _ _ => exact same _ (chanSame_getReady _)
  | complete _ => exact same _ (chanSame_complete _ _ _)
  | finish _ => exact ⟨hi, Nat.le_refl _⟩
  | skip _ => exact same _ (chanSame_next _ _)
  | eos _ _ _ =>
    exact same _ (((chanSame_getReady _).trans (chanSame_invalidateOld _)).trans
      ((chanSame_prune _ p).trans (chanSame_clear _ p)))

/-- **The oldest possible input of a data processor never decreases**, as long as each
of its channels announces non-decreasing values and sends no data older than what it
announced (the step refuses otherwise; the C++ only logs an error,
`TimesliceIndex::setOldestPossibleInput`: "Received bogus oldest possible timeslice"). -/
theorem pstep_oldestIn_mono {p : Nat} {P P' : Proc} (h : PStep p P P') (hi : InvIn P.r) :
    P.r.oldestIn ≤ P'.r.oldestIn := (pstep_oldestIn h hi).2

/-! ## Picked actions match their slots -/

/-- The invariant of a data processor which is not reentrant. -/
structure InvM (P : Proc) : Prop where
  batch : ∀ st ∈ P.streams, ∀ a ∈ st.batch, a.slot < P.r.nSlots ∧ (P.r.slots a.slot).valid = true ∧
    (P.r.slots a.slot).ts = a.ts ∧ (P.r.slots a.slot).gen = a.gen ∧ (P.r.slots a.slot).picked = true
  picked : ∀ k, (P.r.slots k).picked = true → ∃ st ∈ P.streams, ∃ a ∈ st.batch, a.slot = k
  prune : ∀ k ∈ P.r.pruneOps, (P.r.slots k).valid = false
  single : P.streams.length ≤ 1
  nodup : ∀ st ∈ P.streams, (st.batch.map (·.slot)).Nodup

/-- The part of a slot `InvM` talks about. -/
def Key (s : Slot) : Bool × TS × Nat × Bool := (s.valid, s.ts, s.gen, s.picked)

theorem InvM.of_key {P P' : Proc} (hm : InvM P) (hs : P'.streams = P.streams) (hn : P'.r.nSlots = P.r.nSlots)
    (hk : ∀ k, Key (P'.r.slots k) = Key (P.r.slots k)) (hp : ∀ k ∈ P'.r.pruneOps, k ∈ P.r.pruneOps) : InvM P' := by
  have hk' : ∀ k, (P'.r.slots k).valid = (P.r.slots k).valid ∧ (P'.r.slots k).ts = (P.r.slots k).ts ∧
      (P'.r.slots k).gen = (P.r.slots k).gen ∧ (P'.r.slots k).picked = (P.r.slots k).picked := by
    intro k; have := hk k; simp only [Key, Prod.mk.injEq] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro st hst a ha; rw [hs] at hst
    obtain ⟨h1, h2, h3, h4, h5⟩ := hm.batch st hst a ha
    obtain ⟨k1, k2, k3, k4⟩ := hk' a.slot
    exact ⟨hn ▸ h1, k1 ▸ h2, k2 ▸ h3, k3 ▸ h4, k4 ▸ h5⟩
  · intro k h; rw [hs]; rw [(hk' k).2.2.2] at h; exact hm.picked k h
  · intro k h; rw [(hk' k).1]; exact hm.prune k (hp k h)
  · rw [hs]; exact hm.single
  · rw [hs]; exact hm.nodup

theorem invalid_not_picked {P : Proc} (hm : InvM P) (k : Nat) (h : (P.r.slots k).valid = false) :
    (P.r.slots k).picked = false := by
  cases hp : (P.r.slots k).picked
  · rfl
  · obtain ⟨st, hst, a, ha, rfl⟩ := hm.picked _ hp
    have := (hm.batch st hst a ha).2.1
    rw [h] at this; exact absurd this (by simp)

theorem InvM.invalidateOld {P : Proc} (hm : InvM P) : InvM { P with r := P.r.invalidateOld } := by
  refine ⟨?_, ?_, ?_, hm.single, hm.nodup⟩
  · intro st hst a ha
    obtain ⟨h1, h2, h3, h4, h5⟩ := hm.batch st hst a ha
    have hns : P.r.stale a.slot = false := by simp [stale, h5]
    simp only [Relayer.invalidateOld, hns]
    exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5⟩
  · intro k h
    simp only [Relayer.invalidateOld] at h
    split at h <;> exact hm.picked k h
  · intro k hk
    simp only [Relayer.invalidateOld, List.mem_append, List.mem_filter, List.mem_range] at hk ⊢
    rcases hk with hk | ⟨hkn, hst⟩
    · have := hm.prune k hk
      split <;> simp [this]
    · simp [hkn, hst]

theorem InvM.relay {p : Nat} {P : Proc} {r' : Relayer} {l : List Log} {i t : Nat} (hm : InvM P)
    (h : P.r.relay p i t = some (r', l)) : InvM { P with r := r' } := by
  unfold Relayer.relay at h
  split at h
  · rename_i k hk
    simp at h; obtain ⟨rfl, -⟩ := h
    refine InvM.of_key hm rfl rfl ?_ (fun k h => h)
    intro j; simp only [Key, upd_apply]; split <;> simp_all
  · split at h
    · rename_i _ k hk
      simp at h; obtain ⟨rfl, -⟩ := h
      obtain ⟨hkn, hkv⟩ := findIdx_spec hk
      have hkv : (P.r.slots k).valid = false := by simpa using hkv
      have hkp := invalid_not_picked hm k hkv
      refine ⟨?_, ?_, ?_, hm.single, hm.nodup⟩
      · intro st hst a ha
        obtain ⟨h1, h2, h3, h4, h5⟩ := hm.batch st hst a ha
        have hne : a.slot ≠ k := fun he => by rw [he, hkv] at h2; exact absurd h2 (by simp)
        simp only [upd_ne _ _ hne]
        exact ⟨h1, h2, h3, h4, h5⟩
      · intro j hj
        simp only [upd_apply] at hj
        split at hj
        · simp [hkp] at hj
        · exact hm.picked j hj
      · intro j hj
        simp only [List.mem_filter] at hj
        have hne : j ≠ k := by simpa using hj.2
        simp only [upd_ne _ _ hne]
        exact hm.prune j hj.1
    · simp at h

theorem InvM.complete {P : Proc} {s s' : Nat} {a : Action} {rest : List Action} {cur : Option Action}
    (hm : InvM P) (hf : P.streams.find? (·.id == s) = some ⟨s', a :: rest, cur⟩) :
    InvM { P with r := P.r.completeSlot a.slot a.op,
                  streams := P.streams.map fun st => if st.id = s then ⟨s, rest, some a⟩ else st } := by
  have hmem : (⟨s', a :: rest, cur⟩ : Stream) ∈ P.streams := List.mem_of_find?_eq_some hf
  have hid : s' = s := by simpa using List.find?_some hf
  subst hid
  -- the only stream
  have hone : P.streams = [⟨s', a :: rest, cur⟩] := by
    have hl := hm.single
    match hP : P.streams, hl with
    | [], _ => rw [hP] at hmem; simp at hmem
    | [x], _ => rw [hP] at hmem; simp at hmem; rw [hmem]
    | _ :: _ :: _, hl => simp at hl
  have hnd := hm.nodup _ hmem
  simp only [List.map_cons, List.nodup_cons] at hnd
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := hm.batch _ hmem a (List.mem_cons_self ..)
  have hslots : ∀ j, j ≠ a.slot → (P.r.completeSlot a.slot a.op).slots j = P.r.slots j := by
    intro j hj; unfold completeSlot; split <;> simp [upd_ne _ _ hj]
  have hpick : ((P.r.completeSlot a.slot a.op).slots a.slot).picked = false := by
    unfold completeSlot; split <;> simp
  have hns : (P.r.completeSlot a.slot a.op).nSlots = P.r.nSlots := by
    unfold completeSlot; split <;> rfl
  have hpr : (P.r.completeSlot a.slot a.op).pruneOps = P.r.pruneOps := by
    unfold completeSlot; split <;> rfl
  rw [hone]
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · intro st hst b hb
    simp at hst; subst hst
    have hne : b.slot ≠ a.slot := fun he => hnd.1 (List.mem_map.mpr ⟨b, hb, he⟩)
    rw [hslots _ hne, hns]
    have := hm.batch _ hmem b (List.mem_cons_of_mem _ hb)
    exact this
  · intro k hk
    by_cases hka : k = a.slot
    · subst hka; rw [hpick] at hk; exact absurd hk (by simp)
    · rw [hslots _ hka] at hk
      obtain ⟨st, hst, b, hb, rfl⟩ := hm.picked _ hk
      rw [hone] at hst; simp at hst; subst hst
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hka
      · exact ⟨⟨s', rest, some a⟩, by simp, b, hb, rfl⟩
  · intro k hk; rw [hpr] at hk
    have hv := hm.prune k hk
    by_cases hka : k = a.slot
    · subst hka; rw [ha2] at hv; exact absurd hv (by simp)
    · rw [hslots _ hka]; exact hv
  · intro st hst; simp at hst; subst hst; exact hnd.2

/-- **`InvM` holds for a data processor which is not reentrant.** -/
theorem pstep_InvM {p : Nat} {P P' : Proc} (h : PStep p P P') (hre : P.reentrant = false) (hm : InvM P) :
    InvM P' := by
  cases h with
  | relay _ _ hr => exact hm.relay hr
  | @oldest c t _ _ =>
    let r1 : Relayer := { P.r with chanOldest := upd P.r.chanOldest c t }
    have h1 : InvM { P with r := { r1 with oldestIn := r1.recomputeOldest } } :=
      InvM.of_key hm rfl rfl (fun _ => rfl) (fun _ h => h)
    exact h1.invalidateOld
  | chanEos => exact InvM.of_key hm rfl rfl (fun _ => rfl) (fun _ h => h)
  | prune =>
    refine InvM.of_key hm rfl rfl ?_ (by simp [prunePending])
    intro k; simp only [prunePending]; split <;> rfl
  | redrop => exact hm.invalidateOld
  | rescan => exact InvM.of_key hm rfl rfl (fun _ => rfl) (fun _ h => h)
  | announce _ _ hr =>
    rcases hr with rfl | rfl
    · exact InvM.of_key hm rfl rfl (fun _ => rfl) (fun _ h => h)
    · exact InvM.of_key hm rfl rfl (fun _ => rfl) (fun _ h => h)
  | skip _ => exact InvM.of_key hm rfl rfl (fun _ => rfl) (fun _ h => h)
  | pickNone hnil =>
    obtain ⟨hd, _, _, hp⟩ := getReady_spec P.r
    refine ⟨?_, ?_, fun k hk => by rw [(hd k).1]; exact hm.prune k hk, hm.single, hm.nodup⟩
    · intro st hst a ha
      obtain ⟨h1, h2, h3, h4, h5⟩ := hm.batch st hst a ha
      obtain ⟨d1, d2, d3, _⟩ := hd a.slot
      exact ⟨h1, d1 ▸ h2, d2 ▸ h3, d3 ▸ h4, getReady_picked_mono _ _ h5⟩
    · intro k hk
      rcases hp k hk with hk | ⟨a, ha, _⟩
      · exact hm.picked k hk
      · rw [hnil] at ha; simp at ha
  | @pick s hfree _ _ =>
    rw [hre] at hfree
    have hnil : P.streams = [] := by simpa using hfree
    obtain ⟨_, hnd, hacts, hp⟩ := getReady_spec P.r
    have hnopick : ∀ k, (P.r.slots k).picked = false := by
      intro k; cases hk : (P.r.slots k).picked
      · rfl
      · obtain ⟨st, hst, _⟩ := hm.picked k hk; rw [hnil] at hst; simp at hst
    refine ⟨?_, ?_, fun k hk => by rw [((getReady_spec P.r).1 k).1]; exact hm.prune k hk, by simp [hnil], ?_⟩
    · intro st hst a ha
      rw [hnil] at hst; simp at hst; subst hst
      obtain ⟨h1, h2, h3, h4, h5⟩ := hacts a ha
      obtain ⟨d1, d2, d3, _⟩ := (getReady_spec P.r).1 a.slot
      exact ⟨h1, d1 ▸ h2, d2 ▸ h3.symm, d3 ▸ h4.symm, h5⟩
    · intro k hk
      rcases hp k hk with hk | ⟨a, ha, rfl⟩
      · rw [hnopick] at hk; exact absurd hk (by simp)
      · exact ⟨⟨s, P.r.getReady.2, none⟩, by simp [hnil], a, ha, rfl⟩
    · intro st hst; rw [hnil] at hst; simp at hst; subst hst; exact hnd
  | complete hf => exact hm.complete hf
  | @finish s s' cur hf =>
    have hmem := List.mem_of_find?_eq_some hf
    refine ⟨?_, ?_, hm.prune, ?_, ?_⟩
    · intro st hst a ha; exact hm.batch st (List.mem_filter.mp hst).1 a ha
    · intro k hk
      obtain ⟨st, hst, a, ha, rfl⟩ := hm.picked k hk
      -- the stream which finished has an empty batch, and it is the only one
      have hone : st = ⟨s', [], cur⟩ := by
        have hl := hm.single
        match hP : P.streams, hl with
        | [], _ => rw [hP] at hst; simp at hst
        | [x], _ => rw [hP] at hst hmem; simp at hst hmem; rw [hst, hmem]
        | _ :: _ :: _, hl => simp at hl
      rw [hone] at ha; simp at ha
    · exact Nat.le_trans (List.length_filter_le _ _) hm.single
    · intro st hst; exact hm.nodup st (List.mem_filter.mp hst).1
  | eos _ hnil _ =>
    refine ⟨?_, ?_, ?_, by simp [hnil], ?_⟩
    · intro st hst; rw [hnil] at hst; simp at hst
    · intro k hk; simp [Relayer.clear] at hk
    · intro k hk; simp [Relayer.clear] at hk
    · intro st hst; rw [hnil] at hst; simp at hst

/-- **A slot is completed as it was picked** (processor not reentrant): when a stream
reaches an action, `completeSlot` finds the slot valid, with the action's timeslice
and generation. So nothing is dispatched for a slot which was already consumed or
reused, and a timeslice is consumed at most once per association with a slot. -/
theorem complete_finds_picked_slot {P : Proc} {s s' : Nat} {a : Action} {rest : List Action}
    {cur : Option Action} (hm : InvM P) (hf : P.streams.find? (·.id == s) = some ⟨s', a :: rest, cur⟩) :
    (P.r.slots a.slot).valid = true ∧ (P.r.slots a.slot).ts = a.ts ∧ (P.r.slots a.slot).gen = a.gen := by
  obtain ⟨_, h2, h3, h4, _⟩ := hm.batch _ (List.mem_of_find?_eq_some hf) a (List.mem_cons_self ..)
  exact ⟨h2, h3, h4⟩

end DPL
