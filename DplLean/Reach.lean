import DplLean.Invariants

/-!
# Reachable states and the main theorems

* `oldestIn_monotone`         — the oldest possible input of a processor never decreases
* `complete_matches`          — (not reentrant) `completeSlot` finds the slot as picked
* `no_dispatch_after_eos`     — after a processor's end of stream nothing is picked or completed
* `announce_never_overtakes`  — (not reentrant) the oldest possible output announced is never
                                past a timeslice picked or being dispatched (9d799681ab46)
* `serial_exclusive`          — members of a serial muxed device never dispatch at once
* `Device.step_proc`          — (Step.lean) a step changes one member only: no stealing
-/

namespace DPL
open Relayer

/-! ## Configuration does not change -/

def Cfg (r r' : Relayer) : Prop :=
  r'.nIn = r.nIn ∧ r'.nSlots = r.nSlots ∧ r'.nCh = r.nCh ∧ r'.chanOf = r.chanOf ∧ r'.policy = r.policy

theorem Cfg.trans {a b c : Relayer} (h1 : Cfg a b) (h2 : Cfg b c) : Cfg a c := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1; obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

theorem cfg_relay {r r' : Relayer} {p i t : Nat} {l : List Log} (h : r.relay p i t = some (r', l)) : Cfg r r' := by
  unfold Relayer.relay at h
  split at h
  · simp at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split at h
    · simp at h; obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp at h

theorem cfg_complete (r : Relayer) (k : Nat) (op : Op) : Cfg r (r.completeSlot k op) := by
  unfold completeSlot; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pstep_cfg {p : Nat} {P P' : Proc} (h : PStep p P P') : Cfg P.r P'.r ∧ P'.reentrant = P.reentrant := by
  cases h with
  | relay _ _ hr => exact ⟨cfg_relay hr, rfl⟩
  | announce _ _ hr => rcases hr with rfl | rfl <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  | complete _ => exact ⟨cfg_complete _ _ _, rfl⟩
  | _ => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- What `relay` does to validity and timeslices: a slot valid afterwards was valid with
the same timeslice, or now holds the relayed one. -/
theorem relay_valid {r r' : Relayer} {p i t : Nat} {l : List Log} (h : r.relay p i t = some (r', l)) (k : Nat)
    (hv : (r'.slots k).valid = true) :
    ((r.slots k).valid = true ∧ (r'.slots k).ts = (r.slots k).ts) ∨ (r'.slots k).ts = t := by
  unfold Relayer.relay at h
  split at h
  · simp at h; obtain ⟨rfl, -⟩ := h
    left; simp only [upd_apply] at hv ⊢; split at hv <;> simp_all
  · split at h
    · simp at h; obtain ⟨rfl, -⟩ := h
      simp only [upd_apply] at hv ⊢; split
      · right; rfl
      · rename_i hk; simp [hk] at hv; left; exact ⟨hv, rfl⟩
    · simp at h

/-! ## Initial states and reachability -/

def WF (r : Relayer) : Prop := ∀ i, i < r.nIn → r.chanOf i < r.nCh

/-- A data processor before it receives anything. -/
structure InitProc (P : Proc) : Prop where
  streams : P.streams = []
  lastAnn : P.lastAnn = 0
  eosDone : P.eosDone = false
  oldestIn : P.r.oldestIn = 0
  pruneOps : P.r.pruneOps = []
  invalid : ∀ k, (P.r.slots k).valid = false
  unpicked : ∀ k, (P.r.slots k).picked = false
  wf : WF P.r

def Init (d : Device) : Prop := ∀ p, InitProc (d.procs p)

inductive Reachable : Device → Prop where
  | init {d : Device} : Init d → Reachable d
  | step {d d' : Device} {e : Ev} : Reachable d → d.step e = some d' → Reachable d'

/-- What a data processor goes through. -/
inductive ReachP (p : Nat) : Proc → Prop where
  | init {P : Proc} : InitProc P → ReachP p P
  | step {P P' : Proc} : ReachP p P → PStep p P P' → ReachP p P'

theorem reach_proc {d : Device} (h : Reachable d) (p : Nat) : ReachP p (d.procs p) := by
  induction h with
  | init hi => exact ReachP.init (hi p)
  | step _ hs ih =>
    rcases Device.step_proc hs p with he | hp
    · rw [he]; exact ih
    · exact ReachP.step ih hp

/-! ## The end of stream -/

def InvE (P : Proc) : Prop :=
  P.eosDone = true → Device.allChanDone P.r = true ∧ P.streams = [] ∧ ∀ k, (P.r.slots k).valid = false

theorem allChanDone_iff (r : Relayer) : Device.allChanDone r = true ↔ ∀ c, c < r.nCh → r.chanDone c = true := by
  simp [Device.allChanDone, List.all_eq_true]

theorem allChanDone_of_chanSame {r r' : Relayer} (h : ChanSame r r') (hd : Device.allChanDone r = true) :
    Device.allChanDone r' = true := by
  unfold Device.allChanDone at *; rw [h.1, h.2.2.1]; exact hd

/-- All valid slots stay so only with the same timeslice. -/
def ValidShrinks (r r' : Relayer) : Prop :=
  ∀ k, (r'.slots k).valid = true → (r.slots k).valid = true ∧ (r'.slots k).ts = (r.slots k).ts

theorem vs_invalidateOld (r : Relayer) : ValidShrinks r r.invalidateOld := by
  intro k hv; simp only [Relayer.invalidateOld] at hv ⊢; split at hv
  · simp at hv
  · rename_i h; simp only [h]; exact ⟨hv, rfl⟩

theorem vs_prune (r : Relayer) (p : Nat) : ValidShrinks r (r.prunePending p).1 := by
  intro k hv; simp only [Relayer.prunePending] at hv ⊢; split at hv
  · rename_i h; simp only [h]; exact ⟨hv, rfl⟩
  · rename_i h; simp only [h]; exact ⟨hv, rfl⟩

theorem vs_rescan (r : Relayer) : ValidShrinks r r.rescan := fun _ hv => ⟨hv, rfl⟩
theorem vs_next (r : Relayer) (o : TS) : ValidShrinks r ({ r with nextTs := o }.rescan) := fun _ hv => ⟨hv, rfl⟩
theorem vs_getReady (r : Relayer) : ValidShrinks r r.getReady.1 := by
  intro k hv; obtain ⟨d1, d2, _, _⟩ := (getReady_spec r).1 k
  exact ⟨d1 ▸ hv, d2⟩
theorem vs_clear (r : Relayer) (p : Nat) : ValidShrinks r (r.clear p).1 := by
  intro k hv; simp [Relayer.clear] at hv
theorem vs_complete (r : Relayer) (k : Nat) (op : Op) : ValidShrinks r (r.completeSlot k op) := by
  intro j hv; unfold completeSlot at hv ⊢; split at hv <;> simp only [upd_apply] at hv ⊢ <;> split at hv <;>
    simp_all
theorem ValidShrinks.trans {a b c : Relayer} (h1 : ValidShrinks a b) (h2 : ValidShrinks b c) : ValidShrinks a c := by
  intro k hv; obtain ⟨v2, t2⟩ := h2 k hv; obtain ⟨v1, t1⟩ := h1 k v2; exact ⟨v1, t2.trans t1⟩

theorem pstep_InvE {p : Nat} {P P' : Proc} (h : PStep p P P') (hw : WF P.r) (he : InvE P) : InvE P' := by
  have keep : ∀ r', ChanSame P.r r' → ValidShrinks P.r r' → InvE { P with r := r' } := by
    intro r' hc hv hd
    obtain ⟨h1, h2, h3⟩ := he hd
    refine ⟨allChanDone_of_chanSame hc h1, h2, fun k => ?_⟩
    cases hk : (r'.slots k).valid
    · rfl
    · have := (hv k hk).1; rw [h3 k] at this; exact absurd this (by simp)
  cases h with
  | @relay r' l i t hi hok hr =>
    intro hd; obtain ⟨h1, _, _⟩ := he hd
    simp only [Device.dataOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    have := (allChanDone_iff _).mp h1 _ (hw i hi)
    rw [hok.1] at this; exact absurd this (by simp)
  | @oldest c t hc hok =>
    intro hd; obtain ⟨h1, _, _⟩ := he hd
    simp only [Device.oldestOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    have := (allChanDone_iff _).mp h1 c hc
    rw [hok.1] at this; exact absurd this (by simp)
  | @chanEos c =>
    intro hd; obtain ⟨h1, h2, h3⟩ := he hd
    refine ⟨?_, h2, h3⟩
    rw [allChanDone_iff] at h1 ⊢
    intro c' hc'; simp only [upd_apply]; split
    · rfl
    · exact h1 c' hc'
  | prune => exact keep _ (chanSame_prune _ p) (vs_prune _ p)
  | redrop => exact keep _ (chanSame_invalidateOld _) (vs_invalidateOld _)
  | rescan => exact keep _ (chanSame_rescan _) (vs_rescan _)
  | announce _ _ hr =>
    intro hd; obtain ⟨h1, h2, h3⟩ := he hd
    rcases hr with rfl | rfl
    · exact ⟨h1, h2, h3⟩
    · exact ⟨allChanDone_of_chanSame (chanSame_next _ _) h1, h2, h3⟩
  | skip _ => exact keep _ (chanSame_next _ _) (vs_next _ _)
  | pickNone _ => exact keep _ (chanSame_getReady _) (vs_getReady _)
  | pick _ _ hne =>
    intro hd; obtain ⟨_, _, h3⟩ := he hd
    exfalso; apply hne
    match hg : P.r.getReady.2 with
    | [] => rfl
    | a :: _ =>
      have := ((getReady_spec P.r).2.2.1 a (by rw [hg]; simp)).2.1
      rw [h3] at this; exact absurd this (by simp)
  | complete hf =>
    intro hd; obtain ⟨_, h2, _⟩ := he hd
    rw [h2] at hf; simp at hf
  | finish hf =>
    intro hd; obtain ⟨_, h2, _⟩ := he hd
    rw [h2] at hf; simp at hf
  | eos hall hnil _ =>
    intro _
    refine ⟨?_, hnil, fun k => by simp [Relayer.clear]⟩
    exact allChanDone_of_chanSame (((chanSame_getReady _).trans (chanSame_invalidateOld _)).trans
      ((chanSame_prune _ p).trans (chanSame_clear _ p))) hall

/-! ## Announcements of the oldest possible output -/

theorem foldl_min_le_init (l : List Nat) (x : Nat) : l.foldl min x ≤ x := by
  induction l generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih => exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

theorem foldl_min_le_mem (l : List Nat) (x t : Nat) (h : t ∈ l) : l.foldl min x ≤ t := by
  induction l generalizing x with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (foldl_min_le_init _ _) (Nat.min_le_right _ _)
    · exact ih _ h

theorem foldl_slotmin_le (r : Relayer) (L : List Nat) (x : Nat) :
    L.foldl (fun m k => if (r.slots k).valid then min m (r.slots k).ts else m) x ≤ x ∧
    ∀ k ∈ L, (r.slots k).valid = true →
      L.foldl (fun m k => if (r.slots k).valid then min m (r.slots k).ts else m) x ≤ (r.slots k).ts := by
  induction L generalizing x with
  | nil => exact ⟨Nat.le_refl _, by simp⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have hstep : (if (r.slots y).valid then min x (r.slots y).ts else x) ≤ x := by
      split <;> omega
    refine ⟨Nat.le_trans (ih _).1 hstep, ?_⟩
    intro k hk hv
    rcases List.mem_cons.mp hk with rfl | hk
    · refine Nat.le_trans (ih _).1 ?_
      simp only [hv, ite_true]; exact Nat.min_le_right _ _
    · exact (ih _).2 k hk hv

theorem oldestOut_le (r : Relayer) (ds : List TS) :
    r.oldestOut ds ≤ r.oldestIn ∧
    (∀ k, k < r.nSlots → (r.slots k).valid = true → r.oldestOut ds ≤ (r.slots k).ts) ∧
    (∀ t ∈ ds, r.oldestOut ds ≤ t) := by
  unfold oldestOut
  have hs := foldl_slotmin_le r (List.range r.nSlots) r.oldestIn
  refine ⟨Nat.le_trans (foldl_min_le_init _ _) hs.1, ?_, fun t ht => foldl_min_le_mem _ _ _ ht⟩
  intro k hk hv
  exact Nat.le_trans (foldl_min_le_init _ _) (hs.2 k (List.mem_range.mpr hk) hv)

/-- Nothing announced is past a timeslice which can still be dispatched or whose outputs
are still to come. -/
structure InvAnn (P : Proc) : Prop where
  input : P.lastAnn ≤ P.r.oldestIn
  slots : ∀ k, k < P.r.nSlots → (P.r.slots k).valid = true → P.lastAnn ≤ (P.r.slots k).ts
  cur : ∀ st ∈ P.streams, ∀ a, st.cur = some a → P.lastAnn ≤ a.ts

theorem InvAnn.keep {P : Proc} {r' : Relayer} (ha : InvAnn P) (hc : ChanSame P.r r') (hn : r'.nSlots = P.r.nSlots)
    (hv : ValidShrinks P.r r') : InvAnn { P with r := r' } := by
  refine ⟨by rw [hc.2.2.2]; exact ha.input, ?_, ha.cur⟩
  intro k hk hvk
  obtain ⟨v, t⟩ := hv k hvk
  show P.lastAnn ≤ (r'.slots k).ts
  rw [t]; exact ha.slots k (hn ▸ hk) v

/-- The invariant of a reachable data processor. -/
structure Inv (P : Proc) : Prop where
  wf : WF P.r
  input : InvIn P.r
  eos : InvE P
  match_ : P.reentrant = false → InvM P
  ann : P.reentrant = false → InvAnn P

theorem pstep_InvAnn {p : Nat} {P P' : Proc} (h : PStep p P P') (hre : P.reentrant = false) (hI : Inv P) :
    InvAnn P' := by
  have ha := hI.ann hre
  have hm := hI.match_ hre
  cases h with
  | @relay r' l i t hi hok hr =>
    obtain ⟨_, hn, _, _, _⟩ := cfg_relay hr
    refine ⟨by rw [(chanSame_relay hr).2.2.2]; exact ha.input, ?_, ha.cur⟩
    intro k hk hvk
    show P.lastAnn ≤ (r'.slots k).ts
    rcases relay_valid hr k hvk with ⟨v, t'⟩ | ht
    · rw [t']; exact ha.slots k (hn ▸ hk) v
    · rw [ht]
      simp only [Device.dataOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
      exact Nat.le_trans ha.input (Nat.le_trans (hI.input _ (hI.wf i hi) hok.1) hok.2)
  | @oldest c t hc hok =>
    have hmono := (setOldest_in P.r c t hc hok hI.input).2
    refine ⟨Nat.le_trans ha.input hmono, ?_, ha.cur⟩
    intro k hk hvk
    obtain ⟨v, t'⟩ := vs_invalidateOld _ k hvk
    show P.lastAnn ≤ ((P.r.setOldest c t).slots k).ts
    rw [show (P.r.setOldest c t).slots k = _ from rfl] at *
    exact t' ▸ ha.slots k hk v
  | chanEos => exact ⟨ha.input, ha.slots, ha.cur⟩
  | prune => exact ha.keep (chanSame_prune _ p) rfl (vs_prune _ p)
  | redrop => exact ha.keep (chanSame_invalidateOld _) rfl (vs_invalidateOld _)
  | rescan => exact ha.keep (chanSame_rescan _) rfl (vs_rescan _)
  | skip _ => exact ha.keep (chanSame_next _ _) rfl (vs_next _ _)
  | pickNone _ => exact ha.keep (chanSame_getReady _) rfl (vs_getReady _)
  | pick _ _ _ =>
    refine ⟨ha.input, fun k hk hvk => ?_, ?_⟩
    · obtain ⟨v, t'⟩ := vs_getReady _ k hvk
      show P.lastAnn ≤ (P.r.getReady.1.slots k).ts
      rw [t']; exact ha.slots k hk v
    · intro st hst a hc
      rcases List.mem_append.mp hst with hst | hst
      · exact ha.cur st hst a hc
      · simp at hst; subst hst; simp at hc
  | finish _ => exact ⟨ha.input, ha.slots, fun st hst => ha.cur st (List.mem_filter.mp hst).1⟩
  | @announce o r' ho hlt hr =>
    obtain ⟨o1, o2, o3⟩ := oldestOut_le P.r (P.streams.filterMap fun s => s.cur.map (·.ts))
    rw [← ho] at o1 o2 o3
    have hr' : ChanSame P.r r' ∧ r'.nSlots = P.r.nSlots ∧ ValidShrinks P.r r' := by
      rcases hr with rfl | rfl
      · exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ hv => ⟨hv, rfl⟩⟩
      · exact ⟨chanSame_next _ _, rfl, vs_next _ _⟩
    obtain ⟨hc, hn, hv⟩ := hr'
    refine ⟨by rw [hc.2.2.2]; exact o1, ?_, ?_⟩
    · intro k hk hvk
      obtain ⟨v, t'⟩ := hv k hvk
      show o ≤ (r'.slots k).ts
      rw [t']; exact o2 k (hn ▸ hk) v
    · intro st hst a hca
      exact o3 a.ts (List.mem_filterMap.mpr ⟨st, hst, by simp [hca]⟩)
  | @complete s s' a rest cur hf =>
    have hmem := List.mem_of_find?_eq_some hf
    obtain ⟨hsl, hv, hts, _, _⟩ := hm.batch _ hmem a (List.mem_cons_self ..)
    refine ⟨by rw [(chanSame_complete _ _ _).2.2.2]; exact ha.input, ?_, ?_⟩
    · intro k hk hvk
      obtain ⟨v, t'⟩ := vs_complete _ _ _ k hvk
      rw [t']; exact ha.slots k (by rw [(cfg_complete P.r a.slot a.op).2.1] at hk; exact hk) v
    · intro st hst b hb
      obtain ⟨st0, hst0, rfl⟩ := List.mem_map.mp hst
      split at hb
      · simp at hb; subst hb; rw [← hts]; exact ha.slots _ hsl hv
      · exact ha.cur st0 hst0 b hb
  | eos _ hnil _ =>
    refine ⟨?_, fun k _ hvk => by simp [Relayer.clear] at hvk, fun st hst => by simp [hnil] at hst⟩
    show P.lastAnn ≤ ((P.r.getReady.1.invalidateOld.prunePending p).1.clear p).1.oldestIn
    exact ha.input

theorem pstep_Inv {p : Nat} {P P' : Proc} (h : PStep p P P') (hI : Inv P) : Inv P' := by
  obtain ⟨hc, hre⟩ := pstep_cfg h
  refine ⟨?_, (pstep_oldestIn h hI.input).1, pstep_InvE h hI.wf hI.eos, ?_, ?_⟩
  · intro i hi; rw [hc.2.2.2.1, hc.2.2.1]; rw [hc.1] at hi; exact hI.wf i hi
  · intro hr; rw [hre] at hr; exact pstep_InvM h hr (hI.match_ hr)
  · intro hr; rw [hre] at hr; exact pstep_InvAnn h hr hI

theorem init_Inv {P : Proc} (h : InitProc P) : Inv P := by
  refine ⟨h.wf, ?_, ?_, ?_, ?_⟩
  · intro c _ _; rw [h.oldestIn]; exact Nat.zero_le _
  · intro hd; rw [h.eosDone] at hd; exact absurd hd (by simp)
  · intro _
    refine ⟨fun st hst => by simp [h.streams] at hst, fun k hk => by rw [h.unpicked] at hk; exact absurd hk (by simp),
      fun k hk => by simp [h.pruneOps] at hk, by simp [h.streams], fun st hst => by simp [h.streams] at hst⟩
  · intro _
    refine ⟨by rw [h.lastAnn]; exact Nat.zero_le _, fun k _ hv => by rw [h.invalid] at hv; exact absurd hv (by simp),
      fun st hst => by simp [h.streams] at hst⟩

theorem reachP_Inv {p : Nat} {P : Proc} (h : ReachP p P) : Inv P := by
  induction h with
  | init hi => exact init_Inv hi
  | step _ hs ih => exact pstep_Inv hs ih

theorem reachable_Inv {d : Device} (h : Reachable d) (p : Nat) : Inv (d.procs p) :=
  reachP_Inv (reach_proc h p)

/-! ## The theorems -/

/-- **The oldest possible input of every data processor never decreases.** -/
theorem oldestIn_monotone {d d' : Device} {e : Ev} (h : Reachable d) (hs : d.step e = some d') (p : Nat) :
    (d.procs p).r.oldestIn ≤ (d'.procs p).r.oldestIn := by
  rcases Device.step_proc hs p with he | hp
  · rw [he]; exact Nat.le_refl _
  · exact pstep_oldestIn_mono hp (reachable_Inv h p).input

/-- **Every completion finds its slot as it was picked** (data processor not reentrant):
the dispatch log entry it adds has the slot valid, with the picked timeslice and
generation. -/
theorem complete_matches {d d' : Device} {p s : Nat} (h : Reachable d) (hre : (d.procs p).reentrant = false)
    (hs : d.step (.complete p s) = some d') :
    ∃ a v t g, d'.log = d.log ++ [.dispatched p s a v t g] ∧ v = true ∧ t = a.ts ∧ g = a.gen := by
  have hm := (reachable_Inv h p).match_ hre
  simp only [Device.step, Device.doComplete] at hs
  split at hs
  · rename_i s' a rest cur hf
    split at hs
    · injection hs with hs; subst hs
      obtain ⟨hv, ht, hg⟩ := complete_finds_picked_slot hm hf
      exact ⟨a, _, _, _, by simp, hv, ht, hg⟩
    · simp at hs
  · simp at hs

/-- **After the end of stream of a data processor, nothing of it is dispatched**: it has
no stream, and no step gives it one or completes anything for it. -/
theorem no_dispatch_after_eos {d d' : Device} {e : Ev} {p : Nat} (h : Reachable d) (hd : (d.procs p).eosDone = true)
    (hs : d.step e = some d') : (d'.procs p).streams = [] ∧ (d'.procs p).eosDone = true := by
  have hE := (reachable_Inv h p).eos hd
  rcases Device.step_proc hs p with he | hp
  · rw [he]; exact ⟨hE.2.1, hd⟩
  · have hE' := pstep_InvE hp (reachable_Inv h p).wf (reachable_Inv h p).eos
    have key : ∀ P P' : Proc, PStep p P P' → P.eosDone = true → P'.eosDone = true := by
      intro P P' h hd; cases h <;> first | exact hd | rfl
    have hdone : (d'.procs p).eosDone = true := key _ _ hp hd
    exact ⟨(hE' hdone).2.1, hdone⟩

/-- **The oldest possible output announced never overtakes a dispatch** (9d799681ab46,
data processor not reentrant): every action picked and not yet completed, and every
action whose callback is running (`markAsDispatching`), has a timeslice at least the
last one announced. So the outputs of a dispatch are never older than an announcement
made before them. -/
theorem announce_never_overtakes {d : Device} {p : Nat} (h : Reachable d) (hre : (d.procs p).reentrant = false) :
    ∀ st ∈ (d.procs p).streams,
      (∀ a ∈ st.batch, (d.procs p).lastAnn ≤ a.ts) ∧ (∀ a, st.cur = some a → (d.procs p).lastAnn ≤ a.ts) := by
  have hI := reachable_Inv h p
  have hm := hI.match_ hre
  have ha := hI.ann hre
  intro st hst
  refine ⟨fun a hb => ?_, ha.cur st hst⟩
  obtain ⟨h1, h2, h3, _, _⟩ := hm.batch st hst a hb
  rw [← h3]; exact ha.slots _ h1 h2

/-- **Members of a serial muxed device never dispatch at the same time** (fb5a4d64ddbb:
`SharedDispatchLock` when the members are not all "thread-safe", abstracted to "a member
picks only when no other member has a stream in flight"); several streams of one
reentrant member may. -/
theorem serial_exclusive {d : Device} (h : Reachable d) (hser : d.serial = true) :
    ∀ p q, p < d.nProcs → q < d.nProcs → (d.procs p).streams ≠ [] → (d.procs q).streams ≠ [] → p = q := by
  induction h with
  | init hi => intro p _ _ _ hp _; exact absurd (hi p).streams hp
  | @step d d' e hr hs ih =>
    obtain ⟨hn, hs', hc⟩ := Device.step_change hs
    rw [hs'] at hser
    have ih := ih hser
    intro p q hp hq hpe hqe
    rw [hn] at hp hq
    rcases hc with hc | ⟨q0, P', _, hd', _, hgrow⟩
    · rw [hc] at hpe hqe; exact ih p q hp hq hpe hqe
    · rw [hd'] at hpe hqe
      by_cases hp0 : p = q0 <;> by_cases hq0 : q = q0
      · rw [hp0, hq0]
      · subst hp0; rw [upd_same] at hpe; rw [upd_ne _ _ hq0] at hqe
        by_cases hold : (d.procs p).streams = []
        · exact absurd (hgrow hold hpe hser q hq hq0) hqe
        · exact absurd (ih p q hp hq hold hqe).symm hq0
      · subst hq0; rw [upd_same] at hqe; rw [upd_ne _ _ hp0] at hpe
        by_cases hold : (d.procs q).streams = []
        · exact absurd (hgrow hold hqe hser p hp hp0) hpe
        · exact absurd (ih p q hp hq hpe hold) hp0
      · rw [upd_ne _ _ hp0] at hpe; rw [upd_ne _ _ hq0] at hqe; exact ih p q hp hq hpe hqe

end DPL
