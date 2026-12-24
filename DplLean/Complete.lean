import DplLean.Reach

/-!
# No complete timeslice is left behind at the end of stream (consumeWhenAll)

For a data processor with `consumeWhenAll`, which is not reentrant:

* `IC`: a valid slot with all its inputs is dirty (not looked at yet) or picked;
* `getReady_live`: a dirty, valid, complete slot is handed out by the next
  `getReadyToProcess`;
* `eos_drops_only_incomplete`: so when the end of stream comes (the drain found
  nothing to dispatch and no stream is in flight), every slot `DataRelayer::clear`
  reports as "never processed" (0d2b78d74cd4) is incomplete.

**In O2 #16376** (MT PR 3, merged as 828b3dec855a..97ae25d428d9) the commits of ktf's stack cited here are:
0d2b78d74cd4 → a6e1048abcd7. The patches are the same; the analysis above stays at the revisions
it names.
-/

namespace DPL
open Relayer

theorem allPresent_clear (r : Relayer) (s : Slot) (h : r.allPresent { s with present := fun _ => false } = true) :
    r.allPresent s = true := by
  unfold allPresent at *
  cases hn : r.nIn with
  | zero => simp
  | succ n =>
    rw [hn] at h
    have := List.all_eq_true.mp h 0 (by simp)
    simp at this

/-- The ops consumeWhenAll can return. -/
theorem evalPolicy_cwa (r : Relayer) (hpol : r.policy = .consumeWhenAll) (s : Slot) (nx : TS) :
    r.evalPolicy s nx = (if r.allPresent s then .consume else .wait, nx) := by
  simp only [evalPolicy, hpol]; split <;> rfl

theorem visit_cwa_other (r : Relayer) (hpol : r.policy = .consumeWhenAll) (st : Pass) (x k : Nat) (hne : k ≠ x) :
    (r.visit st x).slots k = st.slots k := by
  unfold visit; split
  · rw [evalPolicy_cwa r hpol]; split <;> simp [visitOp, upd_ne _ _ hne]
  · rfl

theorem visit_acts_ext (r : Relayer) (st : Pass) (x : Nat) : ∃ new, (r.visit st x).acts = st.acts ++ new := by
  unfold visit; split
  · rcases visitOp_acts st x (r.evalPolicy (st.slots x) st.next).1 (r.evalPolicy (st.slots x) st.next).2 with h | ⟨o, h, _⟩
    · exact ⟨[], by rw [h]; simp⟩
    · exact ⟨_, h⟩
  · exact ⟨[], by simp⟩

theorem fold_acts_ext (r : Relayer) (L : List Nat) (st : Pass) : ∃ new, (L.foldl r.visit st).acts = st.acts ++ new := by
  induction L generalizing st with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨n1, h1⟩ := visit_acts_ext r st x
    obtain ⟨n2, h2⟩ := ih (r.visit st x)
    exact ⟨n1 ++ n2, by simp only [List.foldl_cons]; rw [h2, h1, List.append_assoc]⟩

theorem fold_live (r : Relayer) (hpol : r.policy = .consumeWhenAll) (L : List Nat) (hL : L.Nodup) (st : Pass)
    (k : Nat) (hk : k ∈ L) (hd : (st.slots k).dirty = true) (hv : (st.slots k).valid = true)
    (hp : r.allPresent (st.slots k) = true) : ∃ a ∈ (L.foldl r.visit st).acts, a.slot = k := by
  induction L generalizing st with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hkx : k = x
    · subst hkx
      have hv1 : ∃ a ∈ (r.visit st k).acts, a.slot = k := by
        unfold visit; rw [if_pos hd, evalPolicy_cwa r hpol, if_pos hp]
        exact ⟨⟨k, (st.slots k).ts, .consume, (st.slots k).gen⟩, by simp [visitOp, hv], rfl⟩
      obtain ⟨a, ha, hs⟩ := hv1
      obtain ⟨new, hnew⟩ := fold_acts_ext r xs (r.visit st k)
      exact ⟨a, by rw [hnew]; exact List.mem_append_left _ ha, hs⟩
    · have hk' : k ∈ xs := by simpa [hkx] using hk
      have hs := visit_cwa_other r hpol st x k hkx
      exact ih (List.nodup_cons.mp hL).2 _ hk' (by rw [hs]; exact hd) (by rw [hs]; exact hv) (by rw [hs]; exact hp)

/-- **A dirty, valid slot with all its inputs is handed out by the next
`getReadyToProcess`** (consumeWhenAll). -/
theorem getReady_live (r : Relayer) (hpol : r.policy = .consumeWhenAll) (k : Nat) (hk : k < r.nSlots)
    (hd : (r.slots k).dirty = true) (hv : (r.slots k).valid = true) (hp : r.allPresent (r.slots k) = true) :
    ∃ a ∈ r.getReady.2, a.slot = k := by
  obtain ⟨a, ha, hs⟩ := fold_live r hpol ((List.range r.nSlots).reverse)
    ((List.reverse_perm _).nodup_iff.mpr List.nodup_range) ⟨r.slots, [], r.nextTs⟩ k (by simpa using hk) hd hv hp
  have hperm := sortByTs_perm (List.foldl r.visit ⟨r.slots, [], r.nextTs⟩ (List.range r.nSlots).reverse).acts
  exact ⟨a, hperm.mem_iff.mpr ha, hs⟩

/-- A valid slot with all its inputs is dirty or picked. -/
def IC (r : Relayer) : Prop :=
  ∀ k, (r.slots k).valid = true → r.allPresent (r.slots k) = true → (r.slots k).dirty = true ∨ (r.slots k).picked = true

/-- What consumeWhenAll hands out is Consume. -/
def AllConsume (P : Proc) : Prop := ∀ st ∈ P.streams, ∀ a ∈ st.batch, a.op = .consume

theorem visit_IC (r : Relayer) (hpol : r.policy = .consumeWhenAll) (st : Pass) (x : Nat)
    (h : ∀ k, (st.slots k).valid = true → r.allPresent (st.slots k) = true → (st.slots k).dirty = true ∨ (st.slots k).picked = true) :
    ∀ k, ((r.visit st x).slots k).valid = true → r.allPresent ((r.visit st x).slots k) = true →
      ((r.visit st x).slots k).dirty = true ∨ ((r.visit st x).slots k).picked = true := by
  intro k
  by_cases hkx : k = x
  · subst hkx
    unfold visit; split
    · rename_i hd
      rw [evalPolicy_cwa r hpol]; split
      · intro hv _; right; simp only [visitOp, upd_same] at hv ⊢; simp [hv]
      · rename_i hnp; intro _ hp; simp [visitOp] at hp; exact absurd hp hnp
    · exact h k
  · rw [visit_cwa_other r hpol st x k hkx]; exact h k

theorem fold_IC (r : Relayer) (hpol : r.policy = .consumeWhenAll) (L : List Nat) (st : Pass)
    (h : ∀ k, (st.slots k).valid = true → r.allPresent (st.slots k) = true → (st.slots k).dirty = true ∨ (st.slots k).picked = true) :
    ∀ k, ((L.foldl r.visit st).slots k).valid = true → r.allPresent ((L.foldl r.visit st).slots k) = true →
      ((L.foldl r.visit st).slots k).dirty = true ∨ ((L.foldl r.visit st).slots k).picked = true := by
  induction L generalizing st with
  | nil => exact h
  | cons x xs ih => exact ih _ (visit_IC r hpol st x h)

theorem fold_consume (r : Relayer) (hpol : r.policy = .consumeWhenAll) (L : List Nat) (st : Pass)
    (h : ∀ a ∈ st.acts, a.op = .consume) : ∀ a ∈ (L.foldl r.visit st).acts, a.op = .consume := by
  induction L generalizing st with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    intro a ha
    unfold visit at ha; split at ha
    · rw [evalPolicy_cwa r hpol] at ha; split at ha
      · simp only [visitOp] at ha; split at ha
        · rcases List.mem_append.mp ha with ha | ha
          · exact h a ha
          · simp at ha; rw [ha]
        · exact h a ha
      · exact h a ha
    · exact h a ha

theorem getReady_consume (r : Relayer) (hpol : r.policy = .consumeWhenAll) : ∀ a ∈ r.getReady.2, a.op = .consume := by
  intro a ha
  have hperm := sortByTs_perm (List.foldl r.visit ⟨r.slots, [], r.nextTs⟩ (List.range r.nSlots).reverse).acts
  exact fold_consume r hpol _ ⟨r.slots, [], r.nextTs⟩ (by simp) a (hperm.mem_iff.mp ha)

theorem IC_keep {r r' : Relayer} (hn : r'.nIn = r.nIn) (hi : IC r)
    (hs : ∀ k, ((r'.slots k).valid = true → (r.slots k).valid = true) ∧
      (r.allPresent (r'.slots k) = true → r.allPresent (r.slots k) = true) ∧
      ((r.slots k).dirty = true → (r'.slots k).dirty = true) ∧ ((r.slots k).picked = true → (r'.slots k).picked = true)) :
    IC r' := by
  intro k hv hp
  have hp' : r.allPresent (r'.slots k) = true := by unfold allPresent at *; rw [← hn]; exact hp
  obtain ⟨a, b, c, d⟩ := hs k
  rcases hi k (a hv) (b hp') with h | h
  · exact Or.inl (c h)
  · exact Or.inr (d h)

/-- `IC` and `AllConsume` for a consumeWhenAll processor which is not reentrant. -/
theorem pstep_IC {p : Nat} {P P' : Proc} (h : PStep p P P') (hpol : P.r.policy = .consumeWhenAll)
    (hre : P.reentrant = false) (hI : Inv P) (hic : IC P.r) (hac : AllConsume P) : IC P'.r ∧ AllConsume P' := by
  have hm := hI.match_ hre
  have same : ∀ k, ((P.r.slots k).valid = true → (P.r.slots k).valid = true) ∧
      (P.r.allPresent (P.r.slots k) = true → P.r.allPresent (P.r.slots k) = true) ∧
      ((P.r.slots k).dirty = true → (P.r.slots k).dirty = true) ∧ ((P.r.slots k).picked = true → (P.r.slots k).picked = true) :=
    fun _ => ⟨id, id, id, id⟩
  cases h with
  | @relay r' l i t _ _ hr =>
    refine ⟨?_, hac⟩
    unfold Relayer.relay at hr
    split at hr
    · rename_i k0 _
      simp at hr; obtain ⟨rfl, -⟩ := hr
      intro k hv hp
      simp only [upd_apply] at hv hp ⊢
      split
      · left; rfl
      · rename_i hk; simp only [hk, ite_false] at hv hp; exact hic k hv hp
    · split at hr
      · rename_i _ k0 _
        simp at hr; obtain ⟨rfl, -⟩ := hr
        intro k hv hp
        simp only [upd_apply] at hv hp ⊢
        split
        · left; rfl
        · rename_i hk; simp only [hk, ite_false] at hv hp; exact hic k hv hp
      · simp at hr
  | @oldest c t _ _ =>
    refine ⟨IC_keep (r := P.r) rfl hic fun k => ⟨?_, ?_, ?_, ?_⟩, hac⟩
    all_goals simp only [Relayer.setOldest, Relayer.invalidateOld]
    all_goals split <;> simp [Relayer.allPresent]
  | chanEos => exact ⟨IC_keep (r := P.r) rfl hic same, hac⟩
  | prune =>
    refine ⟨IC_keep (r := P.r) rfl hic fun k => ⟨?_, ?_, ?_, ?_⟩, hac⟩
    all_goals simp only [Relayer.prunePending]
    all_goals split
    all_goals first | exact id | exact allPresent_clear _ _
  | redrop =>
    refine ⟨IC_keep (r := P.r) rfl hic fun k => ⟨?_, ?_, ?_, ?_⟩, hac⟩
    all_goals simp only [Relayer.invalidateOld]
    all_goals split <;> simp [Relayer.allPresent]
  | rescan => exact ⟨fun k _ _ => Or.inl rfl, hac⟩
  | announce _ _ hr =>
    rcases hr with rfl | rfl
    · exact ⟨hic, hac⟩
    · exact ⟨fun k _ _ => Or.inl rfl, hac⟩
  | skip _ => exact ⟨fun k _ _ => Or.inl rfl, hac⟩
  | pickNone _ =>
    exact ⟨fold_IC P.r hpol _ ⟨P.r.slots, [], P.r.nextTs⟩ hic, hac⟩
  | pick _ _ _ =>
    refine ⟨fold_IC P.r hpol _ ⟨P.r.slots, [], P.r.nextTs⟩ hic, ?_⟩
    intro st hst a ha
    rcases List.mem_append.mp hst with hst | hst
    · exact hac st hst a ha
    · simp at hst; subst hst; exact getReady_consume P.r hpol a ha
  | @complete s s' a rest cur hf =>
    have hmem := List.mem_of_find?_eq_some hf
    have hop : a.op = .consume := hac _ hmem a (List.mem_cons_self ..)
    refine ⟨?_, ?_⟩
    · intro k hv hp
      simp only [completeSlot, hop, upd_apply] at hv hp ⊢
      split
      · rename_i hk; simp [hk] at hv
      · rename_i hk; simp only [hk, ite_false] at hv hp; exact hic k hv hp
    · intro st hst b hb
      obtain ⟨st0, hst0, rfl⟩ := List.mem_map.mp hst
      split at hb
      · simp at hb; exact hac _ hmem b (List.mem_cons_of_mem _ hb)
      · exact hac st0 hst0 b hb
  | finish _ => exact ⟨hic, fun st hst => hac st (List.mem_filter.mp hst).1⟩
  | eos _ hnil _ =>
    refine ⟨fun k hv => by simp [Relayer.clear] at hv, fun st hst => by simp [hnil] at hst⟩

theorem reach_IC {p : Nat} {P : Proc} (h : ReachP p P) (hpol : P.r.policy = .consumeWhenAll)
    (hre : P.reentrant = false) : IC P.r ∧ AllConsume P := by
  induction h with
  | init hi =>
    exact ⟨fun k hv => by rw [hi.invalid] at hv; exact absurd hv (by simp),
      fun st hst => by simp [hi.streams] at hst⟩
  | @step P P' hr hs ih =>
    obtain ⟨hc, hre'⟩ := pstep_cfg hs
    have hpol0 : P.r.policy = .consumeWhenAll := by rw [← hc.2.2.2.2]; exact hpol
    have hre0 : P.reentrant = false := by rw [← hre']; exact hre
    obtain ⟨hic, hac⟩ := ih hpol0 hre0
    exact pstep_IC hs hpol0 hre0 (reachP_Inv hr) hic hac

/-- **At the end of stream nothing complete is dropped** (consumeWhenAll, not reentrant):
once the drain has nothing left to dispatch and no stream is in flight, every slot which
`DataRelayer::clear` then reports as never processed is missing some input. -/
theorem eos_drops_only_incomplete {d : Device} {p : Nat} (h : Reachable d)
    (hpol : (d.procs p).r.policy = .consumeWhenAll) (hre : (d.procs p).reentrant = false)
    (hnil : (d.procs p).streams = []) (hready : (d.procs p).r.getReady.2 = []) :
    let r1 := ((d.procs p).r.getReady.1.invalidateOld.prunePending p).1
    ∀ k, k < r1.nSlots → (r1.slots k).valid = true → r1.allPresent (r1.slots k) = false := by
  intro r1 k hk hv
  have hR := reach_proc h p
  obtain ⟨hic, _⟩ := reach_IC hR hpol hre
  have hm := (reachP_Inv hR).match_ hre
  let P := d.procs p
  -- back from r1 to P.r: validity and completeness only shrink
  have hvs := ((vs_getReady P.r).trans (vs_invalidateOld _)).trans (vs_prune _ p)
  have hv0 : (P.r.slots k).valid = true := (hvs k hv).1
  cases hp : r1.allPresent (r1.slots k)
  · rfl
  · exfalso
    have hp0 : P.r.allPresent (P.r.slots k) = true := by
      have h1 : P.r.allPresent (P.r.getReady.1.invalidateOld.slots k) = true := by
        have : r1.allPresent (r1.slots k) = P.r.allPresent (r1.slots k) := rfl
        rw [this] at hp
        simp only [r1, Relayer.prunePending] at hp
        split at hp
        · exact allPresent_clear _ _ hp
        · exact hp
      have h2 : (P.r.getReady.1.invalidateOld.slots k).present = (P.r.getReady.1.slots k).present := by
        simp only [Relayer.invalidateOld]; split <;> rfl
      have h3 := ((getReady_spec P.r).1 k).2.2.2
      unfold Relayer.allPresent at h1 ⊢
      rw [h2, h3] at h1; exact h1
    rcases hic k hv0 hp0 with hd | hpk
    · have hk0 : k < P.r.nSlots := hk
      obtain ⟨a, ha, _⟩ := getReady_live P.r hpol k hk0 hd hv0 hp0
      rw [hready] at ha; simp at ha
    · obtain ⟨st, hst, _⟩ := hm.picked k hpk
      rw [hnil] at hst; simp at hst

end DPL
