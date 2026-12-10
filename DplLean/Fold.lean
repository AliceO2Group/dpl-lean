import DplLean.Model

/-!
# Lemmas about one pass of `getReadyToProcess`
-/

namespace DPL
namespace Relayer

/-- What `getReadyToProcess` never changes in a slot. -/
def SameData (s s' : Slot) : Prop :=
  s'.valid = s.valid ∧ s'.ts = s.ts ∧ s'.gen = s.gen ∧ s'.present = s.present

theorem SameData.refl (s : Slot) : SameData s s := ⟨rfl, rfl, rfl, rfl⟩
theorem SameData.trans {a b c : Slot} (h1 : SameData a b) (h2 : SameData b c) : SameData a c := by
  obtain ⟨h1, h2', h3, h4⟩ := h1; obtain ⟨g1, g2, g3, g4⟩ := h2
  exact ⟨g1.trans h1, g2.trans h2', g3.trans h3, g4.trans h4⟩

theorem visitOp_data (st : Pass) (k : Nat) (op : Op) (nx : TS) (j : Nat) :
    SameData (st.slots j) ((visitOp st k op nx).slots j) := by
  cases op <;> by_cases h : j = k <;> simp [visitOp, SameData, upd_apply, h]

theorem visit_data (r : Relayer) (st : Pass) (k j : Nat) :
    SameData (st.slots j) ((r.visit st k).slots j) := by
  unfold visit; split
  · exact visitOp_data _ _ _ _ _
  · exact SameData.refl _

theorem visitOp_picked_mono (st : Pass) (k : Nat) (op : Op) (nx : TS) (j : Nat)
    (h : (st.slots j).picked = true) : ((visitOp st k op nx).slots j).picked = true := by
  cases op <;> by_cases hj : j = k <;> simp_all [visitOp, upd_apply]

theorem visit_picked_mono (r : Relayer) (st : Pass) (k j : Nat)
    (h : (st.slots j).picked = true) : ((r.visit st k).slots j).picked = true := by
  unfold visit; split
  · exact visitOp_picked_mono _ _ _ _ _ h
  · exact h

/-- The actions one visit adds: none, or one for slot `k`, which was valid, with its
timeslice and generation, and which is now picked. -/
theorem visitOp_acts (st : Pass) (k : Nat) (op : Op) (nx : TS) :
    (visitOp st k op nx).acts = st.acts ∨
    ∃ o, (visitOp st k op nx).acts = st.acts ++ [⟨k, (st.slots k).ts, o, (st.slots k).gen⟩] ∧
      (st.slots k).valid = true ∧ ((visitOp st k op nx).slots k).picked = true := by
  cases hv : (st.slots k).valid <;> cases op <;> simp [visitOp, hv, upd_apply]

/-- A slot is picked after a visit only if it was, or the visit added an action for it. -/
theorem visitOp_picked_new (st : Pass) (k : Nat) (op : Op) (nx : TS) (j : Nat)
    (h : ((visitOp st k op nx).slots j).picked = true) :
    (st.slots j).picked = true ∨ (j = k ∧ (visitOp st k op nx).acts ≠ st.acts) := by
  by_cases hj : j = k
  · subst hj
    cases hv : (st.slots j).valid <;> cases hp : (st.slots j).picked <;> cases op <;>
      simp_all [visitOp, upd_apply]
  · left; cases op <;> simp_all [visitOp, upd_apply]

/-- Everything a pass of `getReadyToProcess` over the slots `L` does to the actions and the
picked flags. -/
theorem fold_acts (r : Relayer) (L : List Nat) (hL : L.Nodup) (st : Pass)
    (hfresh : ∀ a ∈ st.acts, a.slot ∉ L) :
    ∃ new, (L.foldl r.visit st).acts = st.acts ++ new ∧
      (new.map (·.slot)).Nodup ∧
      (∀ a ∈ new, a.slot ∈ L ∧ (st.slots a.slot).valid = true ∧ a.ts = (st.slots a.slot).ts ∧
        a.gen = (st.slots a.slot).gen ∧ ((L.foldl r.visit st).slots a.slot).picked = true) ∧
      (∀ j, ((L.foldl r.visit st).slots j).picked = true →
        (st.slots j).picked = true ∨ ∃ a ∈ new, a.slot = j) := by
  induction L generalizing st with
  | nil => exact ⟨[], by simp, by simp, by simp, fun j h => Or.inl (by simpa using h)⟩
  | cons k L ih =>
    simp only [List.foldl_cons]
    have hkL : k ∉ L := (List.nodup_cons.mp hL).1
    have hL' : L.Nodup := (List.nodup_cons.mp hL).2
    -- the step
    have hstep : (r.visit st k).acts = st.acts ∨
        ∃ o, (r.visit st k).acts = st.acts ++ [⟨k, (st.slots k).ts, o, (st.slots k).gen⟩] ∧
          (st.slots k).valid = true ∧ ((r.visit st k).slots k).picked = true := by
      unfold visit; split
      · exact visitOp_acts _ _ _ _
      · exact Or.inl rfl
    have hpnew : ∀ j, ((r.visit st k).slots j).picked = true →
        (st.slots j).picked = true ∨ (j = k ∧ (r.visit st k).acts ≠ st.acts) := by
      intro j h; unfold visit at h ⊢; split at h
      · rename_i hd; simp only [hd, ite_true]; exact visitOp_picked_new _ _ _ _ _ h
      · rename_i hd; simp only [hd]; exact Or.inl h
    have hfresh' : ∀ a ∈ (r.visit st k).acts, a.slot ∉ L := by
      intro a ha
      rcases hstep with h | ⟨o, h, _, _⟩
      · rw [h] at ha; exact fun hm => hfresh a ha (List.mem_cons_of_mem _ hm)
      · rw [h] at ha
        rcases List.mem_append.mp ha with ha | ha
        · exact fun hm => hfresh a ha (List.mem_cons_of_mem _ hm)
        · simp at ha; subst ha; exact hkL
    obtain ⟨new, hnew, hnd, hprop, hpick⟩ := ih hL' (r.visit st k) hfresh'
    rcases hstep with h | ⟨o, h, hv, hpk⟩
    · refine ⟨new, by rw [hnew, h], hnd, ?_, ?_⟩
      · intro a ha
        obtain ⟨h1, h2, h3, h4, h5⟩ := hprop a ha
        obtain ⟨d1, d2, d3, _⟩ := visit_data r st k a.slot
        exact ⟨List.mem_cons_of_mem _ h1, d1 ▸ h2, d2 ▸ h3, d3 ▸ h4, h5⟩
      · intro j hj
        rcases hpick j hj with hj | hj
        · rcases hpnew j hj with hj | ⟨_, hne⟩
          · exact Or.inl hj
          · exact absurd h hne
        · exact Or.inr hj
    · let a0 : Action := ⟨k, (st.slots k).ts, o, (st.slots k).gen⟩
      refine ⟨a0 :: new, by rw [hnew, h]; simp [a0], ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hm
        obtain ⟨a, ha, has⟩ := List.mem_map.mp hm
        have hm' := (hprop a ha).1
        rw [has] at hm'
        exact hkL hm'
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · refine ⟨List.mem_cons_self .., hv, rfl, rfl, ?_⟩
          -- picked stays picked through the rest of the pass
          have key : ∀ (L : List Nat) (st : Pass) (j : Nat), (st.slots j).picked = true →
              ((L.foldl r.visit st).slots j).picked = true := by
            intro L; induction L with
            | nil => intro st j h; exact h
            | cons x xs ihx => intro st j h; exact ihx _ _ (visit_picked_mono r st x j h)
          exact key L _ _ hpk
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hprop a ha
          obtain ⟨d1, d2, d3, _⟩ := visit_data r st k a.slot
          exact ⟨List.mem_cons_of_mem _ h1, d1 ▸ h2, d2 ▸ h3, d3 ▸ h4, h5⟩
      · intro j hj
        rcases hpick j hj with hj | hj
        · rcases hpnew j hj with hj | ⟨rfl, _⟩
          · exact Or.inl hj
          · exact Or.inr ⟨a0, List.mem_cons_self .., rfl⟩
        · obtain ⟨a, ha, has⟩ := hj
          exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, has⟩

theorem fold_picked_mono (r : Relayer) (L : List Nat) (st : Pass) (j : Nat)
    (h : (st.slots j).picked = true) : ((L.foldl r.visit st).slots j).picked = true := by
  induction L generalizing st with
  | nil => exact h
  | cons x xs ih => exact ih _ (visit_picked_mono r st x j h)

theorem getReady_picked_mono (r : Relayer) (j : Nat) (h : (r.slots j).picked = true) :
    (r.getReady.1.slots j).picked = true :=
  fold_picked_mono r _ ⟨r.slots, [], r.nextTs⟩ j h

theorem fold_data (r : Relayer) (L : List Nat) (st : Pass) (j : Nat) :
    SameData (st.slots j) ((L.foldl r.visit st).slots j) := by
  induction L generalizing st with
  | nil => exact SameData.refl _
  | cons k L ih => exact (visit_data r st k j).trans (ih _)

theorem insertByTs_perm (a : Action) (l : List Action) : (insertByTs a l).Perm (a :: l) := by
  induction l with
  | nil => simp [insertByTs]
  | cons b bs ih =>
    unfold insertByTs; split
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b bs)
    · exact List.Perm.refl _

theorem sortByTs_perm (l : List Action) : (sortByTs l).Perm l := by
  induction l with
  | nil => simp [sortByTs]
  | cons a as ih => exact (insertByTs_perm a _).trans (List.Perm.cons a ih)

/-- `getReadyToProcess`: its actions are for distinct valid slots, carrying their
timeslice and generation, which are now picked; nothing else became picked; the
data of the slots is unchanged. -/
theorem getReady_spec (r : Relayer) :
    (∀ j, SameData (r.slots j) (r.getReady.1.slots j)) ∧
    (r.getReady.2.map (·.slot)).Nodup ∧
    (∀ a ∈ r.getReady.2, a.slot < r.nSlots ∧ (r.slots a.slot).valid = true ∧
        a.ts = (r.slots a.slot).ts ∧ a.gen = (r.slots a.slot).gen ∧
        (r.getReady.1.slots a.slot).picked = true) ∧
    (∀ j, (r.getReady.1.slots j).picked = true → (r.slots j).picked = true ∨ ∃ a ∈ r.getReady.2, a.slot = j) := by
  have hL : ((List.range r.nSlots).reverse).Nodup := (List.reverse_perm _).nodup_iff.mpr List.nodup_range
  obtain ⟨new, hnew, hnd, hprop, hpick⟩ :=
    fold_acts r ((List.range r.nSlots).reverse) hL ⟨r.slots, [], r.nextTs⟩ (by simp)
  simp only at hnew
  have hperm := sortByTs_perm (List.foldl r.visit ⟨r.slots, [], r.nextTs⟩ (List.range r.nSlots).reverse).acts
  rw [hnew, List.nil_append] at hperm
  have hg : r.getReady.2 = sortByTs (List.foldl r.visit ⟨r.slots, [], r.nextTs⟩ (List.range r.nSlots).reverse).acts := rfl
  rw [hg, hnew, List.nil_append]
  refine ⟨fun j => fold_data r _ _ j, ?_, ?_, ?_⟩
  · exact (hperm.map (·.slot)).nodup_iff.mpr hnd
  · intro a ha
    have ha' : a ∈ new := hperm.mem_iff.mp ha
    obtain ⟨h1, h2, h3, h4, h5⟩ := hprop a ha'
    exact ⟨by simpa using h1, h2, h3, h4, h5⟩
  · intro j hj
    rcases hpick j hj with h | ⟨a, ha, has⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, hperm.mem_iff.mpr ha, has⟩

end Relayer
end DPL
