/-!
# Basic helpers

Finite maps are modelled as functions `Nat → α` together with an explicit
size kept in the owning structure; `upd` is pointwise update.  This keeps the
model executable (`#eval`) and the proofs free of list-index bookkeeping.
-/

namespace DPL

/-- Pointwise update of a function. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else f j

@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (v : α) : upd f i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (f : Nat → α) {i j : Nat} (v : α) (h : j ≠ i) : upd f i v j = f j := by
  simp [upd, h]

theorem upd_apply {α : Type} (f : Nat → α) (i j : Nat) (v : α) :
    upd f i v j = if j = i then v else f j := rfl

/-- First index `k < n` satisfying `p`. -/
def findIdx (n : Nat) (p : Nat → Bool) : Option Nat := (List.range n).find? p

theorem findIdx_spec {n : Nat} {p : Nat → Bool} {k : Nat} (h : findIdx n p = some k) :
    k < n ∧ p k = true := by
  unfold findIdx at h
  refine ⟨?_, List.find?_some h⟩
  have := List.mem_of_find?_eq_some h
  simpa using this

/-- Minimum of `f c` over the `c ∈ l` with `live c`; `none` if there is none. -/
def optMin (l : List Nat) (live : Nat → Bool) (f : Nat → Nat) : Option Nat :=
  l.foldr (fun c acc => if live c then some (match acc with | none => f c | some a => min (f c) a) else acc) none

theorem optMin_none {l : List Nat} {live : Nat → Bool} {f : Nat → Nat}
    (h : optMin l live f = none) : ∀ c ∈ l, live c = false := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [optMin, List.foldr_cons] at h
    split at h
    · simp at h
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simpa using ‹¬live c = true›
      · exact ih h c hc

theorem optMin_le {l : List Nat} {live : Nat → Bool} {f : Nat → Nat} {m : Nat}
    (h : optMin l live f = some m) : ∀ c ∈ l, live c = true → m ≤ f c := by
  induction l generalizing m with
  | nil => simp [optMin] at h
  | cons x xs ih =>
    intro c hc hl
    simp only [optMin, List.foldr_cons] at h
    split at h
    · cases hacc : xs.foldr (fun c acc => if live c then some (match acc with | none => f c | some a => min (f c) a) else acc) none with
      | none =>
        rw [hacc] at h; simp at h; subst h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.le_refl _
        · -- xs has no live element
          have := optMin_none (l := xs) (live := live) (f := f) hacc c hc
          simp [this] at hl
      | some a =>
        rw [hacc] at h; simp at h; subst h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.min_le_left _ _
        · exact Nat.le_trans (Nat.min_le_right _ _) (ih hacc c hc hl)
    · rcases List.mem_cons.mp hc with rfl | hc
      · simp_all
      · exact ih h c hc hl

theorem optMin_mem {l : List Nat} {live : Nat → Bool} {f : Nat → Nat} {m : Nat}
    (h : optMin l live f = some m) : ∃ c ∈ l, live c = true ∧ f c = m := by
  induction l generalizing m with
  | nil => simp [optMin] at h
  | cons x xs ih =>
    simp only [optMin, List.foldr_cons] at h
    split at h
    · rename_i hx
      cases hacc : xs.foldr (fun c acc => if live c then some (match acc with | none => f c | some a => min (f c) a) else acc) none with
      | none => rw [hacc] at h; simp at h; exact ⟨x, by simp, hx, h⟩
      | some a =>
        rw [hacc] at h; simp at h
        obtain ⟨c, hc, hl, hfc⟩ := ih hacc
        by_cases hle : f x ≤ a
        · exact ⟨x, by simp, hx, by rw [← h]; exact (Nat.min_eq_left hle).symm⟩
        · exact ⟨c, by simp [hc], hl, by rw [← h, hfc]; exact (Nat.min_eq_right (by omega)).symm⟩
    · obtain ⟨c, hc, hl, hfc⟩ := ih h
      exact ⟨c, by simp [hc], hl, hfc⟩

end DPL
