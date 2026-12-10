import DplLean.Complete

/-!
# The end-of-stream drain terminates (consumeWhenAll)

`doHousekeeping` (src/DataProcessingDevice.cxx) drains at the end of stream with

    while ((tryDispatchComputation(ref, completed, true) || dropAndAnnounceBeforeEndOfStream(ref)) && shouldProcess)
      relayer.processDanglingInputs(...);

On the loop thread a `tryDispatchComputation` picks what is ready and completes all of
it. No input can arrive any more (every channel completed), so a round which
dispatched something consumed at least one valid slot: the number of valid slots
strictly decreases, and after at most `nSlots` rounds nothing is ready.
(`dropAndAnnounceBeforeEndOfStream` returns true only when the announced oldest possible
output strictly increases, bounded by the oldest possible input, which no longer moves:
see `announce` in the model; not formalised here.)
-/

namespace DPL
open Relayer

/-- One round of the drain: `getReadyToProcess`, then `completeSlot` for every action. -/
def drainOnce (r : Relayer) : Relayer :=
  r.getReady.2.foldl (fun r a => r.completeSlot a.slot a.op) r.getReady.1

/-- The drain loop: rounds until nothing is ready (or out of fuel). -/
def drainN : Nat → Relayer → Relayer
  | 0, r => r
  | n + 1, r => if r.getReady.2 = [] then r else drainN n (drainOnce r)

def validCount (r : Relayer) : Nat := ((List.range r.nSlots).filter fun k => (r.slots k).valid).length

theorem count_le_mono (n : Nat) (f g : Nat → Bool) (hfg : ∀ k, k < n → g k = true → f k = true) :
    ((List.range n).filter g).length ≤ ((List.range n).filter f).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.filter_append, List.length_append]
    have := ih (fun k hk => hfg k (by omega))
    have hn := hfg n (by omega)
    cases hg : g n <;> cases hf : f n <;> simp_all <;> omega

theorem count_lt (n : Nat) (f g : Nat → Bool) (hfg : ∀ k, k < n → g k = true → f k = true)
    (hex : ∃ k, k < n ∧ f k = true ∧ g k = false) :
    ((List.range n).filter g).length < ((List.range n).filter f).length := by
  induction n with
  | zero => obtain ⟨k, hk, _⟩ := hex; omega
  | succ n ih =>
    simp only [List.range_succ, List.filter_append, List.length_append]
    obtain ⟨k, hk, hfk, hgk⟩ := hex
    by_cases hkn : k = n
    · subst hkn
      have := count_le_mono k f g (fun j hj => hfg j (by omega))
      simp [hfk, hgk]; omega
    · have := ih (fun j hj => hfg j (by omega)) ⟨k, by omega, hfk, hgk⟩
      have hn := hfg n (by omega)
      cases hg : g n <;> cases hf : f n <;> simp_all <;> omega

theorem foldl_complete_valid (acts : List Action) (hc : ∀ a ∈ acts, a.op = .consume) (r : Relayer) (j : Nat) :
    ((acts.foldl (fun r a => r.completeSlot a.slot a.op) r).slots j).valid =
      ((r.slots j).valid && !(acts.any fun a => a.slot == j)) := by
  induction acts generalizing r with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))]
    have hop := hc a (List.mem_cons_self ..)
    simp only [completeSlot, hop, upd_apply]
    by_cases hj : j = a.slot
    · subst hj; simp
    · have : (a.slot == j) = false := by
        cases h : (a.slot == j)
        · rfl
        · exact absurd (beq_iff_eq.mp h).symm hj
      simp [hj, this]

theorem foldl_complete_nSlots (acts : List Action) (r : Relayer) :
    (acts.foldl (fun r a => r.completeSlot a.slot a.op) r).nSlots = r.nSlots := by
  induction acts generalizing r with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons]; rw [ih]; exact (cfg_complete r a.slot a.op).2.1

theorem drainOnce_decreases (r : Relayer) (hpol : r.policy = .consumeWhenAll) (hne : r.getReady.2 ≠ []) :
    validCount (drainOnce r) < validCount r := by
  have hc := getReady_consume r hpol
  have hv : ∀ j, ((drainOnce r).slots j).valid = ((r.slots j).valid && !(r.getReady.2.any fun a => a.slot == j)) := by
    intro j; unfold drainOnce; rw [foldl_complete_valid _ hc]
    rw [((getReady_spec r).1 j).1]
  unfold validCount
  rw [show (drainOnce r).nSlots = r.nSlots from by unfold drainOnce; rw [foldl_complete_nSlots]; rfl]
  apply count_lt
  · intro k _ hk; rw [hv] at hk; simp at hk; exact hk.1
  · match hg : r.getReady.2, hne with
    | a :: _, _ =>
      have ha : a ∈ r.getReady.2 := by rw [hg]; simp
      obtain ⟨h1, h2, _⟩ := (getReady_spec r).2.2.1 a ha
      refine ⟨a.slot, h1, h2, ?_⟩
      rw [hv, hg]; simp

theorem validCount_le (r : Relayer) : validCount r ≤ r.nSlots := by
  unfold validCount
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem drainOnce_policy (r : Relayer) : (drainOnce r).policy = r.policy := by
  unfold drainOnce
  have : ∀ (acts : List Action) (r : Relayer), (acts.foldl (fun r a => r.completeSlot a.slot a.op) r).policy = r.policy := by
    intro acts; induction acts with
    | nil => intro r; rfl
    | cons a as ih => intro r; simp only [List.foldl_cons]; rw [ih]; exact (cfg_complete r a.slot a.op).2.2.2.2
  rw [this]; rfl

theorem drainN_done (r : Relayer) (hpol : r.policy = .consumeWhenAll) (n : Nat) (hn : validCount r < n) :
    (drainN n r).getReady.2 = [] := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    unfold drainN; split
    · assumption
    · rename_i hne
      apply ih _ (by rw [drainOnce_policy]; exact hpol)
      have := drainOnce_decreases r hpol hne; omega

/-- **The end-of-stream drain terminates** (consumeWhenAll): within `nSlots + 1` rounds
nothing is ready any more. -/
theorem drain_terminates (r : Relayer) (hpol : r.policy = .consumeWhenAll) :
    (drainN (r.nSlots + 1) r).getReady.2 = [] :=
  drainN_done r hpol _ (Nat.lt_succ_of_le (validCount_le r))

end DPL
