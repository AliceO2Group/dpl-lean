import DplLean.Lifetime

/-!
# The fixed timer and enumeration creators (fix for L2 and L3)

Source: O2 remote/dev 0d267ec5d787 plus the session `lifetimefix` changes. The L3 half is
on remote/dev since 73f2b83c8f62: #16346 (head 51e07ba6a560, the same diff as 1711e585444f)
is merged as 168289c32bf3 (`enumDrivenCreation`, LifetimeHelpers.cxx:71-116 there). The L2
half (00a35233b7ba) is not on dev: there the timer is still `Lifetime`'s `timerCall`, so
`Version.fixed` is not the code of dev, its enumeration (`enumCallF`) is. The theorems
about the enumeration alone (`enum_contract_fixed`, `enum_repetitions_fixed`) hold on dev;
`fixed_one_slot` is stated for both fixes together.

* L2, 00a35233b7ba "DPL: keep the oldest possible timeslice of a timer monotonic": the randomisation of
  `LifetimeHelpers::timeDrivenCreation` (LifetimeHelpers.cxx:129-138) no longer lowers
  `nextEnumerationTimeslice`, it takes `std::max(nextEnumerationTimeslice, now - random)`
  (`timerRandF`).  `next` is the oldest timeslice the timer can still create, so a value
  below the one already announced carries no information; the random offset of the
  timer period itself is unchanged.
* L3, 1711e585444f "DPL: hand out one repetition of an enumeration at a time": the creator of
  `LifetimeHelpers::enumDrivenCreation` (:71-110) waits (returns an invalid slot) while a
  valid slot already holds `nextEnumerationTimeslice` (`enumCallF`).  The repetitions keep
  the same timeslice (the design of #7267: "repetitions entries with the same startTime"),
  but are relayed one after the other, so one timeslice is never in two slots.

`Version.current` is the behaviour of `Lifetime` (`apply`), `Version.fixed` the fixed one.

* `timer_contract_fixed`: with a non-decreasing clock the fixed timer keeps the contract,
  whatever `didReceiveData()` says (the `didRecv = true` hypothesis of `timer_contract`
  is gone; the clock one stays, see L1).
* `enum_contract_fixed`: the fixed enumeration still always keeps it.
* `fixed_one_slot`: with the fix, for every sequence of timer calls, enumeration calls and
  consumptions, no timeslice is ever in two valid slots (`valid.Nodup`), the one-slot-per-
  timeslice property of `Relayer.relay`.  `current_two_slots`: not so before (L3).
* `timer_dup_fixed`, `enum_repetitions_fixed`: the L2 and L3 traces under the fix.
-/

namespace DPL.Data.Life

inductive Version | current | fixed
  deriving DecidableEq, Repr

/-- L2 fix: `next = std::max(next, now − r)` in the randomisation. -/
def timerRandF (s : St) (fired didRecv : Bool) (now1 r : Nat) : St :=
  if s.next = 0 ∨ (didRecv = false ∧ fired = true) then { s with next := max s.next (now1 - r) } else s

def timerCallF (s : St) (c : Nat) (fired didRecv : Bool) (now1 now2 r : Nat) : St :=
  timerBody (timerRandF s fired didRecv now1 r) c fired now1 now2

/-- L3 fix: nothing is created while a valid slot holds `next`. -/
def enumCallF (s : St) (c first stop stride maxRep : Nat) : St :=
  if (enumInit s first).valid.contains (enumInit s first).next then enumInit s first
  else enumCall s c first stop stride maxRep

def step : Version → St → Op → St
  | .current, s, o => apply s o
  | .fixed, s, .timer c f d n1 n2 r => timerCallF s c f d n1 n2 r
  | .fixed, s, .enum c fi st sd mr => enumCallF s c fi st sd mr
  | .fixed, s, .consume t => apply s (.consume t)

def runV (v : Version) (s : St) (ops : List Op) : St := ops.foldl (step v) s

theorem runV_current (s : St) (ops : List Op) : runV .current s ops = run s ops := rfl

/-! ## The oldest-possible contract -/

theorem randF_inv (s : St) (fired didRecv : Bool) (now1 r : Nat) (h : Inv s) (hn : s.next ≤ now1) :
    Inv (timerRandF s fired didRecv now1 r) ∧ (timerRandF s fired didRecv now1 r).next ≤ now1 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold timerRandF
  split
  · refine ⟨⟨h1, fun c => Nat.le_trans (h2 c) (Nat.le_max_left _ _), fun hz c => h3 ?_ c⟩, ?_⟩
    · have := Nat.le_max_left s.next (now1 - r); simp only at hz; omega
    · simp only; omega
  · exact ⟨⟨h1, h2, h3⟩, hn⟩

theorem timerF_inv (s : St) (c : Nat) (fired didRecv : Bool) (now1 now2 r : Nat) (h : Inv s) (hc : s.next ≤ s.clock)
    (h1 : s.clock ≤ now1) (h12 : now1 ≤ now2) :
    Inv (timerCallF s c fired didRecv now1 now2 r) ∧
      (timerCallF s c fired didRecv now1 now2 r).next ≤ (timerCallF s c fired didRecv now1 now2 r).clock := by
  obtain ⟨a, b⟩ := randF_inv s fired didRecv now1 r h (by omega)
  exact body_inv _ c fired now1 now2 a b h12

/-- A non-decreasing clock: the only condition left on the fixed timer. -/
def ClockOk (s : St) : Op → Prop
  | .timer _ _ _ now1 now2 _ => s.clock ≤ now1 ∧ now1 ≤ now2
  | _ => True

def GoodV (v : Version) (s : St) : List Op → Prop
  | [] => True
  | o :: os => ClockOk s o ∧ GoodV v (step v s o) os

/-- **The fixed timer keeps the contract** for every sequence of timer calls and
consumptions with a non-decreasing clock, with or without data received. -/
theorem timer_contract_fixed (ops : List Op)
    (hops : ∀ o ∈ ops, (∃ c f d n1 n2 r, o = .timer c f d n1 n2 r) ∨ ∃ t, o = .consume t)
    (hg : GoodV .fixed {} ops) : (runV .fixed {} ops).ok = true := by
  suffices ∀ s, Inv s → Clk s → (∀ o ∈ ops, (∃ c f d n1 n2 r, o = .timer c f d n1 n2 r) ∨ ∃ t, o = .consume t) →
      GoodV .fixed s ops → Inv (runV .fixed s ops) from (this {} ⟨rfl, by simp, by simp⟩ (by simp [Clk]) hops hg).1
  clear hops hg
  induction ops with
  | nil => intro s h _ _ _; exact h
  | cons o os ih =>
    intro s hI hC hops hg
    simp only [runV, List.foldl_cons]
    rcases hops o (by simp) with ⟨c, f, d, n1, n2, r, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨⟨hc1, h12⟩, hg'⟩ := hg
      obtain ⟨a, b⟩ := timerF_inv s c f d n1 n2 r hI hC hc1 h12
      exact ih _ a b (fun o h => hops o (by simp [h])) hg'
    · exact ih _ (consume_inv s t hI) hC (fun o h => hops o (by simp [h])) hg.2

theorem enumF_inv (s : St) (c first stop stride maxRep : Nat) (h : Inv s) :
    Inv (enumCallF s c first stop stride maxRep) := by
  unfold enumCallF
  split
  · obtain ⟨h1, h2, h3⟩ := h
    unfold enumInit
    split
    · rename_i hz; exact ⟨h1, fun c => by simp [h3 hz c], fun _ c => h3 hz c⟩
    · exact ⟨h1, h2, h3⟩
  · exact enum_inv s c first stop stride maxRep h

/-- **The fixed enumeration still keeps the contract.** -/
theorem enum_contract_fixed (ops : List Op)
    (hops : ∀ o ∈ ops, (∃ c fi st sd mr, o = .enum c fi st sd mr) ∨ ∃ t, o = .consume t) :
    (runV .fixed {} ops).ok = true := by
  suffices ∀ s, Inv s → Inv (runV .fixed s ops) from (this {} ⟨rfl, by simp, by simp⟩).1
  induction ops with
  | nil => intro s h; exact h
  | cons o os ih =>
    intro s hI
    simp only [runV, List.foldl_cons]
    apply ih (fun o h => hops o (by simp [h]))
    rcases hops o (by simp) with ⟨c, fi, st, sd, mr, rfl⟩ | ⟨t, rfl⟩
    · exact enumF_inv s c fi st sd mr hI
    · exact consume_inv s t hI

/-! ## One slot per timeslice -/

theorem nodup_snoc {l : List Nat} {t : Nat} (h : l.Nodup) (ht : t ∉ l) : (l ++ [t]).Nodup := by
  rw [List.nodup_append]; simpa using ⟨h, fun a ha he => ht (he ▸ ha)⟩

theorem setO_valid (s : St) (c v : Nat) : (setO s c v).valid = s.valid := rfl

theorem timerNew_nodup (s : St) (c t : Nat) (h : s.valid.Nodup) (ht : t ∉ s.valid) :
    (timerNew s c t).valid.Nodup := by
  unfold timerNew; rw [setO_valid]; split
  · exact nodup_snoc h ht
  · exact h

theorem timerBody_nodup (s : St) (c : Nat) (fired : Bool) (now1 now2 : Nat) (h : s.valid.Nodup) :
    (timerBody s c fired now1 now2).valid.Nodup := by
  unfold timerBody
  split
  · exact h
  · split
    · exact h
    · rename_i hd
      exact timerNew_nodup _ c now2 h (by simpa using hd)

theorem timerRandF_valid (s : St) (fired didRecv : Bool) (now1 r : Nat) :
    (timerRandF s fired didRecv now1 r).valid = s.valid := by
  unfold timerRandF; split <;> rfl

theorem enumInit_valid (s : St) (first : Nat) : (enumInit s first).valid = s.valid := by
  unfold enumInit; split <;> rfl

theorem bump_valid (s : St) (stride maxRep : Nat) : (bump s stride maxRep).valid = s.valid := by
  unfold bump; split <;> rfl

theorem enumF_nodup (s : St) (c first stop stride maxRep : Nat) (h : s.valid.Nodup) :
    (enumCallF s c first stop stride maxRep).valid.Nodup := by
  have h0 : (enumInit s first).valid.Nodup := by rw [enumInit_valid]; exact h
  unfold enumCallF
  split
  · exact h0
  · rename_i hn
    unfold enumCall
    split
    · exact h0
    · split
      · simp only [enumAssoc, setO_valid, assoc, bump_valid]
        exact nodup_snoc h0 (by simpa using hn)
      · exact h0

theorem erase_nodup (l : List Nat) (t : Nat) (h : l.Nodup) : (l.erase t).Nodup :=
  List.Nodup.sublist (List.erase_sublist) h

theorem stepF_nodup (s : St) (o : Op) (h : s.valid.Nodup) : (step .fixed s o).valid.Nodup := by
  cases o with
  | timer c f d n1 n2 r =>
    simp only [step, timerCallF]
    exact timerBody_nodup _ c f n1 n2 (by rw [timerRandF_valid]; exact h)
  | enum c fi st sd mr => exact enumF_nodup s c fi st sd mr h
  | consume t => exact erase_nodup _ t h

/-- **One slot per timeslice** with the fix: timers, enumerations (any `repetitions`) and
consumptions, in any order, never put one timeslice into two valid slots. -/
theorem fixed_one_slot (ops : List Op) : (runV .fixed {} ops).valid.Nodup := by
  suffices ∀ s : St, s.valid.Nodup → (runV .fixed s ops).valid.Nodup from this {} List.nodup_nil
  induction ops with
  | nil => intro s h; exact h
  | cons o os ih => intro s h; exact ih _ (stepF_nodup s o h)

/-- Before the fix (L3): two repetitions of timeslice 5 in two slots. -/
theorem current_two_slots : ¬ (runV .current {} [.enum 0 5 100 1 2, .enum 0 5 100 1 2]).valid.Nodup := by
  decide

/-! ## The findings under the fix -/

/-- **L2 fixed**: the trace of `timer_dup_decreases` keeps the contract; the second call
announces 1000 again. -/
theorem timer_dup_fixed :
    (runV .fixed {} [.timer 0 true false 1000 1000 100, .timer 0 true false 1000 1000 100]).ok = true ∧
    (runV .fixed {} [.timer 0 true false 1000 1000 100, .timer 0 true false 1000 1000 100]).oldest 0 = 1000 := by
  decide

/-- **L3 fixed**: the second repetition of 5 waits for the first to be consumed, then gets
its own slot; the third call moves on to 6 (the `EnumerationRepetitionsUseOneSlotAtATime`
test of test_LifetimeHelpers.cxx). -/
theorem enum_repetitions_fixed :
    (runV .fixed {} [.enum 0 5 100 1 2, .enum 0 5 100 1 2]).valid = [5] ∧
    (runV .fixed {} [.enum 0 5 100 1 2, .enum 0 5 100 1 2, .consume 5, .enum 0 5 100 1 2,
      .enum 0 5 100 1 2]).valid = [5, 6] ∧
    (runV .fixed {} [.enum 0 5 100 1 2, .enum 0 5 100 1 2, .consume 5, .enum 0 5 100 1 2,
      .enum 0 5 100 1 2]).oldest 0 = 6 := by
  decide

/-- L1 is not fixed: a clock step back still breaks the contract. -/
theorem timer_clock_back_fixed :
    (runV .fixed {} [.timer 0 true true 1000 1000 100, .timer 0 true true 900 900 100]).ok = false := by decide

end DPL.Data.Life
