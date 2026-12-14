import DplLean.DataModel
import DplLean.Basic

/-!
# Lifetimes: expiration handlers and the oldest-possible contract of timers and enumerations

C++ (O2 remote/dev 10d9842c85ca):
* `DeviceSpecHelpers::processInEdgeActions` (DeviceSpecHelpers.cxx:1033-1092): the
  `RouteConfigurator` of each input route by lifetime (`handlers`).  Timeframe, Condition
  and Sporadic routes get none (`default: break`; the Condition case is commented out).
* `LifetimeHelpers::timeDrivenCreation` (LifetimeHelpers.cxx:112-199) and
  `enumDrivenCreation` (:71-110); `uvDrivenCreation` (:255-306, OutOfBand) associates the
  current microsecond and never announces an oldest possible timeslice (not modelled): the creators of Timer and Enumeration/Signal routes.
  Both share `DecongestionService::nextEnumerationTimeslice` and call
  `TimesliceIndex::associate` / `setOldestPossibleInput(next, channel)`.
* `TimesliceIndex::didReceiveData` (TimesliceIndex.cxx:121-139): true when the device has
  no DPL data channel, or one of them has a non-zero oldest possible timeslice.

The contract the relayer model assumes (Model.lean `dataOk` / `oldestOk`): per channel the
oldest possible timeslice never decreases, and nothing is associated below it.  `St.ok`
is a ghost flag that records whether that held on every `setOldestPossibleInput` and
`associate` so far.

* `timer_contract`: with a non-decreasing clock and a device whose `didReceiveData()` is
  true (no DPL data channel, or data already seen), the timer creator keeps the contract.
* `enum_contract`: the enumeration creator always keeps it.
* Finding L1 (`timer_clock_back`): `getCurrentTime()` is `system_clock`; a clock step
  back makes the timer associate a timeslice below the oldest it announced.
* Finding L2 (`timer_dup_decreases`): a device with a timer and DPL inputs that have not
  sent anything yet re-randomises `nextEnumerationTimeslice = now − rand` on every call
  with `timerHasFired` (:130-135); if the current microsecond is already a slot (the duplicate check,
  :165-174) it announces that randomised value, below the last one.
* Finding L3 (`enum_repetitions`): with `repetitions = 2` the same timeslice is associated
  to two slots, which `Relayer.relay` never does (one slot per timeslice). Fixed on
  remote/dev by #16346 (168289c32bf3, in 73f2b83c8f62): `LifetimeFix.enumCallF`; the
  `enumDrivenCreation` here is the code before (e0117406d359 and earlier).
* Finding L4 (`timer_then_enum`): a timer and an enumeration in one device share
  `nextEnumerationTimeslice`: the enumeration continues from the timer's microseconds.
-/

namespace DPL.Data.Life

/-! ## Which lifetime gets which handler -/

inductive Creator where
  | dataDriven | timeDriven | enumDriven | signalDriven | loopEvent | optional
  deriving DecidableEq, Repr
inductive Checker where
  | expireNever | expireAlways | transient | optional
  deriving DecidableEq, Repr

/-- The configurators of DeviceSpecHelpers.cxx:1035-1091 (`none`: no expiration handler). -/
def handlers : Lifetime → Option (Creator × Checker)
  | .outOfBand => some (.loopEvent, .expireAlways)
  | .qa => some (.dataDriven, .expireNever)
  | .timer => some (.timeDriven, .expireAlways)
  | .enumeration => some (.enumDriven, .expireAlways)
  | .signal => some (.signalDriven, .expireAlways)
  | .transient => some (.dataDriven, .transient)
  | .optional => some (.optional, .optional)
  | .timeframe | .condition | .sporadic => none

/-- Lifetimes whose route creates timeslices with no incoming data. -/
def createsTimeslices (l : Lifetime) : Bool :=
  match handlers l with
  | some (.timeDriven, _) | some (.enumDriven, _) | some (.signalDriven, _) | some (.loopEvent, _) => true
  | _ => false

/-- Lifetimes whose slot cell can be filled by the expiration handler instead of data. -/
def canExpire (l : Lifetime) : Bool :=
  match handlers l with
  | some (_, .expireNever) | none => false
  | _ => true

#guard [Lifetime.timeframe, .condition, .qa, .transient, .timer, .enumeration, .signal, .optional, .outOfBand,
  .sporadic].filter createsTimeslices == [.timer, .enumeration, .signal, .outOfBand]
#guard [Lifetime.timeframe, .condition, .qa, .transient, .timer, .enumeration, .signal, .optional, .outOfBand,
  .sporadic].filter canExpire == [.transient, .timer, .enumeration, .signal, .optional, .outOfBand]

/-- `WorkflowHelpers::adjustTopology` (WorkflowHelpers.cxx:668-731), the sporadic part: if
every input that is not a timer is sporadic, and there is one, the Timeframe outputs
become Sporadic. -/
def adjustOutputs (ins : List Lifetime) (outs : List Lifetime) : List Lifetime :=
  let nt := ins.filter (· ≠ .timer)
  if nt.all (· = .sporadic) ∧ nt ≠ [] then outs.map (fun o => if o = .timeframe then .sporadic else o) else outs

theorem adjust_keeps (ins outs : List Lifetime) (h : ∃ l ∈ ins, l ≠ .timer ∧ l ≠ .sporadic) :
    adjustOutputs ins outs = outs := by
  obtain ⟨l, hl, h1, h2⟩ := h
  simp only [adjustOutputs]
  rw [if_neg]
  intro ⟨ha, _⟩
  have := List.all_eq_true.1 ha l (List.mem_filter.2 ⟨hl, by simpa using h1⟩)
  simp [h2] at this

#guard adjustOutputs [.timer] [.timeframe] == [.timeframe]
#guard adjustOutputs [.timer, .sporadic] [.timeframe, .qa] == [.sporadic, .qa]

/-! ## The creators -/

/-- The part of the device state the creators touch. -/
structure St where
  /-- `DecongestionService::nextEnumerationTimeslice` -/
  next : Nat := 0
  /-- the `repetition` counter of an enumeration creator -/
  rep : Nat := 0
  /-- `InputChannelInfo::oldestForChannel` -/
  oldest : Nat → Nat := fun _ => 0
  /-- the timeslices of the valid slots -/
  valid : List Nat := []
  nSlots : Nat := 4
  /-- ghost: the last clock reading -/
  clock : Nat := 0
  /-- ghost: the contract held so far -/
  ok : Bool := true

/-- `TimesliceIndex::setOldestPossibleInput({v}, c)` (only logs a decrease). -/
def setO (s : St) (c v : Nat) : St := { s with oldest := upd s.oldest c v, ok := s.ok && decide (s.oldest c ≤ v) }

/-- `TimesliceIndex::associate(t, slot)` on a free slot, for channel `c`. -/
def assoc (s : St) (c t : Nat) : St := { s with valid := s.valid ++ [t], ok := s.ok && decide (s.oldest c ≤ t) }

/-- The randomisation at the top of `timeDrivenCreation`'s creator (:129-138): when
`nextEnumerationTimeslice == 0` or `!didReceiveData() && timerHasFired`. -/
def timerRand (s : St) (fired didRecv : Bool) (now1 r : Nat) : St :=
  if s.next = 0 ∨ (didRecv = false ∧ fired = true) then { s with next := now1 - r } else s

/-- A new timeslice `t` (= `current`): `replaceLRUWith` takes a free slot (ReplaceUnused)
or answers Wait, then `setOldestPossibleInput(next)` (:177-197). -/
def timerNew (s : St) (c t : Nat) : St :=
  setO (if s.valid.length < s.nSlots then assoc s c t else s) c s.next

/-- The rest of the creator: not fired (:145-149), duplicate `current` (:165-174), new slot. -/
def timerBody (s : St) (c : Nat) (fired : Bool) (now1 now2 : Nat) : St :=
  if fired = false then setO { s with clock := now1 } c s.next
  else if s.valid.contains now2 then setO { s with clock := now2 } c s.next
  else timerNew { s with clock := now2, next := now2 } c now2

/-- `timeDrivenCreation`'s creator for channel `c`: `fired` = `hasTimerFired()`, `didRecv` =
`index.didReceiveData()`, `now1`/`now2` the two `getCurrentTime()` readings (:135 and
:152), `r` the random offset (`0.1·period .. period`). -/
def timerCall (s : St) (c : Nat) (fired didRecv : Bool) (now1 now2 r : Nat) : St :=
  timerBody (timerRand s fired didRecv now1 r) c fired now1 now2

def enumInit (s : St) (first : Nat) : St := if s.next = 0 then { s with next := first } else s

def bump (s : St) (stride maxRep : Nat) : St :=
  if s.rep % maxRep = 0 then { s with next := s.next + stride } else s

/-- A free slot: associate `next`, count the repetition, maybe advance, announce (:84-104). -/
def enumAssoc (s : St) (c stride maxRep : Nat) : St :=
  let s3 := bump { s with rep := s.rep + 1 } stride maxRep
  setO (assoc s3 c s.next) c s3.next

/-- `enumDrivenCreation`'s creator for channel `c` (`first = start + inputTimeslice·step`,
`stride = step·maxInputTimeslices`). -/
def enumCall (s : St) (c first stop stride maxRep : Nat) : St :=
  if (enumInit s first).next > stop then enumInit s first
  else if (enumInit s first).valid.length < (enumInit s first).nSlots then enumAssoc (enumInit s first) c stride maxRep
  else enumInit s first

inductive Op where
  | timer (c : Nat) (fired didRecv : Bool) (now1 now2 r : Nat)
  | enum (c first stop stride maxRep : Nat)
  /-- a slot is consumed (completed and invalidated) -/
  | consume (t : Nat)
  deriving DecidableEq, Repr

def apply (s : St) : Op → St
  | .timer c f d n1 n2 r => timerCall s c f d n1 n2 r
  | .enum c fi st sd mr => enumCall s c fi st sd mr
  | .consume t => { s with valid := s.valid.erase t }

def run (s : St) (ops : List Op) : St := ops.foldl apply s

/-! ## The contract -/

/-- The invariant: contract so far, every channel's oldest ≤ next ≤ last clock reading,
and an uninitialised `next` means nothing was announced. -/
def Inv (s : St) : Prop :=
  s.ok = true ∧ (∀ c, s.oldest c ≤ s.next) ∧ (s.next = 0 → ∀ c, s.oldest c = 0)

theorem setO_inv (s : St) (c : Nat) (h : Inv s) : Inv (setO s c s.next) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [setO, h1, h2 c], ?_, ?_⟩
  · intro c'; simp only [setO, upd]; split
    · exact Nat.le_refl _
    · exact h2 c'
  · intro hz c'; simp only [setO, upd]; split
    · exact hz
    · exact h3 hz c'

theorem assoc_inv (s : St) (c t : Nat) (h : Inv s) (ht : s.oldest c ≤ t) : Inv (assoc s c t) :=
  ⟨by simp [assoc, h.1, ht], h.2.1, h.2.2⟩

theorem rand_inv (s : St) (fired : Bool) (now1 r : Nat) (h : Inv s) (hn : s.next ≤ now1) :
    Inv (timerRand s fired true now1 r) ∧ (timerRand s fired true now1 r).next ≤ now1 ∧
      (timerRand s fired true now1 r).clock = s.clock := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold timerRand
  by_cases hz : s.next = 0
  · rw [if_pos (Or.inl hz)]
    exact ⟨⟨h1, fun c => by simp [h3 hz c], fun _ c => h3 hz c⟩, by simp, rfl⟩
  · rw [if_neg (by simp [hz])]; exact ⟨⟨h1, h2, h3⟩, hn, rfl⟩

theorem timerNew_inv (s : St) (c t : Nat) (h : Inv s) (ht : s.next = t) :
    Inv (timerNew s c t) ∧ (timerNew s c t).next = t ∧ (timerNew s c t).clock = s.clock := by
  unfold timerNew
  by_cases hl : s.valid.length < s.nSlots
  · rw [if_pos hl]
    exact ⟨setO_inv (assoc s c t) c (assoc_inv s c t h (ht ▸ h.2.1 c)), ht, rfl⟩
  · rw [if_neg hl]; exact ⟨setO_inv s c h, ht, rfl⟩

theorem body_inv (s : St) (c : Nat) (fired : Bool) (now1 now2 : Nat) (h : Inv s) (hn : s.next ≤ now1)
    (h12 : now1 ≤ now2) :
    Inv (timerBody s c fired now1 now2) ∧ (timerBody s c fired now1 now2).next ≤ (timerBody s c fired now1 now2).clock := by
  unfold timerBody
  by_cases hf : fired = false
  · rw [if_pos hf]; exact ⟨setO_inv { s with clock := now1 } c h, hn⟩
  · rw [if_neg hf]
    by_cases hd : s.valid.contains now2 = true
    · rw [if_pos hd]; exact ⟨setO_inv { s with clock := now2 } c h, by simp [setO]; omega⟩
    · rw [if_neg hd]
      have hJ : Inv { s with clock := now2, next := now2 } :=
        ⟨h.1, fun c' => show s.oldest c' ≤ now2 from Nat.le_trans (h.2.1 c') (by omega),
         fun hz c' => by
          change now2 = 0 at hz; change s.oldest c' = 0; have := h.2.1 c'; omega⟩
      obtain ⟨a, b, d⟩ := timerNew_inv { s with clock := now2, next := now2 } c now2 hJ rfl
      exact ⟨a, by rw [b, d]; exact Nat.le_refl _⟩

/-- **Timers keep the contract** when the clock does not go back and `didReceiveData()`. -/
theorem timer_inv (s : St) (c : Nat) (fired : Bool) (now1 now2 r : Nat) (h : Inv s) (hc : s.next ≤ s.clock)
    (h1 : s.clock ≤ now1) (h12 : now1 ≤ now2) :
    Inv (timerCall s c fired true now1 now2 r) ∧
      (timerCall s c fired true now1 now2 r).next ≤ (timerCall s c fired true now1 now2 r).clock := by
  obtain ⟨a, b, -⟩ := rand_inv s fired now1 r h (by omega)
  exact body_inv _ c fired now1 now2 a b h12

/-- **Enumerations keep the contract.** -/
theorem enum_inv (s : St) (c first stop stride maxRep : Nat) (h : Inv s) :
    Inv (enumCall s c first stop stride maxRep) := by
  have hI1 : Inv (enumInit s first) := by
    obtain ⟨h1, h2, h3⟩ := h
    unfold enumInit
    by_cases hz : s.next = 0
    · rw [if_pos hz]; exact ⟨h1, fun c => by simp [h3 hz c], fun _ c => h3 hz c⟩
    · rw [if_neg hz]; exact ⟨h1, h2, h3⟩
  unfold enumCall
  split
  · exact hI1
  · split
    · generalize enumInit s first = s1 at hI1 ⊢
      obtain ⟨g1, g2, g3⟩ := hI1
      have hn : s1.next ≤ (bump { s1 with rep := s1.rep + 1 } stride maxRep).next := by
        unfold bump; split <;> simp
      have hA : Inv (assoc (bump { s1 with rep := s1.rep + 1 } stride maxRep) c s1.next) := by
        have hb : (bump { s1 with rep := s1.rep + 1 } stride maxRep).oldest = s1.oldest ∧
            (bump { s1 with rep := s1.rep + 1 } stride maxRep).ok = s1.ok := by
          unfold bump; split <;> simp
        refine ⟨?_, ?_, ?_⟩
        · show ((bump _ stride maxRep).ok && decide ((bump _ stride maxRep).oldest c ≤ s1.next)) = true
          rw [hb.1, hb.2, g1]; simp [g2 c]
        · intro c'; simp only [assoc, hb.1]; exact Nat.le_trans (g2 c') hn
        · intro hz c'; simp only [assoc, hb.1] at hz ⊢; have := g2 c'; omega
      exact setO_inv _ c hA
    · exact hI1

theorem consume_inv (s : St) (t : Nat) (h : Inv s) : Inv { s with valid := s.valid.erase t } := h

/-- A device whose timer calls all see `didReceiveData()` and a non-decreasing clock. -/
def GoodOp (s : St) : Op → Prop
  | .timer _ _ didRecv now1 now2 _ => didRecv = true ∧ s.clock ≤ now1 ∧ now1 ≤ now2
  | _ => True

def Good (s : St) : List Op → Prop
  | [] => True
  | o :: os => GoodOp s o ∧ Good (apply s o) os

/-- `next ≤ clock` is kept by timers (enumerations do not read the clock). -/
def Clk (s : St) : Prop := s.next ≤ s.clock

/-- **The contract** for every sequence of timer calls (monotone clock, `didReceiveData`)
and consumptions, from the initial state. -/
theorem timer_contract (ops : List Op) (hops : ∀ o ∈ ops, (∃ c f n1 n2 r, o = .timer c f true n1 n2 r) ∨ ∃ t, o = .consume t)
    (hg : Good {} ops) : (run {} ops).ok = true := by
  suffices ∀ s, Inv s → Clk s → (∀ o ∈ ops, (∃ c f n1 n2 r, o = .timer c f true n1 n2 r) ∨ ∃ t, o = .consume t) →
      Good s ops → Inv (run s ops) from (this {} ⟨rfl, by simp, by simp⟩ (by simp [Clk]) hops hg).1
  clear hops hg
  induction ops with
  | nil => intro s h _ _ _; exact h
  | cons o os ih =>
    intro s hI hC hops hg
    simp only [run, List.foldl_cons]
    rcases hops o (by simp) with ⟨c, f, n1, n2, r, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨⟨-, hc1, h12⟩, hg'⟩ := hg
      obtain ⟨a, b⟩ := timer_inv s c f n1 n2 r hI hC hc1 h12
      exact ih _ a b (fun o h => hops o (by simp [h])) hg'
    · exact ih _ (consume_inv s t hI) hC (fun o h => hops o (by simp [h])) hg.2

/-- Enumerations alone (and consumptions) always keep the contract. -/
theorem enum_contract (ops : List Op) (hops : ∀ o ∈ ops, (∃ c fi st sd mr, o = .enum c fi st sd mr) ∨ ∃ t, o = .consume t) :
    (run {} ops).ok = true := by
  suffices ∀ s, Inv s → Inv (run s ops) from (this {} ⟨rfl, by simp, by simp⟩).1
  induction ops with
  | nil => intro s h; exact h
  | cons o os ih =>
    intro s hI
    simp only [run, List.foldl_cons]
    apply ih (fun o h => hops o (by simp [h]))
    rcases hops o (by simp) with ⟨c, fi, st, sd, mr, rfl⟩ | ⟨t, rfl⟩
    · exact enum_inv s c fi st sd mr hI
    · exact consume_inv s t hI

/-! ## Findings -/

/-- **L1**: the clock steps back from 1000 to 900 µs (`system_clock`): the timer associates
900 after announcing 1000. -/
theorem timer_clock_back :
    (run {} [.timer 0 true true 1000 1000 100, .timer 0 true true 900 900 100]).ok = false := by decide

/-- **L2**: a device with DPL inputs that have sent nothing (`didReceiveData() == false`):
two calls in the same microsecond with the timer fired; the second re-randomises
`next` to 1000 − 100 and, finding slot 1000 already there, announces 900 after 1000. -/
theorem timer_dup_decreases :
    (run {} [.timer 0 true false 1000 1000 100, .timer 0 true false 1000 1000 100]).ok = false ∧
    (run {} [.timer 0 true true 1000 1000 100, .timer 0 true true 1000 1000 100]).ok = true := by decide

/-- **L3**: `repetitions = 2`: timeslice 5 is associated to two slots. -/
theorem enum_repetitions :
    (run {} [.enum 0 5 100 1 2, .enum 0 5 100 1 2]).valid = [5, 5] := by decide

/-- **L4**: a timer and an enumeration in one device: after the timer fired at 1000000 µs
the enumeration hands out timeslice 1000000. -/
theorem timer_then_enum :
    (run {} [.timer 0 true true 1000000 1000000 100, .enum 1 0 (2^40) 1 1]).valid = [1000000, 1000000] := by decide

end DPL.Data.Life
