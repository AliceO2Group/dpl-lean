import DplLean.OrderedRace

/-!
# Ordered consumption on MT PR 3 (#16376): the race fix, and one model for liveness and safety

**Where this is.** MT PR 3, O2 #16376, merged as the 11 commits 828b3dec855a..97ae25d428d9. "The tip" here
is 38ca3b1fb042, its 10th commit; the 11th, 97ae25d428d9, is the leading-gap fix (`Gate.atInit`,
`OrderedLeadGap`). Line numbers are of 6885e60a93ae (on the PR branch, merged as 38ca3b1fb042: the same lines but DataProcessingDevice.cxx from :2001 on, one further down) unless a revision is named. (First analysed
on the local drafts on 3504e7a8dbca, tip a97fe427eff4: the same patches, and the cited files
are the same.) The commits this file is about:

* ff9dca5c9788 "drop and announce what upstream made old before the dispatch got to it" (the
  port of 107d99854bf1: `Ordered`'s `Ver.fix`);
* f6936991a5b5 "move the next ordered timeslice on from one thread at a time" (the race fix);
* 38ca3b1fb042 "release ordered slots which can never be consumed in order" (08df34fb24f5's
  rule: `OrderedRace`'s `discard`).

**The code at the tip.**

* `DecongestionService::nextTimesliceMutex` (DecongestionService.h:38-40, f6936991a5b5);
* the ordered policy `consumeWhenAllOrdered` (CompletionPolicyHelpers.cxx:179-206) takes it at
  :182 and holds it for the whole check-and-consume: the `Discard` of a slot behind
  `nextTimeslice` (:195-198) and `consumeTimeslice(ref, nextTimeslice++)` (:204). It runs in
  `getReadyToProcess`, inside `tryDispatchComputation` (:2318), on a pool thread;
* `DecongestionService::advanceNextTimeslice` (CommonServices.cxx:595-610) takes it at :601
  and under it loads `nextTimeslice`, stores `max(nextTimeslice, O)`, and, if it moved, runs
  `skipTimeslices` (the `pendingGaps` update) and `rescan`; it returns whether it moved (:609).
  Its callers compute `O` before, outside the lock: `announceOldestPossibleOutput`
  (DataProcessingDevice.cxx:248-268, `updateOldestPossibleOutput` at :254, the call at :266)
  and `decongestionCallbackOrdered` (CommonServices.cxx:612-614, posted by
  `domainInfoUpdated`), both on the loop thread;
* the end-of-stream skip (DataProcessingDevice.cxx:1821-1834) computes the oldest valid slot
  without the lock and calls `advanceNextTimeslice(ref, oldest)`, leaving the drain when it did
  not move (:1832). Before f6936991a5b5 it was `skipTimeslices(std::exchange(nextTimeslice,
  oldest), oldest)` with no lock (ff9dca5c9788 DataProcessingDevice.cxx:1832-1836). The drain is
  in `doHousekeeping` (:1766), which is called from `run_completion` (:271, :313), so on the
  loop thread (as read; the commit message of f6936991a5b5 says "also on a pool thread");
* `postForwarding` of the decongestion service (CommonServices.cxx:685-749) writes
  `nextTimeslice` (:720-721) without the lock, but returns at once (:687) unless
  `isFirstInTopology`, which `init` clears for every device with a Timeframe, QA, Sporadic or
  Optional input (:666-672). The device modelled here has a Timeframe input.

**The model (`PS`, `PStep`).** `OrderedRace`'s device, with the lock as the code has it: the
loop computes `O` (`loopAnnounce`, `asyncRun`, `drainSkip`, each leaving `O` in `reg`), pool
steps (`pick`, `discard`, `complete`) may run before the locked part `advance`, which loads,
maxes, stores and skips as one step; `pick` and `discard` are each one step. `postForwarding` is
the unlocked write of `isFirstInTopology` devices, enabled only with `first = true`; every
theorem here assumes `first = false` (the assumption the code needs: an ordered device which
is first in its topology would race again there).

**Results.**

1. `refine_race_free`: every run of the locked model is mapped by `toRace` (do the pending
   locked advance now) onto a run of `OrderedRace`'s `race = false` model, step by step or by
   stuttering. So `pr3_no_discard` and `pr3_reports_sound` (38ca3b1fb042's release never fires;
   every "data got dropped" report is a real gap) follow from `no_discard` and
   `sc_reports_sound`, now including the end-of-stream skip through `advanceNextTimeslice`.
   The one fact the mapping needs beyond the invariants of `OrderedRace` is that a pool step
   between the computation of `O` and the locked advance cannot make the advance move
   `nextTimeslice` past a slot or behind a consumed timeslice: `O` is at most every slot
   (`SInv.regOk`), so a `pick` in between leaves the advance a no-op on `nextTimeslice`.
2. `pr3_live`, `pr3_no_deadlock`: `toOrdered` (do the pending advance and the queued callbacks
   now) maps the same runs onto `Ordered`'s `Ver.fix` runs, so `Ordered.inv_step` gives its
   invariant, `fix_no_deadlock` the absence of deadlock, and a measure of the locked model
   (`pmu`) termination: under `Progress`, with an upstream as in `fix_live` (`Good 0`), every
   run ends with the channel read, no slot, nothing in flight, and exactly the data sent
   consumed, in order. `pr3_all` states liveness, `no_discard` and sound reports together on
   this one system.
3. The atomicity `Ordered` relied on: its steps never move `nextTimeslice` back
   (`ordered_next_mono`), nor do the locked model's (`pr3_next_mono`); `OrderedRace`'s
   `race = true` model does (`race_next_back`: the store of a stale load writes 2 over 3 after
   2 was consumed), so no such mapping exists for the code before f6936991a5b5, and
   `race_false_report` is what it costs.

**Left out.** As in `Ordered` and `OrderedRace`. Also: the drain's exit when the advance did
not move (here the drain steps only when it moves; leaving early only matters for slots left at
`DataRelayer::clear`, `OrderedGap`), and the post of `decongestionCallbackOrdered` only
while `orderedCompletionPolicyActive` (CommonServices.cxx:811: here the gate is on the advance
itself, :598, which allows more advances than the code).

**The flag (`Gate`, `PS.active`).** `orderedCompletionPolicyActive` is set by the policy
(CompletionPolicyHelpers.cxx:181: `activate`, `pick`) and gates the locked advance (`advanceOff`,
CommonServices.cxx:598) and the drain skip (DataProcessingDevice.cxx:1822). At the tip
(`Gate.tip`) a leading gap hangs the device (`OrderedLeadGap.leadgap_hang`); every result above is
stated for a gate `g ≠ .tip`: fix (a) `Gate.always` (advance even before the policy ran) or fix (b)
`Gate.atInit` (the flag set when the service is created). The proofs need only `Armed` (the
advance is not gated off), which both give from the start and every step keeps. #16376 takes fix
(b): 97ae25d428d9 sets the flag in the decongestion service's `init` to the device's
`CompletionPolicy::ordered` (CommonServices.cxx:680-681 there), which `consumeWhenAllOrdered`
sets (CompletionPolicyHelpers.cxx:207-209 there), so at the head of #16376 the device modelled
here is `Gate.atInit`.
-/

namespace DPL.Ordered.PR3

open DPL.Ordered DPL.Ordered.Race

/-- Where `advanceNextTimeslice` is gated by `orderedCompletionPolicyActive`
(CommonServices.cxx:598, and the post of `decongestionCallbackOrdered` at :811): `tip` as at
38ca3b1fb042 (the flag is set by the policy, CompletionPolicyHelpers.cxx:181, `nextTimeslice`
starts at 0); `always`: fix (a), the advance runs even before the policy is active; `atInit`:
fix (b), the flag is set when the service is created (#16376's 97ae25d428d9). -/
inductive Gate | tip | always | atInit
  deriving DecidableEq, Repr

def Gate.initActive : Gate → Bool
  | .atInit => true
  | _ => false

structure PS where
  chan : List Item
  slots : List Nat
  opi : Nat
  last : Nat
  next : Nat
  fly : Option Nat
  eos : Bool
  /-- `orderedCompletionPolicyActive`. -/
  active : Bool
  /-- `decongestionCallback` + `decongestionCallbackOrdered` posted, with the oldest possible output. -/
  pend : List Nat
  /-- The loop has computed `O` and is about to take the lock in `advanceNextTimeslice(O)`. -/
  reg : Option Nat
  gp : Gaps
  log : List Nat
  discards : List Nat
  deriving DecidableEq, Repr

def PS.oldest (s : PS) : Nat := minL (s.fly.toList ++ s.slots) s.opi

/-- `domainInfoUpdated`: posts the callbacks if the oldest possible output is past the last sent. -/
def onDI (s : PS) : PS := if s.last < s.oldest then { s with pend := s.pend ++ [s.oldest] } else s

/-- The locked part of `advanceNextTimeslice(O)` (CommonServices.cxx:601-609). -/
def adv (s : PS) (O : Nat) : PS :=
  { s with next := max s.next O, reg := none,
           gp := if s.next < max s.next O then s.gp.skip s.next (max s.next O) else s.gp }

inductive PStep (g : Gate) (first : Bool) (K : Nat) : PS → PS → Prop
  | relay (s : PS) (t : Nat) (r : List Item) : s.reg = none → s.chan = .data t :: r → s.slots.length < K →
      PStep g first K s { s with chan := r, slots := s.slots ++ [t] }
  | domainInfo (s : PS) (T : Nat) (r : List Item) : s.reg = none → s.chan = .ann T :: r →
      PStep g first K s (onDI { s with chan := r, opi := T })
  | endOfStream (s : PS) (r : List Item) : s.reg = none → s.chan = .eos :: r →
      PStep g first K s { s with chan := r, eos := true }
  /-- `AsyncQueueHelpers::run`: `decongestionCallback`, then `decongestionCallbackOrdered`
  computes nothing more and calls `advanceNextTimeslice(O)`. -/
  | asyncRun (s : PS) (O : Nat) (r : List Nat) : s.reg = none → s.pend = O :: r →
      PStep g first K s { s with pend := r, last := max s.last O, reg := some O }
  /-- ff9dca5c9788's `announceOldestPossibleOutput`: `O` computed (:254), then the call (:266). -/
  | loopAnnounce (s : PS) : s.reg = none → s.last < s.oldest →
      PStep g first K s { s with last := s.oldest, reg := some s.oldest }
  /-- The end-of-stream skip: the oldest valid slot (:1826-1831), then the call (:1832). -/
  | drainSkip (s : PS) : s.reg = none → s.eos = true → s.fly = none → s.slots ≠ [] →
      s.next < lmin s.slots → s.active = true → PStep g first K s { s with reg := some (lmin s.slots) }
  /-- Under `nextTimesliceMutex`: load, max, store, `skipTimeslices`. -/
  | advance (s : PS) (O : Nat) : s.reg = some O → (g = .always ∨ s.active = true) → PStep g first K s (adv s O)
  /-- `advanceNextTimeslice` before the policy ever ran: returns at once (CommonServices.cxx:598;
  for `domainInfoUpdated` the ordered callback is not even posted, :811). -/
  | advanceOff (s : PS) (O : Nat) : s.reg = some O → g ≠ .always → s.active = false →
      PStep g first K s { s with reg := none }
  /-- Pool thread, the policy looks at a slot (`Retry`) and sets `orderedCompletionPolicyActive`
  (CompletionPolicyHelpers.cxx:181). -/
  | activate (s : PS) : s.active = false → s.slots ≠ [] → PStep g first K s { s with active := true }
  /-- Pool thread, the policy under `nextTimesliceMutex`: consume the slot of `nextTimeslice`. -/
  | pick (s : PS) : s.fly = none → s.next ∈ s.slots →
      PStep g first K s { s with
        slots := s.slots.erase s.next, fly := some s.next, next := s.next + 1,
        log := s.log ++ [s.next], gp := s.gp.consume s.next, active := true }
  /-- Pool thread, the policy under `nextTimesliceMutex`: 38ca3b1fb042's release (:195-198). -/
  | discard (s : PS) (x : Nat) : s.fly = none → x ∈ s.slots → x < s.next →
      PStep g first K s { s with slots := s.slots.erase x, discards := s.discards ++ [x] }
  | complete (s : PS) (f : Nat) : s.fly = some f → PStep g first K s { s with fly := none }
  /-- `postForwarding` of an `isFirstInTopology` device: no lock (CommonServices.cxx:720-721). -/
  | postForwarding (s : PS) : first = true → PStep g first K s { s with next := max s.next s.oldest }

inductive PReach (g : Gate) (first : Bool) (K : Nat) : PS → PS → Prop
  | refl (s : PS) : PReach g first K s s
  | tail (s t u : PS) : PReach g first K s t → PStep g first K t u → PReach g first K s u

def pinit (g : Gate) (sc : List Item) : PS :=
  { chan := sc, slots := [], opi := 0, last := 0, next := 0, fly := none, eos := false,
    active := g.initActive, pend := [],
    reg := none, gp := { g0 := none, g1 := none, reports := [] }, log := [], discards := [] }

/-! ## The map onto `OrderedRace`, `race = false` -/

def toR (s : PS) : RS :=
  { chan := s.chan, slots := s.slots, opi := s.opi, last := s.last, next := s.next, fly := s.fly,
    eos := s.eos, pend := s.pend, reg := none, gp := s.gp, log := s.log, discards := s.discards }

/-- Do the pending locked advance now. -/
def toRace (s : PS) : RS :=
  match s.reg with
  | none => toR s
  | some O => finishAdv (toR s) s.next O

theorem toRace_none {s : PS} (h : s.reg = none) : toRace s = toR s := by simp [toRace, h]
theorem toRace_some {s : PS} {O : Nat} (h : s.reg = some O) : toRace s = finishAdv (toR s) s.next O := by
  simp [toRace, h]

theorem finishAdv_noop (s : PS) (O : Nat) (h : O ≤ s.next) : finishAdv (toR s) s.next O = toR s := by
  have : max s.next O = s.next := by omega
  simp [finishAdv, toR, this]

theorem toRace_noop {s : PS} (h : ∀ O, s.reg = some O → O ≤ s.next) : toRace s = toR s := by
  cases hr : s.reg with
  | none => exact toRace_none hr
  | some O => rw [toRace_some hr]; exact finishAdv_noop s O (h O hr)

theorem toRace_next (s : PS) : s.next ≤ (toRace s).next := by
  cases hr : s.reg with
  | none => rw [toRace_none hr]; exact Nat.le_refl _
  | some O => rw [toRace_some hr]; show s.next ≤ max s.next O; exact Nat.le_max_left _ _

theorem toRace_fields (s : PS) : (toRace s).chan = s.chan ∧ (toRace s).slots = s.slots ∧
    (toRace s).log = s.log ∧ (toRace s).discards = s.discards ∧ (toRace s).pend = s.pend ∧
    (toRace s).eos = s.eos := by
  cases hr : s.reg with
  | none => rw [toRace_none hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some O => rw [toRace_some hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Gaps.skip_reports (g : Gaps) (a b : Nat) : (g.skip a b).reports = g.reports := by
  have hm : ∀ (g : Gaps) t, (g.mark t).reports = g.reports := by
    intro g t; unfold Gaps.mark Gaps.put; split
    · rfl
    · split <;> rfl
  unfold Gaps.skip; dsimp only
  split <;> split <;> simp [hm]

theorem toRace_reports (s : PS) : (toRace s).gp.reports = s.gp.reports := by
  cases hr : s.reg with
  | none => rw [toRace_none hr]; rfl
  | some O =>
    rw [toRace_some hr]; simp only [finishAdv]; split
    · exact Gaps.skip_reports _ _ _
    · rfl

theorem toR_onDI (x : PS) : toR (onDI x) = onDomainInfo (toR x) := by
  unfold onDI onDomainInfo
  by_cases h : x.last < x.oldest
  · have h' : (toR x).last < (toR x).oldest := h
    simp only [h, h', ↓reduceIte]; try rfl
  · have h' : ¬ (toR x).last < (toR x).oldest := h
    simp only [h, h', ↓reduceIte]; try rfl

/-- The advance is not gated off: fix (a), or the policy is active. -/
def Armed (g : Gate) (s : PS) : Prop := g = .always ∨ s.active = true

theorem armed_init (g : Gate) (hg : g ≠ .tip) (sc : List Item) : Armed g (pinit g sc) := by
  cases g with
  | tip => exact absurd rfl hg
  | always => exact Or.inl rfl
  | atInit => exact Or.inr rfl

theorem active_step {g : Gate} {f : Bool} {K : Nat} {s s' : PS} (hs : PStep g f K s s')
    (ha : s.active = true) : s'.active = true := by
  cases hs with
  | domainInfo => unfold onDI; split <;> exact ha
  | advance => exact ha
  | pick => rfl
  | activate => rfl
  | _ => exact ha

theorem armed_step {g : Gate} {f : Bool} {K : Nat} {s s' : PS} (ha : Armed g s) (hs : PStep g f K s s') :
    Armed g s' := by
  rcases ha with h | h
  · exact Or.inl h
  · exact Or.inr (active_step hs h)

/-- What the locked model keeps: `OrderedRace`'s invariant of the mapped state, a computed `O` is
at most every slot, and the advance is not gated off. -/
structure SInv (g : Gate) (s : PS) : Prop where
  rinv : RInv false (toRace s)
  regOk : ∀ O, s.reg = some O → ∀ x ∈ s.slots, O ≤ x
  armed : Armed g s

theorem sinv_init (g : Gate) (hg : g ≠ .tip) (sc : List Item) (h : GoodC 0 sc) : SInv g (pinit g sc) where
  rinv := rinv_init false sc h
  regOk := by simp [pinit]
  armed := armed_init g hg sc

theorem sinv_nextSlots {g : Gate} {s : PS} (h : SInv g s) : ∀ x ∈ s.slots, s.next ≤ x := fun x hx => by
  have h1 := h.rinv.nextSlots x (by rw [(toRace_fields s).2.1]; exact hx)
  exact Nat.le_trans (toRace_next s) h1

theorem sinv_pendSlots {g : Gate} {s : PS} (h : SInv g s) : ∀ O ∈ s.pend, ∀ x ∈ s.slots, O ≤ x := fun O hO x hx => by
  have := h.rinv.pendSlots O (by rw [(toRace_fields s).2.2.2.2.1]; exact hO) x (by rw [(toRace_fields s).2.1]; exact hx)
  exact this

/-- **The refinement step.** A step of the locked model is a step of `race = false` on the
mapped states, or leaves the mapped state as it is. -/
theorem sim_race_free {g : Gate} {K : Nat} {s s' : PS} (h : SInv g s) (hs : PStep g false K s s') :
    RStep false K (toRace s) (toRace s') ∨ toRace s' = toRace s := by
  cases hs with
  | relay t r hr hc hl =>
    left; rw [toRace_none hr, toRace_none (s := { s with chan := r, slots := s.slots ++ [t] }) hr]
    exact RStep.relay (toR s) t r rfl hc hl
  | domainInfo T r hr hc =>
    left
    have hr' : (onDI { s with chan := r, opi := T }).reg = none := by
      unfold onDI; split <;> exact hr
    rw [toRace_none hr, toRace_none hr', toR_onDI]
    exact RStep.domainInfo (toR s) T r rfl hc
  | endOfStream r hr hc =>
    left; rw [toRace_none hr, toRace_none (s := { s with chan := r, eos := true }) hr]
    exact RStep.endOfStream (toR s) r rfl hc
  | asyncRun O r hr hp =>
    left; rw [toRace_none hr, toRace_some (s := { s with pend := r, last := max s.last O, reg := some O }) rfl]
    exact RStep.asyncRun (toR s) O r rfl hp
  | loopAnnounce hr hl =>
    left; rw [toRace_none hr, toRace_some (s := { s with last := s.oldest, reg := some s.oldest }) rfl]
    exact RStep.loopAnnounce (toR s) rfl hl
  | drainSkip hr he hf hne hlt =>
    left; rw [toRace_none hr, toRace_some (s := { s with reg := some (lmin s.slots) }) rfl]
    exact RStep.eosSkip (toR s) rfl he hf hne hlt
  | advance O hr =>
    right; rw [toRace_some hr, toRace_none (s := adv s O) rfl]; rfl
  | advanceOff O hr hg ha => exfalso; rcases h.armed with h1 | h1 <;> simp_all
  | activate ha hne => right; rfl
  | pick hf hm =>
    left
    have hle : ∀ O, s.reg = some O → O ≤ s.next := fun O hO => h.regOk O hO _ hm
    rw [toRace_noop hle, toRace_noop]
    · exact RStep.pick (toR s) hf hm
    · intro O hO; exact Nat.le_succ_of_le (hle O hO)
  | discard x hf hm hlt => exact absurd (sinv_nextSlots h x hm) (by omega)
  | complete f hf =>
    left
    cases hr : s.reg with
    | none =>
      rw [toRace_none hr]; simp only [toRace]
      exact RStep.complete (toR s) f hf
    | some O =>
      rw [toRace_some hr]; simp only [toRace]
      exact RStep.complete _ f hf
  | postForwarding hfirst => cases hfirst

theorem sinv_step {g : Gate} {K : Nat} {s s' : PS} (h : SInv g s) (hs : PStep g false K s s') : SInv g s' := by
  have hrinv : RInv false (toRace s') := by
    rcases sim_race_free h hs with h1 | h1
    · exact rinv_step h.rinv h1
    · rw [h1]; exact h.rinv
  refine ⟨hrinv, ?_, armed_step h.armed hs⟩
  cases hs with
  | relay t r hr hc hl => intro O hO; rw [hr] at hO; cases hO
  | domainInfo T r hr hc =>
    intro O hO
    have : (onDI { s with chan := r, opi := T }).reg = none := by unfold onDI; split <;> exact hr
    rw [this] at hO; cases hO
  | endOfStream r hr hc => intro O hO; rw [hr] at hO; cases hO
  | asyncRun O r hr hp =>
    intro O' hO x hx; simp at hO; subst hO
    exact sinv_pendSlots h O (by simp [hp]) x hx
  | loopAnnounce hr hl =>
    intro O hO x hx; simp at hO; subst hO
    exact minL_le_mem _ _ _ (List.mem_append_right _ hx)
  | drainSkip hr he hf hne hlt =>
    intro O hO x hx; simp at hO; subst hO; exact lmin_le _ x hx
  | advance O hr => intro O' hO; simp [adv] at hO
  | advanceOff O hr => intro O' hO; simp at hO
  | activate => exact h.regOk
  | pick hf hm => intro O hO x hx; exact h.regOk O hO x (List.mem_of_mem_erase hx)
  | discard x hf hm hlt => exact absurd (sinv_nextSlots h x hm) (by omega)
  | complete f hf => exact h.regOk
  | postForwarding hfirst => cases hfirst

theorem sinv_reach {g : Gate} {K : Nat} {s t : PS} (h : SInv g s) (r : PReach g false K s t) : SInv g t := by
  induction r with
  | refl => exact h
  | tail _ _ _ hs ih => exact sinv_step ih hs

theorem RReach.trans' {race K} {s t u : RS} (h1 : RReach race K s t) (h2 : RReach race K t u) :
    RReach race K s u := by
  induction h2 with
  | refl => exact h1
  | tail _ _ _ hs ih => exact .tail _ _ _ ih hs

/-- **Result 1 (refinement).** Every run of the locked model from the start, mapped by
`toRace`, is a run of `OrderedRace`'s `race = false` model (with stuttering). -/
theorem refine_race_free (g : Gate) (hg : g ≠ .tip) (K : Nat) (sc : List Item) (hG : GoodC 0 sc) (s : PS)
    (hr : PReach g false K (pinit g sc) s) : RReach false K (rinit sc) (toRace s) := by
  have key : ∀ t, PReach g false K (pinit g sc) t → SInv g t ∧ RReach false K (rinit sc) (toRace t) := by
    intro t ht
    induction ht with
    | refl => exact ⟨sinv_init g hg sc hG, .refl _⟩
    | tail a b _ hs ih =>
      refine ⟨sinv_step ih.1 hs, ?_⟩
      rcases sim_race_free ih.1 hs with h1 | h1
      · exact .tail _ _ _ ih.2 h1
      · rw [h1]; exact ih.2
  exact (key s hr).2

/-- **Result 1 (safety).** 38ca3b1fb042's release never fires on the locked model, and no slot
is ever behind `nextTimeslice`. -/
theorem pr3_no_discard (g : Gate) (hg : g ≠ .tip) (K : Nat) (sc : List Item) (hG : GoodC 0 sc) (s : PS)
    (hr : PReach g false K (pinit g sc) s) : s.discards = [] ∧ ∀ x ∈ s.slots, ¬ x < s.next := by
  obtain ⟨h1, h2⟩ := no_discard false K sc hG _ (refine_race_free g hg K sc hG s hr)
  have hf := toRace_fields s
  refine ⟨hf.2.2.2.1 ▸ h1, fun x hx hlt => h2 x (hf.2.1 ▸ hx) ?_⟩
  exact Nat.lt_of_lt_of_le hlt (toRace_next s)

/-- **Result 1 (safety).** With the lock, every "data got dropped" report is a real gap: never
consumed, in no slot, not on the channel (and it cannot come later, `GoodC`). -/
theorem pr3_reports_sound (g : Gate) (hg : g ≠ .tip) (K : Nat) (sc : List Item) (hG : GoodC 0 sc) (s : PS)
    (hr : PReach g false K (pinit g sc) s) :
    ∀ x ∈ s.gp.reports, x ∉ s.log ∧ x ∉ s.slots ∧ x ∉ dataOf s.chan := by
  intro x hx
  have h := sc_reports_sound K sc hG _ (refine_race_free g hg K sc hG s hr) x (by rw [toRace_reports]; exact hx)
  have hf := toRace_fields s
  rw [hf.1, hf.2.1, hf.2.2.1] at h
  exact h

/-! ## The map onto `Ordered`, `Ver.fix` -/

def pmax (l : List Nat) : Nat := l.foldr max 0

theorem pmax_append (l : List Nat) (O : Nat) : pmax (l ++ [O]) = max (pmax l) O := by
  induction l with
  | nil => simp [pmax]
  | cons a t ih => simp only [pmax, List.cons_append, List.foldr_cons] at *; rw [ih]; omega

theorem pmax_le (l : List Nat) (b : Nat) (h : ∀ O ∈ l, O ≤ b) : pmax l ≤ b := by
  induction l with
  | nil => simp [pmax]
  | cons a t ih =>
    simp only [pmax, List.foldr_cons]
    have := h a (by simp); have := ih (fun O hO => h O (by simp [hO])); simp only [pmax] at this; omega

/-- Do the pending locked advance and the queued callbacks now (`Ordered` runs them at once). -/
def toOrdered (s : PS) : St :=
  { chan := s.chan, slots := s.slots, opi := s.opi, last := max s.last (pmax s.pend),
    next := max (max s.next (s.reg.getD 0)) (pmax s.pend), fly := s.fly, eos := s.eos, log := s.log }

theorem toOrdered_init (g : Gate) (sc : List Item) : toOrdered (pinit g sc) = init sc := by
  simp [toOrdered, pinit, init, pmax]

/-- The pending advances are at most every slot. -/
def Below (s : PS) : Prop := (∀ O ∈ s.pend, ∀ x ∈ s.slots, O ≤ x) ∧ (∀ O, s.reg = some O → ∀ x ∈ s.slots, O ≤ x)

theorem below_of_sinv {g : Gate} {s : PS} (h : SInv g s) : Below s := ⟨sinv_pendSlots h, h.regOk⟩

theorem toOrdered_next_of_mem {s : PS} (hb : Below s) (hm : s.next ∈ s.slots) :
    (toOrdered s).next = s.next := by
  have h1 : pmax s.pend ≤ s.next := pmax_le _ _ (fun O hO => hb.1 O hO _ hm)
  have h2 : s.reg.getD 0 ≤ s.next := by
    cases hr : s.reg with
    | none => simp
    | some O => simpa using hb.2 O hr _ hm
  simp only [toOrdered]; omega

theorem St.eq_of {a b : St} (h1 : a.chan = b.chan) (h2 : a.slots = b.slots) (h3 : a.opi = b.opi)
    (h4 : a.last = b.last) (h5 : a.next = b.next) (h6 : a.fly = b.fly) (h7 : a.eos = b.eos)
    (h8 : a.log = b.log) : a = b := by
  cases a; cases b; simp_all

theorem toOrdered_onDI (x : PS) (hr : x.reg = none) (hln : (toOrdered x).last ≤ (toOrdered x).next) :
    toOrdered (onDI x) = announce (toOrdered x) := by
  have hO : oldestOut (toOrdered x) = x.oldest := rfl
  simp only [toOrdered] at hln
  rw [hr] at hln; simp only [Option.getD_none] at hln
  unfold onDI announce
  rw [hO]
  by_cases h1 : x.last < x.oldest <;> by_cases h2 : (toOrdered x).last < x.oldest <;>
    simp only [h1, h2, ↓reduceIte] <;> simp only [toOrdered] at h2 ⊢ <;>
    apply St.eq_of <;> simp only [pmax_append, hr, Option.getD_none] <;> omega

/-- **The `Ordered` step.** A step of the locked model is a `Ver.fix` step of `Ordered` on the
mapped states, or leaves the mapped state as it is. -/
theorem sim_ordered {g : Gate} {D : List Nat} {K : Nat} {s s' : PS} (hb : Below s) (ha : Armed g s)
    (hi : Inv D (toOrdered s)) (hs : PStep g false K s s') : Step .fix K (toOrdered s) (toOrdered s') ∨ toOrdered s' = toOrdered s := by
  have hln := hi.lastNext
  cases hs with
  | relay t r hr hc hl => left; exact Step.relay (toOrdered s) t r hc hl
  | domainInfo T r hr hc =>
    left
    rw [toOrdered_onDI { s with chan := r, opi := T } hr hln]
    exact Step.domainInfo (toOrdered s) T r hc
  | endOfStream r hr hc => left; exact Step.endOfStream (toOrdered s) r hc
  | asyncRun O r hr hp =>
    right; apply St.eq_of <;> simp only [toOrdered, hp, hr, pmax, List.foldr_cons, Option.getD_some,
      Option.getD_none] <;> omega
  | loopAnnounce hr hl =>
    have hO : oldestOut (toOrdered s) = s.oldest := rfl
    simp only [toOrdered, hr, Option.getD_none] at hln
    by_cases h2 : (toOrdered s).last < s.oldest
    · left
      have hst := Step.loopAnnounce (K := K) (toOrdered s) rfl (hO ▸ h2)
      have he : announce (toOrdered s) = toOrdered { s with last := s.oldest, reg := some s.oldest } := by
        unfold announce; rw [hO]; simp only [h2, ↓reduceIte]
        simp only [toOrdered] at h2 ⊢
        apply St.eq_of <;> simp only [hr, Option.getD_none, Option.getD_some] <;> omega
      rw [← he]; exact hst
    · right; simp only [toOrdered] at h2 ⊢
      apply St.eq_of <;> simp only [hr, Option.getD_none, Option.getD_some] <;> omega
  | drainSkip hr he hf hne hlt =>
    have hpm : pmax s.pend ≤ lmin s.slots := pmax_le _ _ (fun O hO => hb.1 O hO _ (lmin_mem _ hne))
    by_cases h2 : (toOrdered s).next < lmin s.slots
    · left
      have hst := Step.drainSkip (K := K) (v := .fix) (toOrdered s) he hf hne h2
      have he' : { toOrdered s with next := lmin s.slots } = toOrdered { s with reg := some (lmin s.slots) } := by
        simp only [toOrdered]
        apply St.eq_of <;> simp only [Option.getD_some] <;> omega
      rw [← he']; exact hst
    · right
      have h3 := hi.nextSlots _ (lmin_mem _ hne)
      have e1 : (toOrdered s).next = max s.next (pmax s.pend) := by simp [toOrdered, hr]
      rw [e1] at h2 h3
      apply St.eq_of <;> simp only [toOrdered, hr, Option.getD_none, Option.getD_some] <;> omega
  | advance O hr =>
    right; simp only [toOrdered, adv]
    apply St.eq_of <;> simp only [hr, Option.getD_none, Option.getD_some] <;> omega
  | advanceOff O hr hg hna => exfalso; rcases ha with h1 | h1 <;> simp_all
  | activate => right; rfl
  | pick hf hm =>
    left
    have hn := toOrdered_next_of_mem hb hm
    have hst := Step.pick (v := .fix) (K := K) (toOrdered s) hf (hn ▸ hm)
    have he : { toOrdered s with
          slots := s.slots.erase (toOrdered s).next, fly := some (toOrdered s).next,
          next := (toOrdered s).next + 1, log := s.log ++ [(toOrdered s).next] } =
        toOrdered { s with
          slots := s.slots.erase s.next, fly := some s.next, next := s.next + 1,
          log := s.log ++ [s.next], gp := s.gp.consume s.next, active := true } := by
      rw [hn]
      have h1 : pmax s.pend ≤ s.next := pmax_le _ _ (fun O hO => hb.1 O hO _ hm)
      have h2 : s.reg.getD 0 ≤ s.next := by
        cases hr : s.reg with
        | none => simp
        | some O => simpa using hb.2 O hr _ hm
      apply St.eq_of <;> simp only [toOrdered] <;> omega
    rw [← he]; exact hst
  | discard x hf hm hlt =>
    exfalso; have := hi.nextSlots x hm; simp only [toOrdered] at this; omega
  | complete f hf => left; exact Step.complete (toOrdered s) f hf
  | postForwarding hfirst => cases hfirst

/-- Both invariants. -/
structure PInv (g : Gate) (D : List Nat) (s : PS) : Prop where
  sinv : SInv g s
  oinv : Inv D (toOrdered s)

theorem pinv_step {g : Gate} {D : List Nat} {K : Nat} {s s' : PS} (h : PInv g D s) (hs : PStep g false K s s') :
    PInv g D s' := by
  refine ⟨sinv_step h.sinv hs, ?_⟩
  rcases sim_ordered (below_of_sinv h.sinv) h.sinv.armed h.oinv hs with h1 | h1
  · exact inv_step h.oinv h1
  · rw [h1]; exact h.oinv

theorem good_goodC : ∀ (lo : Nat) (l : List Item), Good lo l → GoodC lo l
  | _, [], h => h.elim
  | _, .eos :: r, h => by simp only [Good] at h; subst h; trivial
  | _, .ann _ :: r, h => ⟨h.1, good_goodC _ r h.2⟩
  | _, .data _ :: r, h => ⟨h.1, good_goodC _ r h.2.2⟩

theorem pinv_init (g : Gate) (hg : g ≠ .tip) (sc : List Item) (h : Good 0 sc) : PInv g (dataOf sc) (pinit g sc) :=
  ⟨sinv_init g hg sc (good_goodC 0 sc h), toOrdered_init g sc ▸ inv_init sc h⟩

/-! ## Liveness of the locked model -/

def PDead (g : Gate) (K : Nat) (s : PS) : Prop := ∀ s', ¬ PStep g false K s s'

def PFinal (s : PS) : Prop := s.chan = [] ∧ s.slots = [] ∧ s.fly = none

/-- **Result 2 (no deadlock).** A reachable state of the locked model in which nothing can
happen is final: nothing pending, and `Ordered`'s `fix_no_deadlock` on the mapped state. -/
theorem pr3_no_deadlock {g : Gate} {D : List Nat} {K : Nat} {s : PS} (hK : 1 ≤ K) (h : PInv g D s) (hd : PDead g K s) :
    PFinal s ∧ s.reg = none ∧ s.pend = [] := by
  have hr : s.reg = none := by
    cases hr : s.reg with
    | none => rfl
    | some O => exact absurd (PStep.advance s O hr h.sinv.armed) (hd _)
  have hp : s.pend = [] := by
    cases hp : s.pend with
    | nil => rfl
    | cons O r => exact absurd (PStep.asyncRun s O r hr hp) (hd _)
  have hn : (toOrdered s).next = s.next := by simp [toOrdered, hr, hp, pmax]
  have hl : (toOrdered s).last = s.last := by simp [toOrdered, hp, pmax]
  have hod : Dead .fix K (toOrdered s) := by
    intro s' hs
    cases hs with
    | relay t r hc hl' => exact hd _ (PStep.relay s t r hr hc hl')
    | domainInfo T r hc => exact hd _ (PStep.domainInfo s T r hr hc)
    | endOfStream r hc => exact hd _ (PStep.endOfStream s r hr hc)
    | pick hf hm => rw [hn] at hm; exact hd _ (PStep.pick s hf hm)
    | complete f hf => exact hd _ (PStep.complete s f hf)
    | loopAnnounce _ hlt => rw [hl] at hlt; exact hd _ (PStep.loopAnnounce s hr hlt)
    | drainSkip he hf hne hlt =>
      rw [hn] at hlt
      cases hact : s.active with
      | false => exact hd _ (PStep.activate s hact hne)
      | true => exact hd _ (PStep.drainSkip s hr he hf hne hlt hact)
  obtain ⟨h1, h2, h3⟩ := fix_no_deadlock hK h.oinv hod
  exact ⟨⟨h1, h2, h3⟩, hr, hp⟩

/-- The measure of the locked model: (channel, slots, flight, queued callbacks; oldest-possible
headroom; skip headroom; the pending locked advance). -/
def pmu (s : PS) : Nat × Nat × Nat × Nat :=
  (3 * s.chan.length + 2 * s.slots.length + (if s.fly.isSome then 1 else 0) + 2 * s.pend.length +
     (if s.active then 0 else 1),
   s.opi - s.last, lmin s.slots - max s.next (s.reg.getD 0), if s.reg.isSome then 1 else 0)

def PLt : Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

theorem pLt_wf : WellFounded PLt :=
  (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩
    (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩))).wf

theorem pstep_dec {g : Gate} {K : Nat} {s s' : PS} (ha : Armed g s) (hs : PStep g false K s s') :
    PLt (pmu s') (pmu s) := by
  cases hs with
  | relay t r hr hc hl => apply Prod.Lex.left; simp [hc]; omega
  | domainInfo T r hr hc =>
    apply Prod.Lex.left; unfold onDI; split <;> simp [hc] <;> omega
  | endOfStream r hr hc => apply Prod.Lex.left; simp [hc]
  | asyncRun O r hr hp => apply Prod.Lex.left; simp [hp]
  | loopAnnounce hr hl =>
    have : s.oldest ≤ s.opi := minL_le_d _ _
    simp only [pmu, PLt]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
  | drainSkip hr he hf hne hlt =>
    simp only [pmu, PLt, hr]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ (by simp; omega)))
  | advance O hr =>
    simp only [pmu, PLt, adv, hr]
    exact Prod.Lex.right _ (Prod.Lex.right _ (by
      have e : max (max s.next O) ((none : Option Nat).getD 0) = max s.next (Option.getD (some O) 0) := by simp
      rw [e]; exact Prod.Lex.right _ (by simp)))
  | advanceOff O hr hg hna => exfalso; rcases ha with h1 | h1 <;> simp_all
  | activate hna hne => apply Prod.Lex.left; simp [hna]
  | pick hf hm =>
    apply Prod.Lex.left
    have := List.length_erase_of_mem hm
    have : 0 < s.slots.length := List.length_pos_of_mem hm
    cases hact : s.active <;> simp [hf] <;> omega
  | discard x hf hm hlt =>
    apply Prod.Lex.left
    have := List.length_erase_of_mem hm
    have : 0 < s.slots.length := List.length_pos_of_mem hm
    simp; omega
  | complete f hf => apply Prod.Lex.left; simp [hf]
  | postForwarding hfirst => cases hfirst

def PRun (g : Gate) (K : Nat) (r : Nat → PS) : Prop := ∀ n, PStep g false K (r n) (r (n + 1)) ∨ r (n + 1) = r n

/-- As `Ordered.Progress`: no stopping while a step is enabled. -/
def PProgress (g : Gate) (K : Nat) (r : Nat → PS) : Prop :=
  ∀ n, (∃ s', PStep g false K (r n) s') → ∃ m, n ≤ m ∧ PStep g false K (r m) (r (m + 1))

theorem pfirst_step {g : Gate} {K : Nat} {r : Nat → PS} (hr : PRun g K r) :
    ∀ (d k : Nat), PStep g false K (r (k + d)) (r (k + d + 1)) →
      ∃ m, k ≤ m ∧ r m = r k ∧ PStep g false K (r m) (r (m + 1))
  | 0, k, h => ⟨k, Nat.le_refl _, rfl, h⟩
  | d + 1, k, h => by
    rcases hr k with hs | he
    · exact ⟨k, Nat.le_refl _, rfl, hs⟩
    · obtain ⟨m, hm, hmr, hms⟩ := pfirst_step hr d (k + 1) (by
        have e1 : k + 1 + d = k + (d + 1) := by omega
        rw [e1]; exact h)
      exact ⟨m, by omega, hmr.trans he, hms⟩

theorem pinv_run {g : Gate} {D : List Nat} {K : Nat} {r : Nat → PS} (hr : PRun g K r) (h0 : PInv g D (r 0)) :
    ∀ n, PInv g D (r n)
  | 0 => h0
  | n + 1 => by
    rcases hr n with hs | he
    · exact pinv_step (pinv_run hr h0 n) hs
    · rw [he]; exact pinv_run hr h0 n

theorem pr3_live_aux {g : Gate} {D : List Nat} {K : Nat} {r : Nat → PS} (hK : 1 ≤ K) (hr : PRun g K r)
    (hp : PProgress g K r) (hi : ∀ n, PInv g D (r n)) (n : Nat) : ∃ k, PFinal (r k) := by
  induction hmu : pmu (r n) using pLt_wf.induction generalizing n with
  | _ x ih =>
    by_cases hd : PDead g K (r n)
    · exact ⟨n, (pr3_no_deadlock hK (hi n) hd).1⟩
    · have : ∃ s', PStep g false K (r n) s' := Classical.byContradiction fun hn => hd fun s' hs => hn ⟨s', hs⟩
      obtain ⟨m₀, hm₀, hs₀⟩ := hp n this
      obtain ⟨m, _, hmr, hms⟩ := pfirst_step hr (m₀ - n) n (by rw [Nat.add_sub_cancel' hm₀]; exact hs₀)
      have hlt : PLt (pmu (r (m + 1))) x := by rw [← hmu, ← hmr]; exact pstep_dec (hmr ▸ (hi n).sinv.armed) hms
      exact ih _ hlt (m + 1) rfl

/-- **Result 2 (liveness).** On the locked model, with an upstream as in `Ordered.fix_live`,
every run under `PProgress` reaches the end: channel read, no slot, nothing in flight, and
exactly the data sent consumed, in order. -/
theorem pr3_live (g : Gate) (hg : g ≠ .tip) (sc : List Item) (hG : Good 0 sc) (K : Nat) (hK : 1 ≤ K)
    (r : Nat → PS) (h0 : r 0 = pinit g sc) (hr : PRun g K r) (hp : PProgress g K r) :
    ∃ n, PFinal (r n) ∧ (r n).log = dataOf sc := by
  have hi : ∀ n, PInv g (dataOf sc) (r n) := pinv_run hr (h0 ▸ pinv_init g hg sc hG)
  obtain ⟨n, hf⟩ := pr3_live_aux hK hr hp hi 0
  refine ⟨n, hf, ?_⟩
  have := (hi n).oinv.logD
  simp only [toOrdered] at this
  rw [hf.1, hf.2.1] at this
  simpa [dataOf] using this

theorem preach_run {g : Gate} {K : Nat} {r : Nat → PS} (hr : PRun g K r) (s0 : PS) (h0 : r 0 = s0) :
    ∀ n, PReach g false K s0 (r n)
  | 0 => h0 ▸ .refl _
  | n + 1 => by
    rcases hr n with hs | he
    · exact .tail _ _ _ (preach_run hr s0 h0 n) hs
    · rw [he]; exact preach_run hr s0 h0 n

/-- **Result 2, together.** One system, the locked model of the #16376 tip 38ca3b1fb042
(`first = false`): every run under `PProgress` ends having consumed exactly what upstream sent,
in order; along the way the release never fires, no slot is behind `nextTimeslice`, and every
"data got dropped" report is a real gap. -/
theorem pr3_all (g : Gate) (hg : g ≠ .tip) (sc : List Item) (hG : Good 0 sc) (K : Nat) (hK : 1 ≤ K)
    (r : Nat → PS) (h0 : r 0 = pinit g sc) (hr : PRun g K r) (hp : PProgress g K r) :
    (∃ n, PFinal (r n) ∧ (r n).log = dataOf sc) ∧
    (∀ n, (r n).discards = [] ∧ ∀ x ∈ (r n).slots, ¬ x < (r n).next) ∧
    (∀ n, ∀ x ∈ (r n).gp.reports, x ∉ (r n).log ∧ x ∉ (r n).slots ∧ x ∉ dataOf (r n).chan) :=
  ⟨pr3_live g hg sc hG K hK r h0 hr hp,
   fun n => pr3_no_discard g hg K sc (good_goodC 0 sc hG) _ (preach_run hr _ h0 n),
   fun n => pr3_reports_sound g hg K sc (good_goodC 0 sc hG) _ (preach_run hr _ h0 n)⟩

/-! ## Result 3: the atomicity `Ordered` relies on -/

/-- `Ordered` never moves `nextTimeslice` back. -/
theorem ordered_next_mono {v : Ver} {K : Nat} {s s' : St} (hs : Step v K s s') : s.next ≤ s'.next := by
  cases hs with
  | relay => exact Nat.le_refl _
  | domainInfo T r hc =>
    show s.next ≤ (announce _).next
    unfold announce; split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  | endOfStream => exact Nat.le_refl _
  | pick => show s.next ≤ s.next + 1; omega
  | complete => exact Nat.le_refl _
  | loopAnnounce _ _ =>
    unfold announce; split
    all_goals first | exact Nat.le_max_left _ _ | exact Nat.le_refl _
  | drainSkip _ _ _ hl => show s.next ≤ lmin s.slots; omega

/-- Nor does the locked model (with `first = false`). -/
theorem pr3_next_mono {g : Gate} {K : Nat} {s s' : PS} (hs : PStep g false K s s') : s.next ≤ s'.next := by
  cases hs with
  | domainInfo T r _ _ => show s.next ≤ (onDI _).next; unfold onDI; split <;> exact Nat.le_refl _
  | advance O _ => exact Nat.le_max_left _ _
  | pick => show s.next ≤ s.next + 1; omega
  | postForwarding h => cases h
  | _ => exact Nat.le_refl _

/-- The state of `race_false_report`'s run after 14 moves: the loop has loaded 2 (`reg`), a
pool thread has consumed 2 (`nextTimeslice` 3, 2 in flight). -/
def raceMid : RS :=
  { chan := [.data 4, .ann 5, .eos], slots := [], opi := 3, last := 2, next := 3, fly := some 2,
    eos := false, pend := [], reg := some (2, 2), gp := { g0 := none, g1 := some 1, reports := [] },
    log := [0, 2], discards := [] }

theorem race_mid : rrun true 2 (raceMoves.take 14) (rinit raceScript) = some raceMid := by decide

/-- Before the race fix (`OrderedRace`, `race = true`), on the run of `race_false_report`: the
loop's load saw 2, a pool thread consumed 2 (`nextTimeslice` 3), and the store writes 2 back.
`nextTimeslice` moves back, onto a timeslice already consumed: no map onto `Ordered` (whose
steps never do this, `ordered_next_mono`) or onto `race = false` (where every consumed
timeslice is below `nextTimeslice`, `RInv.sc`) exists for it. -/
theorem race_next_back :
    ∃ s s', RReach true 2 (rinit raceScript) s ∧ RStep true 2 s s' ∧ s'.next < s.next ∧ s'.next ∈ s'.log :=
  ⟨raceMid, finishAdv raceMid 2 2, rrun_reach _ _ _ _ _ race_mid, RStep.store raceMid 2 2 rfl,
    by decide, by decide⟩

end DPL.Ordered.PR3
