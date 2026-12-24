import DplLean.Ordered

/-!
# Ordered consumption: 08df34fb24f5's release rule, and the "data got dropped" reports (safety)

**Where this is.** ktf's MT stack (f52f9a0cc06f on remote/dev 57bee18751eb), at O2
08df34fb24f5 "release ordered slots which can never be consumed in order", on 107d99854bf1
(`Ordered`, `Ver.fix`). Line numbers are of 08df34fb24f5.

**In O2 #16376** (MT PR 3, merged as 828b3dec855a..97ae25d428d9) the same patches are ff9dca5c9788
(107d99854bf1's drop and announce; for one data processor the same code, without the
per-processor loops and `waitForOtherStreams` of the MT stack) and 38ca3b1fb042 (08df34fb24f5's
release, the same lines but for the lock), with the race fix f6936991a5b5 between them: so no
revision of #16376 has the release with the race. The racy advance below is that of
ff9dca5c9788 (CommonServices.cxx:595-608, `decongestionCallbackOrdered` :610-612,
`nextTimeslice` DecongestionService.h:36, all as at 08df34fb24f5); the code cited below is there
at DataProcessingHelpers.cxx:221-229 (`reportDroppedTimeslices`), :232-247 (`skipTimeslices`),
:249-255 (`consumeTimeslice`), DataProcessingDevice.cxx:248-268 (`announceOldestPossibleOutput`),
:1352 (its call), :1355 (`AsyncQueueHelpers::run`); the release at 38ca3b1fb042 is
CompletionPolicyHelpers.cxx:195-198, the consumption :204. The locked version is `OrderedPR3`.

**What was measured** (observations, `mthard` report §8 and the run logs in
`~/src/data/mt-hardening-20261215/bisect/*/hang/`, `clt273/tip-*`):
`ordered-consumer` logs `[CRITICAL] Some Lifetime::Timeframe data got dropped starting at x`
in 4/120 runs at 08df34fb24f5, 5/120 (hangrun) and 1/120 (matrix) at the tip, 0/120 at
107d99854bf1, 0 in the 720 runs of the six builds before it. In all ten, `x` is even
(18, 78, 172, 178, 182, 84, 172, 152, 76, 30); every one of these runs exits 0, so
`ordered-consumer` and `after-ordered` each received their 100 timeframes (the test's
`LOGP(fatal)` count check); and no run of any build logs the release rule's
`Discarding timeslice ... can never be consumed in order` (an `[ERROR]`, which these logs do print).

**The code.**

* the policy (CompletionPolicyHelpers.cxx:177-207): for a slot whose timeslice is behind
  `nextTimeslice` it returns `Discard` (:193-197, the release); `Retry` if ahead; else
  `consumeTimeslice(ref, nextTimeslice++)` (:203). It runs in `getReadyToProcess`, on a pool
  thread, under the `dispatchMutex`;
* `DataProcessingHelpers::skipTimeslices(from, to)` (DataProcessingHelpers.cxx:408-423):
  behind a source pipelined in `lanes` lanes (here 2: `timePipeline(producer, 2)`, lane 1
  ends at once, so odd timeslices never exist), it marks `pendingGaps[t % lanes] = t` for
  `t` in `[from, min(to, from + lanes))` unless the lane already has a gap; and
  `consumeTimeslice(t)` (:425-431) reports (`reportDroppedTimeslices`, :397-405, the
  `CRITICAL`) and clears the gap of `t`'s lane;
* `DecongestionService::advanceNextTimeslice` (CommonServices.cxx:595-608) loads
  `nextTimeslice`, stores `max(nextTimeslice, O)`, and calls `skipTimeslices(old, new)` if
  it moved. It runs on the loop thread, without the `dispatchMutex`, and since 107d99854bf1
  twice for an oldest possible output `O` moved by an announcement: from
  `announceOldestPossibleOutput` at the end
  of the loop iteration (DataProcessingDevice.cxx:294-314, :1478), and from
  `decongestionCallbackOrdered` (CommonServices.cxx:610-612), posted by `domainInfoUpdated`
  and run by `AsyncQueueHelpers::run` right after (:1488). `nextTimeslice` is a plain
  `int64_t` (DecongestionService.h:36): the pool thread's `nextTimeslice++` and the loop's
  load / store race.

**The model.** `Ordered`'s device (one input channel, complete slots) with: the async
queue of `decongestionCallback` + `decongestionCallbackOrdered` (`pend`); the loop's
`advanceNextTimeslice` either atomic (`race = false`) or as a load (`startAdv`, into `reg`)
and a later store (`store`), with pool steps (`pick`, `discard`, `complete`) allowed in
between but no loop step (`race = true`); the release `discard`; the lane gaps and reports
(`Gaps`).

**Results.**

1. `no_discard`: with or without the race, in every reachable state every slot is at or
   after `nextTimeslice`, so the release never fires (`discards = []`): for a one-input
   ordered device 08df34fb24f5's rule releases nothing, so in particular nothing which could
   still be consumed. The race only ever moves `nextTimeslice` back (to a value at or below
   every slot), never past a slot.
2. `sc_reports_sound`: without the race, every reported timeslice is one that was never
   consumed, is in no slot, and will never arrive: a report is a real gap.
3. `race_false_report`: with the race, a run in which every timeslice sent (0, 2, 4) is
   consumed once, in order, nothing is released, and timeslice 2 (consumed) is reported
   dropped. The interleaving: the end-of-iteration announce moves `nextTimeslice` to 2, the
   async queue's second advance to 2 loads 2, a pool thread consumes 2 (`nextTimeslice` 3),
   the store writes back 2; the next advance skips from 2, marks lane 0's gap at 2, and the
   consumption of 4 reports it.

**Reading the measurements with it** (inference). The ten reports are of even timeslices,
which all exist and were all consumed (exit 0, counts 100). By result 2 a sequentially
consistent run cannot report them; by result 1 they are not the release (and no
`Discarding` line was logged). Result 3 produces exactly this signature; its window exists
from 107d99854bf1 on (two advances per announcement, one of them racing the pool), not
before. So the `CRITICAL`s are most likely false reports from the data race on
`nextTimeslice`, not data loss, and not caused by 08df34fb24f5's rule. Not explained: 0/120
at 107d99854bf1 against 4/120 and 5/120 after (one-sided Fisher p ≈ 0.06 for 0/120 vs 4/120);
08df34fb24f5 does not change a single policy answer for these devices (one input, no
`Discard` logged), so either chance or timing.

**Left out.** As in `Ordered`; and incomplete slots (several inputs): 08df34fb24f5's
`Wait` for them lets `setOldestPossibleInput` drop the ones behind the oldest possible input,
which no data can complete any more. Memory-model effects beyond a lost update (stale reads
on arm64) are not modelled: the race is interleaving of the load and the store only.
-/

namespace DPL.Ordered.Race

open DPL.Ordered

/-- `DecongestionService::pendingGaps` with two lanes, and the reports made so far. -/
structure Gaps where
  g0 : Option Nat
  g1 : Option Nat
  reports : List Nat
  deriving DecidableEq, Repr

def Gaps.get (g : Gaps) (t : Nat) : Option Nat := if t % 2 = 0 then g.g0 else g.g1
def Gaps.put (g : Gaps) (t : Nat) (v : Option Nat) : Gaps :=
  if t % 2 = 0 then { g with g0 := v } else { g with g1 := v }
def Gaps.mark (g : Gaps) (t : Nat) : Gaps :=
  match g.get t with
  | some _ => g
  | none => g.put t (some t)

/-- `skipTimeslices(a, b)` with two lanes. -/
def Gaps.skip (g : Gaps) (a b : Nat) : Gaps :=
  let g1 := if a < b then g.mark a else g
  if a + 1 < b then g1.mark (a + 1) else g1

/-- `consumeTimeslice(t)`: report the gap of `t`'s lane and clear it. -/
def Gaps.consume (g : Gaps) (t : Nat) : Gaps :=
  match g.get t with
  | some x => { g.put t none with reports := g.reports ++ [x] }
  | none => g

/-- `x` is a pending gap or was reported. -/
def Gaps.Has (g : Gaps) (x : Nat) : Prop := g.g0 = some x ∨ g.g1 = some x ∨ x ∈ g.reports

theorem Gaps.put_has (g : Gaps) (t : Nat) (v : Option Nat) (x : Nat) (h : (g.put t v).Has x) :
    g.Has x ∨ v = some x := by
  unfold Gaps.put at h
  split at h
  · rcases h with h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
  · rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inr h))

theorem Gaps.mark_has (g : Gaps) (t x : Nat) (h : (g.mark t).Has x) : g.Has x ∨ x = t := by
  unfold Gaps.mark at h
  split at h
  · exact Or.inl h
  · rcases Gaps.put_has g t _ x h with h | h
    · exact Or.inl h
    · exact Or.inr (Option.some.inj h).symm

theorem Gaps.skip_has (g : Gaps) (a b x : Nat) (h : (g.skip a b).Has x) : g.Has x ∨ (a ≤ x ∧ x < b) := by
  unfold Gaps.skip at h
  have h1 : ∀ y, (if a < b then g.mark a else g).Has y → g.Has y ∨ (a ≤ y ∧ y < b) := by
    intro y hy
    split at hy
    · rcases Gaps.mark_has g a y hy with h | h
      · exact Or.inl h
      · right; omega
    · exact Or.inl hy
  dsimp only at h
  split at h
  · rcases Gaps.mark_has _ (a + 1) x h with h | h
    · exact h1 x h
    · right; omega
  · exact h1 x h

theorem Gaps.consume_has (g : Gaps) (t x : Nat) (h : (g.consume t).Has x) : g.Has x := by
  unfold Gaps.consume at h
  split at h
  · rename_i y hy
    simp only [Gaps.Has, List.mem_append, List.mem_singleton] at h
    rcases h with h | h | h | h
    · rcases Gaps.put_has g t none x (Or.inl h) with h | h
      · exact h
      · cases h
    · rcases Gaps.put_has g t none x (Or.inr (Or.inl h)) with h | h
      · exact h
      · cases h
    · exact Or.inr (Or.inr h)
    · subst h; unfold Gaps.get at hy; split at hy
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
  · exact h

/-! ## The model -/

structure RS where
  chan : List Item
  slots : List Nat
  opi : Nat
  last : Nat
  next : Nat
  fly : Option Nat
  /-- The end of stream was read (the drain at the end of stream runs). -/
  eos : Bool
  /-- `decongestionCallback` + `decongestionCallbackOrdered` posted, with the oldest possible output. -/
  pend : List Nat
  /-- The loop is inside `advanceNextTimeslice`: `nextTimeslice` as it loaded it, the target. -/
  reg : Option (Nat × Nat)
  gp : Gaps
  log : List Nat
  discards : List Nat
  deriving DecidableEq, Repr

def RS.oldest (s : RS) : Nat := minL (s.fly.toList ++ s.slots) s.opi

/-- The store of `advanceNextTimeslice`, `n0` being the `nextTimeslice` it loaded. -/
def finishAdv (s : RS) (n0 O : Nat) : RS :=
  { s with next := max n0 O, reg := none,
           gp := if n0 < max n0 O then s.gp.skip n0 (max n0 O) else s.gp }

/-- `advanceNextTimeslice(O)`: at once, or (`race`) only its load. -/
def startAdv (race : Bool) (s : RS) (O : Nat) : RS :=
  if race then { s with reg := some (s.next, O) } else finishAdv s s.next O

/-- `domainInfoUpdated`: posts the callbacks if the oldest possible output is past the last sent. -/
def onDomainInfo (s : RS) : RS := if s.last < s.oldest then { s with pend := s.pend ++ [s.oldest] } else s

inductive RStep (race : Bool) (K : Nat) : RS → RS → Prop
  | relay (s : RS) (t : Nat) (r : List Item) : s.reg = none → s.chan = .data t :: r → s.slots.length < K →
      RStep race K s { s with chan := r, slots := s.slots ++ [t] }
  | domainInfo (s : RS) (T : Nat) (r : List Item) : s.reg = none → s.chan = .ann T :: r →
      RStep race K s (onDomainInfo { s with chan := r, opi := T })
  | endOfStream (s : RS) (r : List Item) : s.reg = none → s.chan = .eos :: r →
      RStep race K s { s with chan := r, eos := true }
  /-- `AsyncQueueHelpers::run`: `decongestionCallback` (sets `lastTimeslice`), then
  `decongestionCallbackOrdered` (advances). -/
  | asyncRun (s : RS) (O : Nat) (r : List Nat) : s.reg = none → s.pend = O :: r →
      RStep race K s (startAdv race { s with pend := r, last := max s.last O } O)
  /-- 107d99854bf1's `announceOldestPossibleOutput`. -/
  | loopAnnounce (s : RS) : s.reg = none → s.last < s.oldest →
      RStep race K s (startAdv race { s with last := s.oldest } s.oldest)
  | store (s : RS) (n0 O : Nat) : s.reg = some (n0, O) → RStep race K s (finishAdv s n0 O)
  /-- Pool thread, policy: consume the slot of `nextTimeslice` (CompletionPolicyHelpers.cxx:203). -/
  | pick (s : RS) : s.fly = none → s.next ∈ s.slots →
      RStep race K s { s with slots := s.slots.erase s.next, fly := some s.next, next := s.next + 1,
                              log := s.log ++ [s.next], gp := s.gp.consume s.next }
  /-- Pool thread, policy: 08df34fb24f5's release of a slot behind `nextTimeslice` (:193-197). -/
  | discard (s : RS) (x : Nat) : s.fly = none → x ∈ s.slots → x < s.next →
      RStep race K s { s with slots := s.slots.erase x, discards := s.discards ++ [x] }
  | complete (s : RS) (f : Nat) : s.fly = some f → RStep race K s { s with fly := none }
  /-- The end-of-stream skip: an ordered device moves `nextTimeslice` to its oldest valid slot.
  At 08df34fb24f5 (and in #16376 up to ff9dca5c9788, DataProcessingDevice.cxx:1832-1836 there)
  it is `skipTimeslices(std::exchange(nextTimeslice, oldest), oldest)`, without a lock: a load and
  a later store (`startAdv race`), like `advanceNextTimeslice`; from f6936991a5b5 it calls
  `advanceNextTimeslice` (`DplLean.OrderedPR3`). Added with `OrderedPR3`; the results above do
  not need it, and hold with it. -/
  | eosSkip (s : RS) : s.reg = none → s.eos = true → s.fly = none → s.slots ≠ [] →
      s.next < lmin s.slots → RStep race K s (startAdv race s (lmin s.slots))

inductive RReach (race : Bool) (K : Nat) : RS → RS → Prop
  | refl (s : RS) : RReach race K s s
  | tail (s t u : RS) : RReach race K s t → RStep race K t u → RReach race K s u

def rinit (sc : List Item) : RS :=
  { chan := sc, slots := [], opi := 0, last := 0, next := 0, fly := none, eos := false, pend := [],
    reg := none, gp := { g0 := none, g1 := none, reports := [] }, log := [], discards := [] }

/-- The oldest-possible contract alone (no announcement density). -/
def GoodC (lo : Nat) : List Item → Prop
  | [] => True
  | .eos :: r => GoodC lo r
  | .ann T :: r => lo ≤ T ∧ GoodC T r
  | .data t :: r => lo ≤ t ∧ GoodC (t + 1) r

theorem goodC_data : ∀ (lo : Nat) (l : List Item), GoodC lo l → ∀ t ∈ dataOf l, lo ≤ t
  | _, [], _, _, h => absurd h List.not_mem_nil
  | lo, .eos :: r, hg, t, ht => goodC_data lo r hg t (by simpa [dataOf] using ht)
  | lo, .ann T :: r, hg, t, ht => by
    have := goodC_data T r hg.2 t (by simpa [dataOf] using ht); have := hg.1; omega
  | lo, .data u :: r, hg, t, ht => by
    simp only [dataOf, List.mem_cons] at ht
    rcases ht with ht | ht
    · subst ht; exact hg.1
    · have := goodC_data (u + 1) r hg.2 t ht; have := hg.1; omega

/-! ## The invariant -/

structure RInv (race : Bool) (s : RS) : Prop where
  nextSlots : ∀ x ∈ s.slots, s.next ≤ x
  sorted : s.slots.Pairwise (· < ·)
  pendSlots : ∀ O ∈ s.pend, ∀ x ∈ s.slots, O ≤ x
  regSlots : ∀ n0 O, s.reg = some (n0, O) → ∀ x ∈ s.slots, n0 ≤ x ∧ O ≤ x
  noDiscard : s.discards = []
  bound : ∃ lo, GoodC lo s.chan ∧ s.opi ≤ lo ∧ s.next ≤ lo ∧ (∀ x ∈ s.slots, x < lo) ∧
    (∀ O ∈ s.pend, O ≤ lo) ∧ (∀ n0 O, s.reg = some (n0, O) → n0 ≤ lo ∧ O ≤ lo) ∧
    (race = false → ∀ x, s.gp.Has x → x < lo ∧ x ∉ s.slots ∧ x ∉ s.log)
  sc : race = false → s.reg = none ∧ ∀ y ∈ s.log, y < s.next

theorem rinv_init (race : Bool) (sc : List Item) (h : GoodC 0 sc) : RInv race (rinit sc) where
  nextSlots := by simp [rinit]
  sorted := List.Pairwise.nil
  pendSlots := by simp [rinit]
  regSlots := by simp [rinit]
  noDiscard := rfl
  bound := ⟨0, h, Nat.le_refl _, Nat.le_refl _, by simp [rinit], by simp [rinit], by simp [rinit],
    fun _ x hx => by simp [rinit, Gaps.Has] at hx⟩
  sc := fun _ => ⟨rfl, by simp [rinit]⟩

theorem oldest_le_slot (s : RS) (x : Nat) (h : x ∈ s.slots) : s.oldest ≤ x :=
  minL_le_mem _ _ _ (List.mem_append_right _ h)

theorem oldest_le_opi (s : RS) : s.oldest ≤ s.opi := minL_le_d _ _

/-- What an atomic or a finished advance keeps. -/
theorem rinv_finish {race : Bool} {s : RS} (h : RInv race s) (n0 O : Nat)
    (hn0 : ∀ x ∈ s.slots, n0 ≤ x) (hO : ∀ x ∈ s.slots, O ≤ x)
    (hlo : ∃ lo, GoodC lo s.chan ∧ s.opi ≤ lo ∧ n0 ≤ lo ∧ O ≤ lo ∧ s.next ≤ lo ∧ (∀ x ∈ s.slots, x < lo) ∧
      (∀ O ∈ s.pend, O ≤ lo) ∧ (race = false → ∀ x, s.gp.Has x → x < lo ∧ x ∉ s.slots ∧ x ∉ s.log))
    (hsc : race = false → n0 = s.next ∧ ∀ y ∈ s.log, y < s.next) :
    RInv race (finishAdv s n0 O) := by
  obtain ⟨lo, hg, ho, hn, hOlo, _, hsl, hp, hgap⟩ := hlo
  refine {
    nextSlots := fun x hx => Nat.max_le.mpr ⟨hn0 x hx, hO x hx⟩
    sorted := h.sorted
    pendSlots := h.pendSlots
    regSlots := by simp [finishAdv]
    noDiscard := h.noDiscard
    bound := ⟨lo, hg, ho, Nat.max_le.mpr ⟨hn, hOlo⟩, hsl, hp, by simp [finishAdv], ?_⟩
    sc := fun hr => ⟨rfl, fun y hy => by
      obtain ⟨_, hl⟩ := hsc hr; have := hl y hy; simp only [finishAdv]; omega⟩ }
  intro hr x hx
  simp only [finishAdv] at hx
  split at hx
  · rcases Gaps.skip_has _ _ _ x hx with hx | ⟨h1, h2⟩
    · exact hgap hr x hx
    · obtain ⟨he, hl⟩ := hsc hr
      have hmax : max n0 O = O := by omega
      rw [hmax] at h2
      refine ⟨by omega, fun hm => ?_, fun hm => ?_⟩
      · have := hO x hm; omega
      · have := hl x hm; omega
  · exact hgap hr x hx

theorem rinv_step {race : Bool} {K : Nat} {s s' : RS} (h : RInv race s) (hs : RStep race K s s') :
    RInv race s' := by
  obtain ⟨lo, hg, ho, hn, hsl, hp, hreg, hgap⟩ := h.bound
  cases hs with
  | relay t r hr hc hl =>
    rw [hc] at hg
    obtain ⟨hlo, hg'⟩ := hg
    have hlt : ∀ x ∈ s.slots, x < t := fun x hx => Nat.lt_of_lt_of_le (hsl x hx) hlo
    exact {
      nextSlots := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h.nextSlots x hx
        · simp at hx; dsimp only; omega
      sorted := List.pairwise_append.mpr ⟨h.sorted, List.pairwise_singleton _ _,
        fun a ha b hb => by simp at hb; subst hb; exact hlt a ha⟩
      pendSlots := by
        intro O hO x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h.pendSlots O hO x hx
        · simp at hx; subst hx; have := hp O hO; omega
      regSlots := by simp [hr]
      noDiscard := h.noDiscard
      bound := ⟨t + 1, hg', by show s.opi ≤ t + 1; omega, by show s.next ≤ t + 1; omega,
        by intro x hx; rcases List.mem_append.mp hx with hx | hx
           · have := hlt x hx; omega
           · simp at hx; omega,
        fun O hO => by have := hp O hO; omega, by simp [hr],
        fun hrc x hx => by
          obtain ⟨h1, h2, h3⟩ := hgap hrc x hx
          refine ⟨by omega, fun hm => ?_, h3⟩
          rcases List.mem_append.mp hm with hm | hm
          · exact h2 hm
          · simp at hm; omega⟩
      sc := h.sc }
  | domainInfo T r hr hc =>
    rw [hc] at hg
    obtain ⟨hlo, hg'⟩ := hg
    have h1 : RInv race { s with chan := r, opi := T } := {
      nextSlots := h.nextSlots, sorted := h.sorted, pendSlots := h.pendSlots, regSlots := h.regSlots,
      noDiscard := h.noDiscard
      bound := ⟨T, hg', Nat.le_refl _, by show s.next ≤ T; omega,
        fun x hx => by have := hsl x hx; omega,
        fun O hO => by have := hp O hO; omega, by simp [hr],
        fun hrc x hx => by obtain ⟨a, b, c⟩ := hgap hrc x hx; exact ⟨by omega, b, c⟩⟩
      sc := h.sc }
    unfold onDomainInfo
    split
    · obtain ⟨lo', hg2, ho2, hn2, hsl2, hp2, hreg2, hgap2⟩ := h1.bound
      exact {
        nextSlots := h1.nextSlots, sorted := h1.sorted
        pendSlots := by
          intro O hO x hx
          rcases List.mem_append.mp hO with hO | hO
          · exact h1.pendSlots O hO x hx
          · simp at hO; subst hO; exact oldest_le_slot _ x hx
        regSlots := h1.regSlots, noDiscard := h1.noDiscard
        bound := ⟨lo', hg2, ho2, hn2, hsl2, by
          intro O hO
          rcases List.mem_append.mp hO with hO | hO
          · exact hp2 O hO
          · simp at hO; subst hO; exact Nat.le_trans (oldest_le_opi _) ho2, hreg2, hgap2⟩
        sc := h1.sc }
    · exact h1
  | endOfStream r hr hc =>
    rw [hc] at hg
    exact { nextSlots := h.nextSlots, sorted := h.sorted, pendSlots := h.pendSlots,
            regSlots := h.regSlots, noDiscard := h.noDiscard,
            bound := ⟨lo, hg, ho, hn, hsl, hp, hreg, hgap⟩, sc := h.sc }
  | asyncRun O r hr hpend =>
    have hO : O ∈ s.pend := by simp [hpend]
    have h1 : RInv race { s with pend := r, last := max s.last O } := {
      nextSlots := h.nextSlots, sorted := h.sorted
      pendSlots := fun O' hO' => h.pendSlots O' (by simp [hpend, hO'])
      regSlots := h.regSlots, noDiscard := h.noDiscard
      bound := ⟨lo, hg, ho, hn, hsl, fun O' hO' => hp O' (by simp [hpend, hO']), hreg, hgap⟩
      sc := h.sc }
    unfold startAdv
    split
    · rename_i hrace
      exact { nextSlots := h1.nextSlots, sorted := h1.sorted, pendSlots := h1.pendSlots,
              regSlots := by
                intro n0 O' he x hx; simp at he; obtain ⟨rfl, rfl⟩ := he
                exact ⟨h.nextSlots x hx, h.pendSlots O hO x hx⟩
              noDiscard := h1.noDiscard
              bound := ⟨lo, hg, ho, hn, hsl, fun O' hO' => hp O' (by simp [hpend, hO']),
                by intro n0 O' he; simp at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨hn, hp O hO⟩,
                fun hrc => by simp [hrace] at hrc⟩
              sc := fun hrc => by simp [hrace] at hrc }
    · rename_i hrace
      exact rinv_finish h1 _ O (fun x hx => h.nextSlots x hx) (fun x hx => h.pendSlots O hO x hx)
        ⟨lo, hg, ho, hn, hp O hO, hn, hsl, fun O' hO' => hp O' (by simp [hpend, hO']), hgap⟩
        (fun hrc => ⟨rfl, (h.sc hrc).2⟩)
  | loopAnnounce hr hl =>
    have h1 : RInv race { s with last := s.oldest } := {
      nextSlots := h.nextSlots, sorted := h.sorted, pendSlots := h.pendSlots, regSlots := h.regSlots,
      noDiscard := h.noDiscard, bound := ⟨lo, hg, ho, hn, hsl, hp, hreg, hgap⟩, sc := h.sc }
    have hOs : ∀ x ∈ s.slots, s.oldest ≤ x := oldest_le_slot s
    have hOlo : s.oldest ≤ lo := Nat.le_trans (oldest_le_opi s) ho
    unfold startAdv
    split
    · rename_i hrace
      exact { nextSlots := h1.nextSlots, sorted := h1.sorted, pendSlots := h1.pendSlots,
              regSlots := by
                intro n0 O' he x hx; simp at he; obtain ⟨rfl, rfl⟩ := he
                exact ⟨h.nextSlots x hx, hOs x hx⟩
              noDiscard := h1.noDiscard
              bound := ⟨lo, hg, ho, hn, hsl, hp,
                by intro n0 O' he; simp at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨hn, hOlo⟩,
                fun hrc => by simp [hrace] at hrc⟩
              sc := fun hrc => by simp [hrace] at hrc }
    · exact rinv_finish h1 _ _ (fun x hx => h.nextSlots x hx) hOs
        ⟨lo, hg, ho, hn, hOlo, hn, hsl, hp, hgap⟩ (fun hrc => ⟨rfl, (h.sc hrc).2⟩)
  | store n0 O hr =>
    have ⟨h1, h2⟩ := hreg n0 O hr
    exact rinv_finish h _ _ (fun x hx => (h.regSlots n0 O hr x hx).1) (fun x hx => (h.regSlots n0 O hr x hx).2)
      ⟨lo, hg, ho, h1, h2, hn, hsl, hp, hgap⟩ (fun hrc => by rw [(h.sc hrc).1] at hr; cases hr)
  | pick hf hm =>
    have hhead := head_of_min s.slots s.next h.sorted hm h.nextSlots
    have hsorted := h.sorted
    rw [hhead] at hsorted
    have hgt : ∀ y ∈ s.slots.erase s.next, s.next < y := fun y hy => List.rel_of_pairwise_cons hsorted hy
    have hsub : ∀ y ∈ s.slots.erase s.next, y ∈ s.slots := fun y hy => List.mem_of_mem_erase hy
    exact {
      nextSlots := fun y hy => hgt y hy
      sorted := (List.pairwise_cons.mp hsorted).2
      pendSlots := fun O hO y hy => h.pendSlots O hO y (hsub y hy)
      regSlots := fun n0 O hr y hy => h.regSlots n0 O hr y (hsub y hy)
      noDiscard := h.noDiscard
      bound := ⟨lo, hg, ho, hsl _ hm, fun y hy => hsl y (hsub y hy), hp, hreg, fun hrc x hx => by
        obtain ⟨a, b, c⟩ := hgap hrc x (Gaps.consume_has _ _ _ hx)
        refine ⟨a, fun hy => b (hsub x hy), fun hy => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · exact c hy
        · subst hy; exact b hm⟩
      sc := fun hrc => ⟨(h.sc hrc).1, fun y hy => by
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · have := (h.sc hrc).2 y hy; show y < s.next + 1; omega
        · show y < s.next + 1; omega⟩ }
  | discard x hf hm hlt => exact absurd (h.nextSlots x hm) (by omega)
  | complete f hf =>
    exact { nextSlots := h.nextSlots, sorted := h.sorted, pendSlots := h.pendSlots,
            regSlots := h.regSlots, noDiscard := h.noDiscard,
            bound := ⟨lo, hg, ho, hn, hsl, hp, hreg, hgap⟩, sc := h.sc }
  | eosSkip hr he hf hne hlt =>
    have hOs : ∀ x ∈ s.slots, lmin s.slots ≤ x := lmin_le s.slots
    have hOlo : lmin s.slots ≤ lo := Nat.le_of_lt (hsl _ (lmin_mem s.slots hne))
    unfold startAdv
    split
    · rename_i hrace
      exact { nextSlots := h.nextSlots, sorted := h.sorted, pendSlots := h.pendSlots,
              regSlots := by
                intro n0 O' he x hx; simp at he; obtain ⟨rfl, rfl⟩ := he
                exact ⟨h.nextSlots x hx, hOs x hx⟩
              noDiscard := h.noDiscard
              bound := ⟨lo, hg, ho, hn, hsl, hp,
                by intro n0 O' he; simp at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨hn, hOlo⟩,
                fun hrc => by simp [hrace] at hrc⟩
              sc := fun hrc => by simp [hrace] at hrc }
    · exact rinv_finish h _ _ (fun x hx => h.nextSlots x hx) hOs
        ⟨lo, hg, ho, hn, hOlo, hn, hsl, hp, hgap⟩ (fun hrc => ⟨rfl, (h.sc hrc).2⟩)

theorem rinv_reach {race : Bool} {K : Nat} {s t : RS} (h : RInv race s) (r : RReach race K s t) :
    RInv race t := by
  induction r with
  | refl => exact h
  | tail _ _ _ hs ih => exact rinv_step ih hs

/-! ## Results -/

/-- **Result 1.** With or without the race on `nextTimeslice`, 08df34fb24f5's release never
fires on a one-input ordered device: no slot is ever behind `nextTimeslice`, so nothing is
released, in particular nothing which could still be consumed in order. -/
theorem no_discard (race : Bool) (K : Nat) (sc : List Item) (hG : GoodC 0 sc) (s : RS)
    (hr : RReach race K (rinit sc) s) :
    s.discards = [] ∧ ∀ x ∈ s.slots, ¬ x < s.next := by
  have h := rinv_reach (rinv_init race sc hG) hr
  exact ⟨h.noDiscard, fun x hx hlt => absurd (h.nextSlots x hx) (by omega)⟩

/-- **Result 2.** Without the race, a reported timeslice was never consumed, is in no slot,
and is not on the channel (nor can it come later, `GoodC`): every report is a real gap. -/
theorem sc_reports_sound (K : Nat) (sc : List Item) (hG : GoodC 0 sc) (s : RS)
    (hr : RReach false K (rinit sc) s) :
    ∀ x ∈ s.gp.reports, x ∉ s.log ∧ x ∉ s.slots ∧ x ∉ dataOf s.chan := by
  intro x hx
  have h := rinv_reach (rinv_init false sc hG) hr
  obtain ⟨lo, hg, _, _, _, _, _, hgap⟩ := h.bound
  obtain ⟨a, b, c⟩ := hgap rfl x (Or.inr (Or.inr hx))
  exact ⟨c, b, fun hd => by have := goodC_data lo s.chan hg x hd; omega⟩

/-! ## Result 3: the race reports a consumed timeslice as dropped -/

inductive RMove | relay | domainInfo | endOfStream | asyncRun | loopAnnounce | store | pick | complete
  deriving DecidableEq, Repr

def rexec (race : Bool) (K : Nat) : RMove → RS → Option RS
  | .relay, s => match s.reg, s.chan with
    | none, .data t :: r => if s.slots.length < K then some { s with chan := r, slots := s.slots ++ [t] } else none
    | _, _ => none
  | .domainInfo, s => match s.reg, s.chan with
    | none, .ann T :: r => some (onDomainInfo { s with chan := r, opi := T })
    | _, _ => none
  | .endOfStream, s => match s.reg, s.chan with
    | none, .eos :: r => some { s with chan := r, eos := true }
    | _, _ => none
  | .asyncRun, s => match s.reg, s.pend with
    | none, O :: r => some (startAdv race { s with pend := r, last := max s.last O } O)
    | _, _ => none
  | .loopAnnounce, s => if s.reg = none ∧ s.last < s.oldest then
      some (startAdv race { s with last := s.oldest } s.oldest) else none
  | .store, s => match s.reg with
    | some (n0, O) => some (finishAdv s n0 O)
    | none => none
  | .pick, s => if s.fly = none ∧ s.next ∈ s.slots then
      some { s with slots := s.slots.erase s.next, fly := some s.next, next := s.next + 1,
                    log := s.log ++ [s.next], gp := s.gp.consume s.next } else none
  | .complete, s => match s.fly with
    | some _ => some { s with fly := none }
    | none => none

theorem rexec_sound (race : Bool) (K : Nat) (m : RMove) (s s' : RS) (h : rexec race K m s = some s') :
    RStep race K s s' := by
  cases m <;> simp only [rexec] at h
  · split at h
    · rename_i t r hr hc; split at h
      · cases h; exact .relay s t r hr hc (by assumption)
      · cases h
    · cases h
  · split at h
    · rename_i T r hr hc; cases h; exact .domainInfo s T r hr hc
    · cases h
  · split at h
    · rename_i r hr hc; cases h; exact .endOfStream s r hr hc
    · cases h
  · split at h
    · rename_i O r hr hp; cases h; exact .asyncRun s O r hr hp
    · cases h
  · split at h
    · rename_i hc; cases h; exact .loopAnnounce s hc.1 hc.2
    · cases h
  · split at h
    · rename_i n0 O hr; cases h; exact .store s n0 O hr
    · cases h
  · split at h
    · rename_i hc; cases h; exact .pick s hc.1 hc.2
    · cases h
  · split at h
    · rename_i f hf; cases h; exact .complete s f hf
    · cases h

def rrun (race : Bool) (K : Nat) : List RMove → RS → Option RS
  | [], s => some s
  | m :: ms, s => (rexec race K m s).bind (rrun race K ms)

theorem RReach.head {race K} {s t u : RS} (h : RStep race K s t) (r : RReach race K t u) : RReach race K s u := by
  induction r with
  | refl => exact .tail _ _ _ (.refl _) h
  | tail _ _ _ hs ih => exact .tail _ _ _ ih hs

theorem rrun_reach (race : Bool) (K : Nat) : ∀ (ms : List RMove) (s s' : RS),
    rrun race K ms s = some s' → RReach race K s s'
  | [], s, s', h => by cases h; exact .refl s
  | m :: ms, s, s', h => by
    simp only [rrun, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, hr⟩ := h
    exact RReach.head (rexec_sound race K m s t ht) (rrun_reach race K ms t s' hr)

/-- Data 0, 2, 4, each followed by an announcement past it: the best upstream (`Good`). -/
def raceScript : List Item := [.data 0, .ann 1, .data 2, .ann 3, .data 4, .ann 5, .eos]

theorem raceScript_good : Good 0 raceScript ∧ GoodC 0 raceScript := by
  simp [raceScript, Good, dense, GoodC]

/-- Each announcement: the loop's announce advances (load, store), then the async queue's
callback advances again. At the second advance to 2 the load sees 2, a pool thread consumes 2
(`nextTimeslice` 3) before the store writes 2 back. The advance to 4 then skips from 2. -/
def raceMoves : List RMove :=
  [.relay, .pick, .complete, .domainInfo, .loopAnnounce, .store, .asyncRun, .store,
   .relay, .domainInfo, .loopAnnounce, .store, .asyncRun, .pick, .store, .complete,
   .relay, .domainInfo, .loopAnnounce, .store, .asyncRun, .store, .pick, .complete, .endOfStream]

/-- Where it ends: everything read and consumed (0, 2, 4), nothing released, 2 reported. -/
def raceFinal : RS :=
  { chan := [], slots := [], opi := 5, last := 4, next := 5, fly := none, eos := true, pend := [], reg := none,
    gp := { g0 := none, g1 := some 1, reports := [2] }, log := [0, 2, 4], discards := [] }

theorem race_trace : rrun true 2 raceMoves (rinit raceScript) = some raceFinal := by decide

/-- **Result 3.** With the race, a run of the best upstream in which 0, 2, 4 are all consumed,
once and in order, nothing is released, and 2 is reported dropped. -/
theorem race_false_report :
    ∃ s, RReach true 2 (rinit raceScript) s ∧ s.chan = [] ∧ s.slots = [] ∧ s.log = [0, 2, 4] ∧
      s.discards = [] ∧ s.gp.reports = [2] := by
  exact ⟨raceFinal, rrun_reach _ _ _ _ _ race_trace, rfl, rfl, rfl, rfl, rfl⟩

/-- The same moves without the race (each advance at once, `store` never enabled) do not
report 2: there is no run of the sequentially consistent model reporting a consumed timeslice. -/
theorem sc_no_false_report (K : Nat) (s : RS) (hr : RReach false K (rinit raceScript) s) :
    ∀ x ∈ s.gp.reports, x ∉ s.log :=
  fun x hx => (sc_reports_sound K raceScript raceScript_good.2 s hr x hx).1

end DPL.Ordered.Race
