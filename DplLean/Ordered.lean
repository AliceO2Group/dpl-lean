/-!
# Ordered consumption (`consumeWhenAllOrdered`) with a libuv pool: the rare hang (liveness)

**Where this is.** ktf's MT stack, rebased as f52f9a0cc06f on remote/dev 57bee18751eb.
`Ver.pre` is the stack up to O2 4a999118bc03 "give each stream its own copy of a processor
labelled per-stream" (and everything below it, PR 2 91f193b9116c included); `Ver.fix` adds
O2 107d99854bf1 "drop and announce what upstream made old before the dispatch got to it".
Line numbers below are of the revision named next to them (none of this is on dev).

**What was measured** (observations, `mthard` report §8, data in
`~/src/data/mt-hardening-20261215/bisect/`): with `DPL_THREADPOOL_SIZE=4`,
`test_PipelinedSourceEndOfStream` hangs in 63 of 720 runs on the builds without 107d99854bf1
and in 0 of 360 with it. The stuck device is always an ordered one (`consumeWhenAllOrdered`),
its upstream has sent its end of stream, its 64 slots (pipeline 64) hold 64 complete even
timeslices which are never processed, the channel is backpressured, the pool threads are
idle. Signposts at 4a999118bc03, run relayed-1: the oldest possible output stays 0 across the
oldest-possible inputs 2, 34, ..., 128 ("Synchronous: Not sending already sent value: 0").

**The code** (4a999118bc03 unless said otherwise):

* the policy, `CompletionPolicyHelpers::consumeWhenAllOrdered` (CompletionPolicyHelpers.cxx:177-200):
  a slot whose timeslice is not `nextTimeslice` is `Retry`, the one which is is consumed and
  `nextTimeslice++` (:195);
* `nextTimeslice` otherwise only moves in `decongestionCallbackOrdered` (CommonServices.cxx:595-607,
  `max(nextTimeslice, oldestPossibleOutput)`, :602), posted only by `domainInfoUpdated`
  (CommonServices.cxx:756-814), i.e. when an oldest-possible announcement arrives from upstream,
  and only if the recomputed oldest possible output differs from the last one sent (:783-786,
  "Synchronous: Not sending already sent value");
* the oldest possible output is `TimesliceIndex::updateOldestPossibleOutput`
  (TimesliceIndex.cxx:221-265): the min of the oldest possible input, the timeslice of every
  valid slot and (:240-246, the hold of 084ca6ad2731) the oldest timeslice being dispatched
  (`mDispatching`, set by `markAsDispatching` in `getInputSpan`, DataProcessingDevice.cxx:2515,
  before the slot is freed; cleared at the end of `tryDispatchComputation`, :2963);
* one dispatch at a time for a non-reentrant processor (`dispatchMutex`, :2677);
* a full relayer answers `Backpressured` and `handleData` stops reading the channel there
  (:2306-2345); a later oldest-possible announcement waits too (:2389);
* at the end of stream an ordered device moves `nextTimeslice` to its oldest valid slot (:1970-1985).

107d99854bf1 adds, after every loop iteration with a pool, `announceOldestPossibleOutput`
(DataProcessingDevice.cxx:294-314 there, called at :1478): recompute the oldest possible output
and, if it moved past `lastTimeslice`, announce it and `DecongestionService::advanceNextTimeslice`
(CommonServices.cxx:595-608 there); also before the end of stream (`dropAndAnnounceBeforeEndOfStream`,
:761-768, :2022, :2070, :3027).

**The model.** One ordered device with one input channel (as `ordered-consumer` and
`ordered-relayed`: one input each, so every relayed slot is complete), `K` slots. `St.chan`
is what upstream has sent and the device has not read (FIFO): data of a timeslice, an
oldest-possible announcement, the end of stream. `slots` are the timeslices of the valid
slots, `opi` the oldest possible input, `last` `lastTimeslice`, `next` `nextTimeslice`, `fly`
the dispatch in flight, `log` what was consumed. `Step` is any interleaving of: relaying
the head of the channel (blocked when it is data and the slots are full), an announcement
(`domainInfoUpdated`, with the posted callbacks run at once), the end of stream, a pool
thread picking the slot of `next` (`pick`), the end of that dispatch (`complete`), the
fix's end-of-iteration announce (`loopAnnounce`, `Ver.fix` only) and the end-of-stream skip
(`drainSkip`). A `Retry` evaluation changes nothing and is not a step.

**Results.**

1. `pre_hang`: with K = 2 and an upstream which announces past every timeslice right after
   its data (`Good`: the best case), the pre-107d99854bf1 rules reach `hangSt`: both slots
   full (timeslices 2 and 4), `next` = 1 (a timeslice which never exists), no slot
   consumable, nothing in flight, the channel holding data 6, an announcement and the end of
   stream, and **no step enabled** (`hang_dead`): the end of stream never arrives
   (`pre_hang_eos`). The trace is relayed-1's shape: the dispatch of 0 outlasts the
   announcements of 1, 3, 5, each of which finds the oldest possible output held at 0 by it.
2. `fix_live`: with 107d99854bf1, for every pipeline length `K ≥ 1` and every upstream which
   honours the oldest-possible contract and announces past each timeslice right after its
   data (`Good 0`), every run which does not stop while a step is enabled (`Progress`, weaker
   than weak fairness) reaches a state with the channel read to the end, no slot occupied,
   nothing in flight, having consumed exactly the data upstream sent, in order. So every
   occupied slot is eventually consumed. Pieces: `fix_no_deadlock` (a dead state is final),
   `step_dec` (every step decreases a lexicographic measure), `inv_step`.
3. `fix_needs_announcements`: the announcement assumption is needed. If upstream runs more
   than `K` timeslices ahead of its last announcement past a gap, the fix also stops
   (`gapSt`), as it must: nothing says the gap will not be filled, and backpressure holds the
   end of stream which would. (In the measured hang none-3 the upstream `relay` sent data up to
   192 after its last announcement 72; that relay had the same lost recomputation, which the
   fix also removes. Inference, not measured.)

**Left out.** Several input channels and incomplete slots (`dropWhatTheOldestPossibleInputMadeOld`
and the `Wait` of 08df34fb24f5 then matter; see `OrderedRace`), several data processors, the
async queue's delay between `domainInfoUpdated` and its callbacks (run at once here; `max`
makes a later run harmless), the `startTime == 0` reset of `nextTimeslice` (only the first
timeslice), resources and free streams (in `Progress`), what is sent downstream, and the
data race on `nextTimeslice` (`OrderedRace`). The step granularity is sequentially consistent.

**In O2 #16376** (MT PR 3, merged as 828b3dec855a..97ae25d428d9) the commits of ktf's stack cited here are:
107d99854bf1 → ff9dca5c9788, 08df34fb24f5 → 38ca3b1fb042. The patches are the same, but for
107d99854bf1, which also loops over the data processors of a device and waits for other streams
(`waitForOtherStreams`); ff9dca5c9788 does neither, the same for a device with one data
processor. The analysis above stays at the revisions it names.
-/

namespace DPL.Ordered

/-! ## Helpers -/

/-- `minL l d`: the least of `l` and `d`. -/
def minL : List Nat → Nat → Nat
  | [], d => d
  | x :: xs, d => min x (minL xs d)

theorem minL_le_d : ∀ (l : List Nat) (d : Nat), minL l d ≤ d
  | [], d => Nat.le_refl d
  | _ :: xs, d => Nat.le_trans (Nat.min_le_right _ _) (minL_le_d xs d)

theorem minL_le_mem : ∀ (l : List Nat) (d x : Nat), x ∈ l → minL l d ≤ x
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: ys, d, x, h => by
    rcases List.mem_cons.mp h with e | h'
    · subst e; exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (minL_le_mem ys d x h')

theorem minL_mem_or : ∀ (l : List Nat) (d : Nat), minL l d ∈ l ∨ minL l d = d
  | [], _ => Or.inr rfl
  | x :: xs, d => by
    simp only [minL]
    by_cases hx : x ≤ minL xs d
    · left; rw [Nat.min_eq_left hx]; simp
    · rw [Nat.min_eq_right (by omega)]
      rcases minL_mem_or xs d with h | h
      · left; simp [h]
      · right; exact h

/-- The oldest valid slot (`oldest` in the end-of-stream loop, DataProcessingDevice.cxx:1975-1980). -/
def lmin : List Nat → Nat
  | [] => 0
  | x :: xs => minL xs x

theorem lmin_le : ∀ (l : List Nat) (y : Nat), y ∈ l → lmin l ≤ y
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, y, h => by
    rcases List.mem_cons.mp h with e | h'
    · subst e; exact minL_le_d xs y
    · exact minL_le_mem xs x y h'

theorem lmin_mem : ∀ (l : List Nat), l ≠ [] → lmin l ∈ l
  | [], h => absurd rfl h
  | x :: xs, _ => by
    rcases minL_mem_or xs x with h | h
    · exact List.mem_cons_of_mem _ h
    · simp [lmin, h]

/-! ## The model -/

/-- What upstream sends on the channel: the data of a timeslice, an oldest-possible
announcement (DomainInfoHeader), the end of stream. -/
inductive Item | data (t : Nat) | ann (t : Nat) | eos
  deriving DecidableEq, Repr

/-- `pre`: up to 4a999118bc03. `fix`: with 107d99854bf1. -/
inductive Ver | pre | fix
  deriving DecidableEq, Repr

structure St where
  chan : List Item
  slots : List Nat
  opi : Nat
  last : Nat
  next : Nat
  fly : Option Nat
  eos : Bool
  log : List Nat
  deriving DecidableEq, Repr

/-- `updateOldestPossibleOutput`: min of the oldest possible input, the valid slots and the
dispatch in flight (TimesliceIndex.cxx:221-265 at 4a999118bc03). -/
def oldestOut (s : St) : Nat := minL (s.fly.toList ++ s.slots) s.opi

/-- Announce the oldest possible output if it moved past the last one sent, and move
`nextTimeslice` to it: `domainInfoUpdated` (CommonServices.cxx:756-814) with
`decongestionCallback` and `decongestionCallbackOrdered` run at once; the same as
107d99854bf1's `announceOldestPossibleOutput` + `advanceNextTimeslice`. -/
def announce (s : St) : St :=
  if s.last < oldestOut s then { s with last := oldestOut s, next := max s.next (oldestOut s) } else s

@[simp] theorem announce_chan (s : St) : (announce s).chan = s.chan := by unfold announce; split <;> rfl
@[simp] theorem announce_slots (s : St) : (announce s).slots = s.slots := by unfold announce; split <;> rfl
@[simp] theorem announce_fly (s : St) : (announce s).fly = s.fly := by unfold announce; split <;> rfl

inductive Step (v : Ver) (K : Nat) : St → St → Prop
  /-- `handleData` → `DataRelayer::relay` into a free slot; `Backpressured` when full. -/
  | relay (s : St) (t : Nat) (r : List Item) : s.chan = .data t :: r → s.slots.length < K →
      Step v K s { s with chan := r, slots := s.slots ++ [t] }
  /-- An oldest-possible announcement: `setOldestPossibleInput`, then `domainInfoUpdated`. -/
  | domainInfo (s : St) (T : Nat) (r : List Item) : s.chan = .ann T :: r →
      Step v K s (announce { s with chan := r, opi := T })
  | endOfStream (s : St) (r : List Item) : s.chan = .eos :: r →
      Step v K s { s with chan := r, eos := true }
  /-- A pool thread: `getReadyToProcess`, the policy consumes the slot of `nextTimeslice`;
  `getInputSpan` marks it dispatching and frees the slot. -/
  | pick (s : St) : s.fly = none → s.next ∈ s.slots →
      Step v K s { s with slots := s.slots.erase s.next, fly := some s.next, next := s.next + 1,
                          log := s.log ++ [s.next] }
  /-- The dispatch ends: `markAsDispatching(INVALID, ...)`. Before 107d99854bf1 nothing else. -/
  | complete (s : St) (f : Nat) : s.fly = some f → Step v K s { s with fly := none }
  /-- 107d99854bf1: `announceOldestPossibleOutput` after the loop iteration. -/
  | loopAnnounce (s : St) : v = .fix → s.last < oldestOut s → Step v K s (announce s)
  /-- End of stream: an ordered device does not wait for what it misses (DataProcessingDevice.cxx:1970-1985). -/
  | drainSkip (s : St) : s.eos = true → s.fly = none → s.slots ≠ [] → s.next < lmin s.slots →
      Step v K s { s with next := lmin s.slots }

def init (sc : List Item) : St :=
  { chan := sc, slots := [], opi := 0, last := 0, next := 0, fly := none, eos := false, log := [] }

/-- Nothing can happen any more. -/
def Dead (v : Ver) (K : Nat) (s : St) : Prop := ∀ s', ¬ Step v K s s'

/-- Everything read, consumed, done. -/
def Final (s : St) : Prop := s.chan = [] ∧ s.slots = [] ∧ s.fly = none

/-! ## Executable steps (for traces) -/

inductive Move | relay | domainInfo | endOfStream | pick | complete | loopAnnounce | drainSkip
  deriving DecidableEq, Repr

def exec (v : Ver) (K : Nat) : Move → St → Option St
  | .relay, s => match s.chan with
    | .data t :: r => if s.slots.length < K then some { s with chan := r, slots := s.slots ++ [t] } else none
    | _ => none
  | .domainInfo, s => match s.chan with
    | .ann T :: r => some (announce { s with chan := r, opi := T })
    | _ => none
  | .endOfStream, s => match s.chan with
    | .eos :: r => some { s with chan := r, eos := true }
    | _ => none
  | .pick, s => if s.fly = none ∧ s.next ∈ s.slots then
      some { s with slots := s.slots.erase s.next, fly := some s.next, next := s.next + 1,
                    log := s.log ++ [s.next] } else none
  | .complete, s => match s.fly with
    | some _ => some { s with fly := none }
    | none => none
  | .loopAnnounce, s => if v = .fix ∧ s.last < oldestOut s then some (announce s) else none
  | .drainSkip, s => if s.eos = true ∧ s.fly = none ∧ s.slots ≠ [] ∧ s.next < lmin s.slots then
      some { s with next := lmin s.slots } else none

theorem exec_sound (v : Ver) (K : Nat) (m : Move) (s s' : St) (h : exec v K m s = some s') :
    Step v K s s' := by
  cases m <;> simp only [exec] at h
  · split at h
    · rename_i t r hc; split at h
      · cases h; exact .relay s t r hc (by assumption)
      · cases h
    · cases h
  · split at h
    · rename_i T r hc; cases h; exact .domainInfo s T r hc
    · cases h
  · split at h
    · rename_i r hc; cases h; exact .endOfStream s r hc
    · cases h
  · split at h
    · rename_i hc; cases h; exact .pick s hc.1 hc.2
    · cases h
  · split at h
    · rename_i f hc; cases h; exact .complete s f hc
    · cases h
  · split at h
    · rename_i hc; cases h; exact .loopAnnounce s hc.1 hc.2
    · cases h
  · split at h
    · rename_i hc; cases h; exact .drainSkip s hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    · cases h

theorem exec_complete (v : Ver) (K : Nat) (s s' : St) (h : Step v K s s') :
    ∃ m, exec v K m s = some s' := by
  cases h with
  | relay t r hc hl => exact ⟨.relay, by simp [exec, hc, hl]⟩
  | domainInfo T r hc => exact ⟨.domainInfo, by simp [exec, hc]⟩
  | endOfStream r hc => exact ⟨.endOfStream, by simp [exec, hc]⟩
  | pick hf hm => exact ⟨.pick, by simp [exec, hf, hm]⟩
  | complete f hf => exact ⟨.complete, by simp [exec, hf]⟩
  | loopAnnounce hv hl => exact ⟨.loopAnnounce, by simp [exec, hv, hl]⟩
  | drainSkip he hf hs hl => exact ⟨.drainSkip, by simp [exec, he, hf, hs, hl]⟩

def allMoves : List Move := [.relay, .domainInfo, .endOfStream, .pick, .complete, .loopAnnounce, .drainSkip]

/-- `Dead` is decidable: no move applies. -/
theorem dead_of_exec (v : Ver) (K : Nat) (s : St) (h : allMoves.all (fun m => exec v K m s == none) = true) :
    Dead v K s := by
  intro s' hs
  obtain ⟨m, hm⟩ := exec_complete v K s s' hs
  simp only [allMoves, List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq] at h
  cases m <;> simp_all

def runMoves (v : Ver) (K : Nat) : List Move → St → Option St
  | [], s => some s
  | m :: ms, s => (exec v K m s).bind (runMoves v K ms)

inductive Reach (v : Ver) (K : Nat) : St → St → Prop
  | refl (s : St) : Reach v K s s
  | tail (s t u : St) : Reach v K s t → Step v K t u → Reach v K s u

theorem Reach.head {v K} {s t u : St} (h : Step v K s t) (r : Reach v K t u) : Reach v K s u := by
  induction r with
  | refl => exact .tail _ _ _ (.refl _) h
  | tail _ _ _ hs ih => exact .tail _ _ _ ih hs

theorem runMoves_reach (v : Ver) (K : Nat) : ∀ (ms : List Move) (s s' : St),
    runMoves v K ms s = some s' → Reach v K s s'
  | [], s, s', h => by cases h; exact .refl s
  | m :: ms, s, s', h => by
    simp only [runMoves, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, hr⟩ := h
    exact Reach.head (exec_sound v K m s t ht) (runMoves_reach v K ms t s' hr)

/-! ## The upstream assumption -/

/-- After data of `t` comes an announcement past `t`, or the end of stream. -/
def dense (t : Nat) : List Item → Prop
  | [] => False
  | .eos :: _ => True
  | .ann T :: _ => t < T
  | .data _ :: _ => False

/-- `Good lo sc`: what is left of the channel honours the oldest-possible contract above
`lo` (data and announcements at least `lo`, data strictly increasing, nothing older than an
announcement after it), every data is followed by an announcement past it (`dense`), and it
ends with the end of stream. -/
def Good (lo : Nat) : List Item → Prop
  | [] => False
  | .eos :: r => r = []
  | .ann T :: r => lo ≤ T ∧ Good T r
  | .data t :: r => lo ≤ t ∧ dense t r ∧ Good (t + 1) r

/-- The data timeslices of a channel, in order. -/
def dataOf : List Item → List Nat
  | [] => []
  | .data t :: r => t :: dataOf r
  | .ann _ :: r => dataOf r
  | .eos :: r => dataOf r

/-- Every slot is below the oldest possible input, or the announcement past it is next on
the channel. -/
def covered (x : Nat) : List Item → Prop
  | [] => True
  | .eos :: _ => True
  | .ann T :: _ => x < T
  | .data _ :: _ => False

/-! ## The invariant -/

structure Inv (D : List Nat) (s : St) : Prop where
  lastNext : s.last ≤ s.next
  nextSlots : ∀ x ∈ s.slots, s.next ≤ x
  sorted : s.slots.Pairwise (· < ·)
  cov : ∀ x ∈ s.slots, x < s.opi ∨ covered x s.chan
  chanOk : (s.eos = true ∧ s.chan = []) ∨
    (s.eos = false ∧ ∃ lo, Good lo s.chan ∧ s.opi ≤ lo ∧ s.next ≤ lo ∧ ∀ x ∈ s.slots, x < lo)
  logD : s.log ++ s.slots ++ dataOf s.chan = D

theorem inv_init (sc : List Item) (h : Good 0 sc) : Inv (dataOf sc) (init sc) where
  lastNext := Nat.le_refl _
  nextSlots := by simp [init]
  sorted := List.Pairwise.nil
  cov := by simp [init]
  chanOk := Or.inr ⟨rfl, 0, h, Nat.le_refl _, Nat.le_refl _, by simp [init]⟩
  logD := by simp [init]

theorem oldestOut_le_slot (s : St) (x : Nat) (h : x ∈ s.slots) : oldestOut s ≤ x :=
  minL_le_mem _ _ _ (List.mem_append_right _ h)

theorem oldestOut_le_opi (s : St) : oldestOut s ≤ s.opi := minL_le_d _ _

theorem inv_announce {D : List Nat} {s : St} (h : Inv D s) : Inv D (announce s) := by
  unfold announce
  split
  · rename_i hl
    exact {
      lastNext := Nat.le_max_right _ _
      nextSlots := fun x hx => Nat.max_le.mpr ⟨h.nextSlots x hx, oldestOut_le_slot s x hx⟩
      sorted := h.sorted
      cov := h.cov
      chanOk := by
        rcases h.chanOk with h1 | ⟨he, lo, hg, ho, hn, hs⟩
        · exact Or.inl h1
        · exact Or.inr ⟨he, lo, hg, ho,
            Nat.max_le.mpr ⟨hn, Nat.le_trans (oldestOut_le_opi s) ho⟩, hs⟩
      logD := h.logD }
  · exact h

/-- The least of a sorted list bounded below by `x` and containing `x` is its head. -/
theorem head_of_min (l : List Nat) (x : Nat) (hs : l.Pairwise (· < ·)) (hm : x ∈ l)
    (hle : ∀ y ∈ l, x ≤ y) : l = x :: l.erase x := by
  cases l with
  | nil => exact absurd hm List.not_mem_nil
  | cons a t =>
    rcases List.mem_cons.mp hm with e | h'
    · subst e; simp
    · have hax : a < x := List.rel_of_pairwise_cons hs h'
      have := hle a (List.mem_cons_self ..)
      omega

theorem inv_step {D : List Nat} {v : Ver} {K : Nat} {s s' : St} (h : Inv D s) (hs : Step v K s s') :
    Inv D s' := by
  cases hs with
  | relay t r hc hl =>
    rcases h.chanOk with ⟨_, h1⟩ | ⟨he, lo, hg, ho, hn, hsl⟩
    · rw [hc] at h1; cases h1
    · rw [hc] at hg
      simp only [Good] at hg
      obtain ⟨hlo, hd, hg'⟩ := hg
      have hlt : ∀ x ∈ s.slots, x < t := fun x hx => Nat.lt_of_lt_of_le (hsl x hx) hlo
      exact {
        lastNext := h.lastNext
        nextSlots := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact h.nextSlots x hx
          · simp at hx; dsimp only; omega
        sorted := List.pairwise_append.mpr ⟨h.sorted, List.pairwise_singleton _ _,
          fun a ha b hb => by simp at hb; subst hb; exact hlt a ha⟩
        cov := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · rcases h.cov x hx with h1 | h1
            · exact Or.inl h1
            · rw [hc] at h1; simp [covered] at h1
          · simp at hx; subst hx
            right
            match r, hd with
            | .eos :: _, _ => simp [covered]
            | .ann T :: _, hd => simpa [covered, dense] using hd
        chanOk := Or.inr ⟨he, t + 1, hg', by dsimp only; omega, by dsimp only; omega, by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · have := hlt x hx; omega
          · simp at hx; omega⟩
        logD := by rw [← h.logD, hc]; simp [dataOf] }
  | domainInfo T r hc =>
    apply inv_announce
    rcases h.chanOk with ⟨_, h1⟩ | ⟨he, lo, hg, ho, hn, hsl⟩
    · rw [hc] at h1; cases h1
    · rw [hc] at hg
      simp only [Good] at hg
      obtain ⟨hlo, hg'⟩ := hg
      exact {
        lastNext := h.lastNext
        nextSlots := h.nextSlots
        sorted := h.sorted
        cov := by
          intro x hx
          left
          rcases h.cov x hx with h1 | h1
          · show x < T; omega
          · rw [hc] at h1; simpa [covered] using h1
        chanOk := Or.inr ⟨he, T, hg', Nat.le_refl _, by simp; omega, by
          intro x hx; have := hsl x hx; simp; omega⟩
        logD := by rw [← h.logD, hc]; simp [dataOf] }
  | endOfStream r hc =>
    rcases h.chanOk with ⟨_, h1⟩ | ⟨he, lo, hg, ho, hn, hsl⟩
    · rw [hc] at h1; cases h1
    · rw [hc] at hg
      simp only [Good] at hg
      subst hg
      exact {
        lastNext := h.lastNext
        nextSlots := h.nextSlots
        sorted := h.sorted
        cov := fun x _ => Or.inr (by simp [covered])
        chanOk := Or.inl ⟨rfl, rfl⟩
        logD := by rw [← h.logD, hc]; simp [dataOf] }
  | pick hf hm =>
    have hhead := head_of_min s.slots s.next h.sorted hm h.nextSlots
    have hsorted := h.sorted
    rw [hhead] at hsorted
    have hgt : ∀ y ∈ s.slots.erase s.next, s.next < y := fun y hy => List.rel_of_pairwise_cons hsorted hy
    have hsub : ∀ y ∈ s.slots.erase s.next, y ∈ s.slots := fun y hy => List.mem_of_mem_erase hy
    exact {
      lastNext := by have := h.lastNext; simp; omega
      nextSlots := fun y hy => hgt y hy
      sorted := (List.pairwise_cons.mp hsorted).2
      cov := fun y hy => h.cov y (hsub y hy)
      chanOk := by
        rcases h.chanOk with h1 | ⟨he, lo, hg, ho, hn, hsl⟩
        · exact Or.inl h1
        · exact Or.inr ⟨he, lo, hg, ho, hsl _ hm, fun y hy => hsl y (hsub y hy)⟩
      logD := by
        have := h.logD
        rw [hhead] at this
        simpa using this }
  | complete f hf =>
    exact { lastNext := h.lastNext, nextSlots := h.nextSlots, sorted := h.sorted, cov := h.cov,
            chanOk := h.chanOk, logD := h.logD }
  | loopAnnounce _ _ => exact inv_announce h
  | drainSkip he hf hne hl =>
    rcases h.chanOk with ⟨_, hc⟩ | ⟨he', _⟩
    · exact {
        lastNext := by have := h.lastNext; simp; omega
        nextSlots := fun x hx => lmin_le _ x hx
        sorted := h.sorted
        cov := h.cov
        chanOk := Or.inl ⟨he, hc⟩
        logD := h.logD }
    · rw [he] at he'; cases he'

theorem inv_reach {D : List Nat} {v : Ver} {K : Nat} {s t : St} (h : Inv D s) (r : Reach v K s t) :
    Inv D t := by
  induction r with
  | refl => exact h
  | tail _ _ _ hs ih => exact inv_step ih hs

/-! ## Result 2: with 107d99854bf1 no reachable state is stuck short of the end -/

theorem fix_no_deadlock {D : List Nat} {K : Nat} {s : St} (hK : 1 ≤ K) (h : Inv D s)
    (hd : Dead .fix K s) : Final s := by
  have hfly : s.fly = none := by
    cases hf : s.fly with
    | none => rfl
    | some f => exact absurd (Step.complete s f hf) (hd _)
  -- the pick and the skip are off
  have hnopick : s.next ∉ s.slots := fun hm => hd _ (Step.pick s hfly hm)
  match hc : s.chan with
  | [] =>
    refine ⟨hc, ?_, hfly⟩
    have he : s.eos = true := by
      rcases h.chanOk with ⟨he, _⟩ | ⟨_, lo, hg, _⟩
      · exact he
      · rw [hc] at hg; cases hg
    cases hsl : s.slots with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hne : s.slots ≠ [] := by simp [hsl]
      have hmem := lmin_mem s.slots hne
      have hle := h.nextSlots _ hmem
      by_cases hlt : s.next < lmin s.slots
      · exact hd _ (Step.drainSkip s he hfly hne hlt)
      · have : s.next = lmin s.slots := by omega
        exact hnopick (this ▸ hmem)
  | .ann T :: r => exact absurd (Step.domainInfo s T r hc) (hd _)
  | .eos :: r => exact absurd (Step.endOfStream s r hc) (hd _)
  | .data t :: r =>
    exfalso
    by_cases hl : s.slots.length < K
    · exact hd _ (Step.relay s t r hc hl)
    · obtain ⟨x, hx⟩ : ∃ x, x ∈ s.slots := by
        cases hsl : s.slots with
        | nil => rw [hsl] at hl; simp at hl; omega
        | cons x _ => exact ⟨x, by simp⟩
      have hbelow : ∀ y ∈ s.slots, y < s.opi := fun y hy => by
        rcases h.cov y hy with h1 | h1
        · exact h1
        · rw [hc] at h1; simp [covered] at h1
      have hO : oldestOut s = minL s.slots s.opi := by simp [oldestOut, hfly]
      have hOmem : oldestOut s ∈ s.slots := by
        rcases minL_mem_or s.slots s.opi with h1 | h1
        · rw [hO]; exact h1
        · have := minL_le_mem s.slots s.opi x hx
          have := hbelow x hx
          omega
      have h1 := h.nextSlots _ hOmem
      have h2 := h.lastNext
      by_cases hlt : s.last < oldestOut s
      · exact hd _ (Step.loopAnnounce s rfl hlt)
      · have : s.next = oldestOut s := by omega
        exact hnopick (this ▸ hOmem)

/-- The measure: (channel and slots and flight, oldest-possible headroom, skip headroom). -/
def mu (s : St) : Nat × Nat × Nat :=
  (3 * s.chan.length + 2 * s.slots.length + (if s.fly.isSome then 1 else 0),
   s.opi - s.last, lmin s.slots - s.next)

def LexLt : Nat × Nat × Nat → Nat × Nat × Nat → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

theorem lexLt_wf : WellFounded LexLt :=
  (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩)).wf

theorem announce_mu (s : St) (h : s.last < oldestOut s) :
    LexLt (mu (announce s)) (mu s) := by
  have := oldestOut_le_opi s
  unfold announce; simp only [h, ite_true]; unfold mu LexLt
  exact Prod.Lex.right _ (Prod.Lex.left _ _ (by dsimp only; omega))

/-- Every step decreases `mu`: no run takes infinitely many steps. -/
theorem step_dec {v : Ver} {K : Nat} {s s' : St} (hs : Step v K s s') : LexLt (mu s') (mu s) := by
  cases hs with
  | relay t r hc hl =>
    apply Prod.Lex.left; simp [hc]; omega
  | domainInfo T r hc =>
    apply Prod.Lex.left; simp [hc]
  | endOfStream r hc => apply Prod.Lex.left; simp [hc]
  | pick hf hm =>
    apply Prod.Lex.left
    have := List.length_erase_of_mem hm
    have : 0 < s.slots.length := List.length_pos_of_mem hm
    simp [hf]; omega
  | complete f hf => apply Prod.Lex.left; simp [hf]
  | loopAnnounce _ hl => exact announce_mu s hl
  | drainSkip _ _ _ hl =>
    simp only [mu, LexLt]
    exact Prod.Lex.right _ (Prod.Lex.right _ (by simp; omega))

/-! ## Runs and fairness -/

/-- A run: each move is a step or a stutter. -/
def Run (v : Ver) (K : Nat) (r : Nat → St) : Prop := ∀ n, Step v K (r n) (r (n + 1)) ∨ r (n + 1) = r n

/-- The run does not stop while a step is enabled (implied by weak fairness of each step:
the pool eventually picks a ready slot, the loop eventually reads its channel and runs its
end-of-iteration code, a dispatch eventually ends). -/
def Progress (v : Ver) (K : Nat) (r : Nat → St) : Prop :=
  ∀ n, (∃ s', Step v K (r n) s') → ∃ m, n ≤ m ∧ Step v K (r m) (r (m + 1))

theorem first_step {v : Ver} {K : Nat} {r : Nat → St} (hr : Run v K r) :
    ∀ (d k : Nat), Step v K (r (k + d)) (r (k + d + 1)) → ∃ m, k ≤ m ∧ r m = r k ∧ Step v K (r m) (r (m + 1))
  | 0, k, h => ⟨k, Nat.le_refl _, rfl, h⟩
  | d + 1, k, h => by
    rcases hr k with hs | he
    · exact ⟨k, Nat.le_refl _, rfl, hs⟩
    · obtain ⟨m, hm, hmr, hms⟩ := first_step hr d (k + 1) (by
        have e1 : k + 1 + d = k + (d + 1) := by omega
        rw [e1]; exact h)
      exact ⟨m, by omega, hmr.trans he, hms⟩

theorem inv_run {D : List Nat} {v : Ver} {K : Nat} {r : Nat → St} (hr : Run v K r) (h0 : Inv D (r 0)) :
    ∀ n, Inv D (r n)
  | 0 => h0
  | n + 1 => by
    rcases hr n with hs | he
    · exact inv_step (inv_run hr h0 n) hs
    · rw [he]; exact inv_run hr h0 n

theorem fix_live_aux {D : List Nat} {K : Nat} {r : Nat → St} (hK : 1 ≤ K) (hr : Run .fix K r)
    (hp : Progress .fix K r) (hi : ∀ n, Inv D (r n)) (n : Nat) : ∃ k, Final (r k) := by
  induction hmu : mu (r n) using lexLt_wf.induction generalizing n with
  | _ x ih =>
    by_cases hd : Dead .fix K (r n)
    · exact ⟨n, fix_no_deadlock hK (hi n) hd⟩
    · have : ∃ s', Step .fix K (r n) s' := Classical.byContradiction fun hn => hd fun s' hs => hn ⟨s', hs⟩
      obtain ⟨m₀, hm₀, hs₀⟩ := hp n this
      obtain ⟨m, _, hmr, hms⟩ := first_step hr (m₀ - n) n (by rw [Nat.add_sub_cancel' hm₀]; exact hs₀)
      have hlt : LexLt (mu (r (m + 1))) x := by rw [← hmu, ← hmr]; exact step_dec hms
      exact ih _ hlt (m + 1) rfl

/-- **Result 2.** With 107d99854bf1, from the start, under `Progress`, every run reaches the
end: channel read, no slot occupied, nothing in flight, and exactly the data upstream sent
consumed, in order. -/
theorem fix_live (sc : List Item) (hG : Good 0 sc) (K : Nat) (hK : 1 ≤ K) (r : Nat → St)
    (h0 : r 0 = init sc) (hr : Run .fix K r) (hp : Progress .fix K r) :
    ∃ n, Final (r n) ∧ (r n).log = dataOf sc := by
  have hi : ∀ n, Inv (dataOf sc) (r n) := inv_run hr (h0 ▸ inv_init sc hG)
  obtain ⟨n, hf⟩ := fix_live_aux hK hr hp hi 0
  refine ⟨n, hf, ?_⟩
  have := (hi n).logD
  rw [hf.1, hf.2.1] at this
  simpa [dataOf] using this

/-- Every slot occupied at some point of such a run is consumed later (and none twice). -/
theorem fix_every_slot (sc : List Item) (hG : Good 0 sc) (K : Nat) (hK : 1 ≤ K) (r : Nat → St)
    (h0 : r 0 = init sc) (hr : Run .fix K r) (hp : Progress .fix K r) (n x : Nat) (hx : x ∈ (r n).slots) :
    ∃ k, Final (r k) ∧ x ∈ (r k).log := by
  obtain ⟨k, hf, hl⟩ := fix_live sc hG K hK r h0 hr hp
  refine ⟨k, hf, ?_⟩
  have := (inv_run (D := dataOf sc) hr (h0 ▸ inv_init sc hG) n).logD
  rw [hl, ← this]; simp [hx]

/-! ## Result 1: before 107d99854bf1 it hangs, with the best upstream there is -/

/-- Each data followed by an announcement past it: data 0, 2, 4, 6 (lane 1 of the
time-pipelined producer ended at once, so odd timeslices never exist). -/
def hangScript : List Item :=
  [.data 0, .ann 1, .data 2, .ann 3, .data 4, .ann 5, .data 6, .ann 7, .eos]

theorem hangScript_good : Good 0 hangScript := by simp [hangScript, Good, dense]

/-- Relay 0, a pool thread picks it; while its dispatch runs, announcements 1, 3, 5 and data
2, 4 come in; each announcement finds the oldest possible output held at 0 by the dispatch
(relayed-1: "Not sending already sent value: 0"). Then the dispatch ends, and nothing
recomputes it. -/
def hangMoves : List Move :=
  [.relay, .pick, .domainInfo, .relay, .domainInfo, .relay, .domainInfo, .complete]

def hangSt : St :=
  { chan := [.data 6, .ann 7, .eos], slots := [2, 4], opi := 5, last := 0, next := 1,
    fly := none, eos := false, log := [0] }

theorem hang_trace : runMoves .pre 2 hangMoves (init hangScript) = some hangSt := by decide

theorem hang_dead : Dead .pre 2 hangSt := dead_of_exec _ _ _ (by decide)

/-- **Result 1.** Before 107d99854bf1, an ordered device with 2 slots and an upstream which
announces past every timeslice right after its data reaches a state with every slot full,
none consumable in order, nothing in flight and no step enabled; the end of stream stays on
the channel for ever. -/
theorem pre_hang :
    Reach .pre 2 (init hangScript) hangSt ∧ hangSt.slots.length = 2 ∧
    (∀ x ∈ hangSt.slots, x ≠ hangSt.next) ∧ hangSt.fly = none ∧ Dead .pre 2 hangSt ∧
    ¬ Final hangSt := by
  refine ⟨runMoves_reach _ _ _ _ _ hang_trace, rfl, by decide, rfl, hang_dead, ?_⟩
  simp [Final, hangSt]

theorem pre_hang_eos : Item.eos ∈ hangSt.chan ∧ hangSt.eos = false := by decide

/-- The same state under 107d99854bf1 is not stuck: the end-of-iteration announce computes 2
and moves `nextTimeslice` there, and the run goes to the end. -/
def fixMoves : List Move :=
  [.loopAnnounce, .pick, .complete, .loopAnnounce, .pick, .complete, .relay, .domainInfo,
   .pick, .complete, .endOfStream]

theorem fix_from_hang :
    (runMoves .fix 2 fixMoves hangSt).map (fun s => (s.chan, s.slots, s.fly, s.log)) =
      some ([], [], none, [0, 2, 4, 6]) := by decide

/-! ## Result 3: the announcement assumption is needed -/

/-- Upstream sends data 2, 4, 6 without announcing past 1 first (not `Good`). -/
def gapScript : List Item := [.data 0, .ann 1, .data 2, .data 4, .data 6, .eos]

theorem gapScript_not_good : ¬ Good 0 gapScript := by simp [gapScript, Good, dense]

def gapSt : St :=
  { chan := [.data 6, .eos], slots := [2, 4], opi := 1, last := 1, next := 1,
    fly := none, eos := false, log := [0] }

theorem gap_trace :
    runMoves .fix 2 [.relay, .pick, .complete, .domainInfo, .relay, .relay] (init gapScript) = some gapSt := by
  decide

theorem fix_needs_announcements :
    Reach .fix 2 (init gapScript) gapSt ∧ Dead .fix 2 gapSt ∧ ¬ Final gapSt :=
  ⟨runMoves_reach _ _ _ _ _ gap_trace, dead_of_exec _ _ _ (by decide), by simp [Final, gapSt]⟩

end DPL.Ordered
