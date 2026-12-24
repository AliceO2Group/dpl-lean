import DplLean.Basic

/-!
# The outbound hand-off of ktf's MT stack (part 1)

Model of the device's outbound queue and of what is put on it, at the
granularity of the C++ locks, at the tip of ktf's MT stack, O2 b3a495d5ee98:
31 commits on remote/dev 73f2b83c8f62, the stack of ae4d36d2fb3d rebased (same trees
apart from dev's own changes; the commit hashes below are those of the rebased stack).

What is where (2026-12-15):

* **On dev** (remote/dev 57bee18751eb): the `OutboundQueue` itself (796807fa3586,
  submitted as 57bee18751eb, the only change since 73f2b83c8f62), the root #16342 (`DataRelayer::completeSlot`,
  e0117406d359) and PR 1, #16359 (9ea9593f8437 "route completions through a
  per-processor queue" and f70f73558d58 "add a bounded hand-off for completed slots", the
  stack's aab8d7a006ec / 32df56de4b19): the `CompletedSlots` round trip in
  `getInputSpan`, which this model does not need (it sits between `completeSlot` and the
  action, on the stream). `DataProcessingHelpers::broadcastOldestPossibleTimeslice`,
  `DataProcessingDevice::doRun` and `CompletionPolicyHelpers::processWhenAny` are cited
  here but the stack does not change them: they are checked at dev.
* **PR 2**, O2 #16365 (head 91f193b9116c: the local 796807fa3586..6cda3f547ed0 as
  submitted, eight commits on remote/dev 57bee18751eb, same diffs; on dev since, merged
  unchanged as 22374fc96173..a1e17dc7cb07 in remote/dev ed96b9425bee; OutboundPR2.lean has
  the map): everything this module routes through the queue. `push`, and the queue as
  cited, are from c04a874af982 "make the hand-off queues safe for many threads"; the outputs
  (`DataProcessor::doSend`, d5c35657da94), forwarding (adc221a95ed0), the oldest possible
  timeslice (924f638fb56a), the end of stream (970ff54cdb0d), `Flags.cas` (683e8ebcb2df),
  `Flags.hold` and `Flags.markFirst` with `markAsDispatching` /
  `updateOldestPossibleOutput` (02b4c4998837), the early dispatch (6cda3f547ed0).
* **Only on the stack, after PR 2**: `Flags.asQueuer` (410a01e526cc, with
  `OutboundItem::dataProcessorId` and `queueOutbound` as cited), the picked slots that
  `validateSlot` never drops (8237733a0738) and that the pick skips (the F1 fix,
  `getReadyToProcess`, `completeSlot` with the timeslice check: 9e532ddd7915, which also
  brings the reentrant streams), and `drainOutbound`, `sendEndOfStream`,
  `doSendOldestPossibleTimeframe` as cited (later versions from 3dd6000d946b and
  7ad513a8588d; PR 2 has earlier ones, the same as far as the model goes:
  OutboundPR2.lean). `Flags.keepPicked` is 8237733a0738, `Flags.noRepick` is
  9e532ddd7915 with the `dispatchMutex` of 61e9fff9e543.

The theorems are proved for any flags which have what they need, so for the tip
(`Flags.current`, all flags set). OutboundPR2.lean says which hold at PR 2
(`Flags.pr2`: `hold`, `markFirst`, `cas`; not `asQueuer`, `keepPicked`, `noRepick`). Every citation of stack code not on dev is `unchecked: stack` in citations.json (what came with #16376 is checked),
with the commit from which the cited code is as cited and whether that is in PR 2.
Old hashes (ae4d36d2fb3d stack) → rebased: 38cc0180e029 → 796807fa3586, c1893654c5b8 →
c04a874af982, 89859b31d935 → d5c35657da94, d0496e52e833 → adc221a95ed0, 3ac3a16e1a0c →
970ff54cdb0d, de07ebc4ab28 → 683e8ebcb2df, 43aa6e2da3c8 → 02b4c4998837, cf6226d58ae9 →
6cda3f547ed0, b0d01fd83b4f → 410a01e526cc, 0bf60bcc50f5 → 8237733a0738, 16e8cec36d6f →
9e532ddd7915, 083fad271611 → 8baaf10db471.

C++ elements and the steps which stand for them:

* `OutboundQueue` (include/Framework/OutboundQueue.h, src/OutboundQueue.cxx,
  796807fa3586, c04a874af982): a FIFO. `OutboundQueue::push` and
  `OutboundQueue::pop` are only ever called under the device-wide recursive
  `outboundMutex` (src/DataProcessingHelpers.cxx, anonymous namespace), held by
  `DataProcessingHelpers::queueOutbound` and `DataProcessingHelpers::drainOutbound`.
  So a push is one atomic append (`Sys.push`) and a drain pops in order. The
  model lets a drain pop one item at a time (`Ev.drain`) and lets other pushes
  interleave between pops; the C++ holds the lock for the whole
  `while (outbound.pop(item))` loop, so the model has more interleavings
  (sound for the safety properties below).
* `OutboundItem::dataProcessorId` and `drainOutbound`'s
  `drainer.forDataProcessor(item.dataProcessorId)` (410a01e526cc): `Flags.asQueuer`.
* Producers of data items (`Kind.data`): `DataProcessor::doSend` (src/DataProcessor.cxx,
  d5c35657da94), `forwardInputs` (src/DataProcessingDevice.cxx, adc221a95ed0),
  the early dispatch outputs (6cda3f547ed0). All of them run on the stream which
  dispatches the action, after `getInputSpan` (= `markAsDispatching` +
  `DataRelayer::completeSlot`) and before the end-of-batch
  `markAsDispatching({INVALID}, dispatching)` in
  `DataProcessingDevice::tryDispatchComputation`.
* Oldest possible announcements (`Kind.oldest`): `TimesliceIndex::updateOldestPossibleOutput`
  (src/TimesliceIndex.cxx) computes the value: first the oldest possible input,
  then a scan of the valid slots (`Ev.scan`), then, under `mDispatchingMutex`,
  the oldest of `mDispatching` (`Ev.readD`, 02b4c4998837, `Flags.hold`). The
  value is then announced per channel by `DataProcessingHelpers::sendOldestPossibleTimeframe`
  (both overloads), which since 683e8ebcb2df checks `state.oldestForChannel`,
  queues (`doSendOldestPossibleTimeframe`) and records under `outboundMutex`
  (`Ev.ann`, `Flags.cas`); before it, check (`Ev.check`), queue (`Ev.pushA`)
  and record (`Ev.setA`) were three steps. The announcer may be the loop
  (`announceOldestPossibleOutput`, the AsyncQueue `decongestionCallback`) or a
  pool thread (`decongestionCallbackLate` from late forwarding; the
  decongestion service's postForwarding in the first device). An announcer can
  hold a computed value for any time before announcing it (cached
  `getOldestPossibleOutput()` values passed to `forwardInputs`), so stale values
  are covered.
* The stream side of 02b4c4998837: `TimesliceIndex::markAsDispatching` before
  `completeSlot` in `getInputSpan` ("Before the slot is freed", `Flags.markFirst`).
  One action per dispatch is modelled; in a batch, the next action's
  `markAsDispatching(ts', ts)` replaces `ts` only after `ts`'s outputs were
  queued (they are queued in the FinaliseOutputs callbacks of the action), which
  is what `Ev.fin` does.
* `DataProcessingHelpers::sendEndOfStream` (970ff54cdb0d): `Ev.eos`.
* Slots: `TimesliceIndex` valid / picked (8237733a0738), relayed by
  `DataRelayer::relay` (`Ev.relay`, upstream contract: not older than the
  oldest possible input), dropped by `TimesliceIndex::validateSlot` (`Ev.drop`:
  never a picked one with `Flags.keepPicked`), picked by
  `DataRelayer::getReadyToProcess` (`Ev.pick`: never a picked one with
  `Flags.noRepick`), freed by `DataRelayer::completeSlot` (`Ev.free`). Without
  `keepPicked` the drop leaves the ghost `picked` set, so the slot is not relayed
  into again before its stream frees it (fewer behaviours than PR 2's C++; only
  counterexamples use that flag value).
  The completion policy is abstracted away: any valid, unpicked slot may be
  picked (more behaviours, sound for safety).

Left out: the forwarding of what `prunePending` drops (it runs on the loop,
between the drop and the loop's own announcement), payloads, FairMQ.

**In O2 #16376** (MT PR 3, merged as 828b3dec855a..97ae25d428d9) the commits of ktf's stack cited here are:
8237733a0738 → 9e2b6ce72857, 7ad513a8588d → 828b3dec855a, 61e9fff9e543 → c00fec70e13d,
0bf60bcc50f5 → 9e2b6ce72857, 083fad271611 → a6e1048abcd7, 8baaf10db471 → a6e1048abcd7. The
patches are the same; the analysis above stays at the revisions it names.
-/

namespace DPL.Outbound

inductive Kind | data | oldest | eos
  deriving DecidableEq, Repr

/-- `OutboundItem`: kind, channel, timeslice (data) or announced value (oldest),
and the data processor which queued it. -/
structure Item where
  kind : Kind
  ch : Nat
  v : Nat
  dp : Nat := 0
  deriving DecidableEq, Repr

structure Flags where
  /-- 02b4c4998837: the oldest possible output is held at the oldest dispatch in flight. -/
  hold : Bool := true
  /-- getInputSpan marks the dispatch before `completeSlot` frees the slot. -/
  markFirst : Bool := true
  /-- 683e8ebcb2df: check and record the last value sent, under `outboundMutex`. -/
  cas : Bool := true
  /-- 410a01e526cc: drain an item as the data processor which queued it. -/
  asQueuer : Bool := true
  /-- 8237733a0738: `TimesliceIndex::validateSlot` keeps a slot which
  `getReadyToProcess` handed out and `completeSlot` has not consumed yet. Without it a
  new oldest possible input drops (invalidates) the picked slot. -/
  keepPicked : Bool := true
  /-- 9e532ddd7915 (the F1 fix): `getReadyToProcess` skips a picked slot, and
  61e9fff9e543's `dispatchMutex` serialises the streams of a processor which is not
  reentrant. Without either, a second stream can be handed a slot the first has picked
  and not completed. -/
  noRepick : Bool := true
  deriving DecidableEq, Repr

/-- The flags at the stack tip b3a495d5ee98 (old tip ae4d36d2fb3d). -/
def Flags.current : Flags := {}

structure Slot where
  ts : Nat := 0
  valid : Bool := false
  picked : Bool := false
  deriving DecidableEq, Repr

inductive Ph | idle | picked | marked | freed
  deriving DecidableEq, Repr

/-- A stream dispatching one action of the data processor. `mark` is its entry in
`TimesliceIndex::mDispatching`. -/
structure St where
  ph : Ph := .idle
  slot : Nat := 0
  ts : Nat := 0
  mark : Option Nat := none
  dp : Nat := 0
  deriving DecidableEq, Repr

/-- A thread computing and announcing an oldest possible output. -/
inductive APh
  | idle
  | scanned (m : Nat)
  | computed (v : Nat)
  | checked (ch v : Nat)
  | pushed (ch v : Nat)
  deriving DecidableEq, Repr

structure Sys where
  f : Flags
  nSlots : Nat
  nStreams : Nat
  oldestIn : Nat
  slots : Nat → Slot
  streams : Nat → St
  anns : Nat → APh
  /-- `OutputChannelState::oldestForChannel` (and the forward one), per channel. -/
  lastSent : Nat → Nat
  queue : List Item
  /-- What went out, in order, with the data processor whose services sent it. -/
  sent : List (Nat × Item)
  /-- Ghost: every push, in push order. -/
  log : List Item

/-- The minimum of `m` and of `g k` over `k < n`. -/
def fmin (g : Nat → Option Nat) : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m => fmin g n (match g n with | some t => min m t | none => m)

theorem fmin_le_init (g : Nat → Option Nat) : ∀ n m, fmin g n m ≤ m
  | 0, m => Nat.le_refl m
  | n + 1, m => by
    simp only [fmin]
    refine Nat.le_trans (fmin_le_init g n _) ?_
    split <;> omega

theorem fmin_le (g : Nat → Option Nat) : ∀ n m k t, k < n → g k = some t → fmin g n m ≤ t
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, m, k, t, hk, hg => by
    simp only [fmin]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact fmin_le g n _ k t hk hg
    · refine Nat.le_trans (fmin_le_init g _ _) ?_
      rw [hg]; exact Nat.min_le_right _ _

namespace Sys

def slotTs (s : Sys) (k : Nat) : Option Nat :=
  if (s.slots k).valid then some (s.slots k).ts else none

def push (s : Sys) (it : Item) : Sys :=
  { s with queue := s.queue ++ [it], log := s.log ++ [it] }

end Sys

/-- `markAsDispatching(ts, previous)` as seen by the stream. -/
def markSt (st : St) : St :=
  { st with mark := some st.ts, ph := if st.ph = .picked then .marked else .freed }

@[simp] theorem markSt_ts (st : St) : (markSt st).ts = st.ts := rfl
@[simp] theorem markSt_slot (st : St) : (markSt st).slot = st.slot := rfl
@[simp] theorem markSt_mark (st : St) : (markSt st).mark = some st.ts := rfl
@[simp] theorem markSt_dp (st : St) : (markSt st).dp = st.dp := rfl
theorem markSt_ph (st : St) : (markSt st).ph = if st.ph = .picked then .marked else .freed := rfl

inductive Ev
  | relay (k t : Nat)
  | upIn (v : Nat)
  | drop (k : Nat)
  | pick (i k : Nat)
  | mark (i : Nat)
  | free (i : Nat)
  | out (i ch : Nat)
  | fin (i : Nat)
  | scan (a : Nat)
  | readD (a : Nat)
  | ann (a ch : Nat)
  | check (a ch : Nat)
  | pushA (a : Nat)
  | setA (a : Nat)
  | done (a : Nat)
  | eos (ch : Nat)
  | drain (d : Nat)
  deriving DecidableEq, Repr

open Sys

/-- One atomic step. `none` when the step is not enabled. -/
def step (s : Sys) : Ev → Option Sys
  | .relay k t =>
    if k < s.nSlots ∧ (s.slots k).valid = false ∧ (s.slots k).picked = false ∧ s.oldestIn ≤ t then
      some { s with slots := upd s.slots k { ts := t, valid := true, picked := false } }
    else none
  | .upIn v => if s.oldestIn ≤ v then some { s with oldestIn := v } else none
  | .drop k =>
    if k < s.nSlots ∧ (s.slots k).valid = true ∧ ((s.slots k).picked = false ∨ s.f.keepPicked = false) ∧
        (s.slots k).ts < s.oldestIn then
      some { s with slots := upd s.slots k { s.slots k with valid := false } }
    else none
  | .pick i k =>
    if i < s.nStreams ∧ k < s.nSlots ∧ (s.streams i).ph = .idle ∧ (s.slots k).valid = true ∧
        ((s.slots k).picked = false ∨ s.f.noRepick = false) then
      some { s with
        slots := upd s.slots k { s.slots k with picked := true }
        streams := upd s.streams i { s.streams i with ph := .picked, slot := k, ts := (s.slots k).ts, mark := none } }
    else none
  | .mark i =>
    let st := s.streams i
    if i < s.nStreams ∧ st.mark = none ∧ (st.ph = .picked ∨ st.ph = .freed) then
      some { s with streams := upd s.streams i (markSt st) }
    else none
  | .free i =>
    let st := s.streams i
    if i < s.nStreams ∧ (st.ph = .marked ∨ (st.ph = .picked ∧ s.f.markFirst = false)) then
      some { s with
        slots := upd s.slots st.slot { s.slots st.slot with valid := false, picked := false }
        streams := upd s.streams i { st with ph := .freed } }
    else none
  | .out i ch =>
    let st := s.streams i
    if i < s.nStreams ∧ st.ph = .freed ∧ st.mark.isSome then
      some (s.push { kind := .data, ch := ch, v := st.ts, dp := st.dp })
    else none
  | .fin i =>
    let st := s.streams i
    if i < s.nStreams ∧ st.ph = .freed ∧ st.mark.isSome then
      some { s with streams := upd s.streams i { st with ph := .idle, mark := none } }
    else none
  | .scan a =>
    if s.anns a = .idle then
      some { s with anns := upd s.anns a (.scanned (fmin s.slotTs s.nSlots s.oldestIn)) }
    else none
  | .readD a =>
    match s.anns a with
    | .scanned m =>
      let v := if s.f.hold then fmin (fun i => (s.streams i).mark) s.nStreams m else m
      some { s with anns := upd s.anns a (.computed v) }
    | _ => none
  | .ann a ch =>
    match s.anns a with
    | .computed v =>
      if s.f.cas = true ∧ s.lastSent ch < v then
        some { s.push { kind := .oldest, ch := ch, v := v } with lastSent := upd s.lastSent ch v }
      else none
    | _ => none
  | .check a ch =>
    match s.anns a with
    | .computed v =>
      if s.f.cas = false ∧ s.lastSent ch < v then some { s with anns := upd s.anns a (.checked ch v) } else none
    | _ => none
  | .pushA a =>
    match s.anns a with
    | .checked ch v => some { s.push { kind := .oldest, ch := ch, v := v } with anns := upd s.anns a (.pushed ch v) }
    | _ => none
  | .setA a =>
    match s.anns a with
    | .pushed ch v => some { s with lastSent := upd s.lastSent ch v, anns := upd s.anns a (.computed v) }
    | _ => none
  | .done a =>
    match s.anns a with
    | .computed _ => some { s with anns := upd s.anns a .idle }
    | _ => none
  | .eos ch => some (s.push { kind := .eos, ch := ch, v := 0 })
  | .drain d =>
    match s.queue with
    | it :: rest => some { s with queue := rest, sent := s.sent ++ [(if s.f.asQueuer then it.dp else d, it)] }
    | [] => none

def Sys.run (s : Sys) : List Ev → Option Sys
  | [] => some s
  | e :: es => (step s e).bind (fun s' => Sys.run s' es)

/-- A fresh device: nothing relayed, nothing queued, streams and announcers idle. -/
def Init (s : Sys) : Prop :=
  (∀ k, s.slots k = {}) ∧ (∀ i, (s.streams i).ph = .idle ∧ (s.streams i).mark = none) ∧
  (∀ a, s.anns a = .idle) ∧ (∀ ch, s.lastSent ch = 0) ∧ s.queue = [] ∧ s.sent = [] ∧ s.log = []

inductive Reach : Sys → Prop
  | init {s} : Init s → Reach s
  | step {s s' e} : Reach s → step s e = some s' → Reach s'

/-! ## The queue: FIFO, exactly once, drained by the queuer -/

theorem step_fifo {s s' : Sys} {e : Ev} (h : s.sent.map Prod.snd ++ s.queue = s.log)
    (hs : step s e = some s') : s'.sent.map Prod.snd ++ s'.queue = s'.log := by
  cases e <;> simp only [step] at hs <;>
    (repeat' first | (split at hs) | (cases hs)) <;>
    first
      | exact h
      | (rw [← List.append_assoc, h])
      | (simp only [Sys.push]; rw [← List.append_assoc, h])
      | simp_all

/-- **No item is lost or duplicated, and the order is kept**: what was sent, followed
by what is still queued, is exactly what was pushed, in push order. -/
theorem fifo {s : Sys} (h : Reach s) : s.sent.map Prod.snd ++ s.queue = s.log := by
  induction h with
  | init hi => obtain ⟨_, _, _, _, hq, hs, hl⟩ := hi; simp [hq, hs, hl]
  | step _ hs ih => exact step_fifo ih hs

/-- What went out is a prefix of what was pushed. -/
theorem sent_prefix {s : Sys} (h : Reach s) : s.sent.map Prod.snd <+: s.log :=
  ⟨s.queue, fifo h⟩

/-- Draining `n` times. -/
def drainN (d : Nat) : Nat → Sys → Option Sys
  | 0, s => some s
  | n + 1, s => (step s (.drain d)).bind (drainN d n)

/-- **The drain terminates** once producers stop: `queue.length` pops empty the queue,
and then everything pushed has been sent. -/
theorem drain_terminates (d : Nat) : ∀ (s : Sys), ∃ s', drainN d s.queue.length s = some s' ∧
    s'.queue = [] ∧ s'.sent.map Prod.snd = s.sent.map Prod.snd ++ s.queue ∧ s'.log = s.log := by
  intro s
  generalize hn : s.queue.length = n
  induction n generalizing s with
  | zero =>
    refine ⟨s, rfl, List.eq_nil_of_length_eq_zero hn, by simp [List.eq_nil_of_length_eq_zero hn], rfl⟩
  | succ n ih =>
    match hq : s.queue with
    | [] => simp [hq] at hn
    | it :: rest =>
      let s1 : Sys := { s with queue := rest, sent := s.sent ++ [(if s.f.asQueuer then it.dp else d, it)] }
      have hs1 : step s (.drain d) = some s1 := by
        show (match s.queue with
          | it :: rest => some { s with queue := rest, sent := s.sent ++ [(if s.f.asQueuer then it.dp else d, it)] }
          | [] => none) = some s1
        rw [hq]
      have hl : s1.queue.length = n := by simp [s1]; simp [hq] at hn; omega
      obtain ⟨s', h1, h2, h3, h4⟩ := ih s1 hl
      refine ⟨s', ?_, h2, ?_, h4⟩
      · simp [drainN, hs1, h1]
      · rw [h3]; simp [s1]

/-- **410a01e526cc**: every item goes out with the services of the data processor which
queued it, whoever drains. -/
theorem drained_as_queuer {s : Sys} (h : Reach s) (hf : s.f.asQueuer = true) :
    ∀ p ∈ s.sent, p.1 = p.2.dp := by
  induction h with
  | init hi => obtain ⟨_, _, _, _, _, hs, _⟩ := hi; simp [hs]
  | @step s s' e _ hs ih =>
    have hf' : s'.f = s.f := by
      cases e <;> simp only [step] at hs <;>
        (repeat' first | (split at hs) | (cases hs)) <;> simp_all [Sys.push]
    have ih := ih (hf' ▸ hf)
    intro p hp
    cases e <;> simp only [step] at hs <;>
      (repeat' first | (split at hs) | (cases hs)) <;> simp only [Sys.push] at hp <;>
      first
        | exact ih p hp
        | (rcases List.mem_append.mp hp with hp | hp
           · exact ih p hp
           · simp only [List.mem_singleton] at hp; subst hp; simp_all)

end DPL.Outbound
