/-!
# A source at its timeframe limit: traces which stop, and what the fixes of O2 #16410 change

Source → sink with `--timeframes-rate-limit L`, O2 6d5fac0a9646 (src/ is `Framework/Core/src`)
and PR #16410 (head e224e8ab209d). `Outbound.hold` and `no_overtake` are safety only: an
oldest possible announcement never comes too early. This module asks whether it comes.

* `RateLimiter::check` (src/RateLimiter.cxx:50-82): inside its dispatch the source waits while
  `sent - consumed ≥ L`, reading the feedback channel (`srcRecv`, `srcSend`; `mSentTimeframes++` :180).
* The source announces in postForwarding (src/CommonServices.cxx:687-751, `srcAnn`): with the hold
  (src/TimesliceIndex.cxx:239-245) and the release only at src/DataProcessingDevice.cxx:2774,
  it announces the timeframe it just sent, `t`; with `releaseFirst` (the PR, before :2768), `t + 1`.
* The sink's loop, one iteration of `DataProcessingDevice::Run`: `announceOldestPossibleOutput`
  (:248-268, called at :1352; nothing without a pool, `top`), with `callbackInLoop` (the PR) then the
  DomainInfoUpdated callback (`cb`); `AsyncQueueHelpers::run` (:1355, `async`: `decongestionCallback`,
  src/CommonServices.cxx:560-593, sets `lastTimeslice`); `uv_run` (:1365, `wake`: sleeps when there
  is no message, no completion and no activity); `doPrepare` / `handleData` (:1655-1746, one
  message per channel, `recv`; for a DomainInfo first the services :2241, then the callback :2242);
  the dispatch (:1503-1509, `disp`), inline or on a pool thread (`pick`, `free`, `release`).
* The dummy sink reports the CACHED oldest possible output, only from DomainInfoUpdated
  (src/CommonDataProcessors.cxx:153-219): `report`.
* An optional second source of `M` timeframes, not limited, on a second input channel of the sink.
  When its end of stream is read the channel no longer holds back the oldest possible input
  (src/TimesliceIndex.cxx:152-167) and `handleData` calls only the services (:2248-2251), not the
  DomainInfoUpdated callback.

Left out: devices between source and sink, timers, quotas, transitions, backpressure, failed sends
of the feedback (`retryMetricCallback` retries with the latest value), drops, more than one stream.

## Results

* `stall_dev`: dev, no pool, `L = 1` stops after the first timeframe.
* `stall_fix1_pool`, `stall_fix1_pool2`: with only `releaseFirst` and a pool, `L = 1` and `L = 2` stop.
* **`stall_two_inputs`** (`L = 1`), `stall_two_inputs2` (`L = 2`): with BOTH fixes and no pool the source
  still stops, if the sink has a second input channel whose source ends first, and its end of stream is
  read after the last oldest possible timeslice of the limited source. The end of stream moves the oldest
  possible output on, `decongestionCallback` records it in `lastTimeslice`, and nobody reports it.
  `stall_two_inputs_noHold`: the same without the hold, so it is not what the hold brought.

FrameLimitProofs.lean proves that nothing stalls otherwise: one channel with both fixes, two channels with
`callbackAtEos` as well, or with a pool, for all `N`, `M` and `L ≥ 1`.
-/

namespace DPL.FrameLimit

structure Cfg where
  /-- timeframes of the limited source, and the limit -/
  N : Nat
  L : Nat
  /-- timeframes of the second source; `none`: the sink has one channel -/
  M : Option Nat := none
  pool : Bool
  hold : Bool := true
  releaseFirst : Bool
  callbackInLoop : Bool
  /-- Not in the PR: call the DomainInfoUpdated callback as well where `handleData` handles a
  completed channel (src/DataProcessingDevice.cxx:2248-2251). -/
  callbackAtEos : Bool := false
deriving DecidableEq, Repr

inductive Msg | data (t : Nat) | ann (v : Nat) | eos
deriving DecidableEq, Repr, Hashable

inductive Pc | top | cb | async | wait | recv1 | cb1 | recv2 | cb2 | disp
deriving DecidableEq, Repr, Hashable

inductive Th | idle | queued | batch (l : List Nat)
deriving DecidableEq, Repr, Hashable

structure St where
  -- limited source: timeframes sent, whether it still has to announce the last one, what it knows
  sent : Nat := 0
  mid : Bool := false
  eosS : Bool := false
  consumed : Nat := 0
  -- second source
  sent2 : Nat := 0
  mid2 : Bool := false
  eosS2 : Bool := false
  q1 : List Msg := []
  q2 : List Msg := []
  fb : List Nat := []
  -- sink
  old1 : Nat := 0
  old2 : Nat := 0
  done1 : Bool := false
  done2 : Bool := false
  oldIn : Nat := 0
  slots : List Nat := []
  mark : Option Nat := none
  /-- `mOldestPossibleOutput` -/
  cache : Nat := 0
  /-- `DecongestionService::lastTimeslice` -/
  last : Nat := 0
  /-- the posted `decongestionCallback`: timeslice of the task, value -/
  task : Option (Nat × Nat) := none
  pc : Pc := .top
  th : Th := .idle
  /-- a uv completion is pending -/
  compl : Bool := false
  /-- `lastActiveDataProcessor` -/
  active : Bool := true
deriving DecidableEq, Repr, Hashable

def init (c : Cfg) : St := { done2 := c.M.isNone, eosS2 := c.M.isNone }

def minL (m : Nat) (l : List Nat) : Nat := l.foldl min m

/-- `TimesliceIndex::updateOldestPossibleOutput`. -/
def output (c : Cfg) (s : St) : Nat :=
  let m := minL s.oldIn s.slots
  match s.mark with
  | some t => if c.hold then min m t else m
  | none => m

def recompute (c : Cfg) (s : St) : St := { s with cache := output c s }

/-- The sink's DomainInfoUpdated callback. -/
def report (s : St) : St := { s with fb := s.fb ++ [s.cache] }

/-- `TimesliceIndex::setOldestPossibleInput`: over the channels which did not complete. -/
def setIn (s : St) : St :=
  { s with oldIn := if s.done1 then (if s.done2 then s.oldIn else s.old2)
                    else if s.done2 then s.old1 else min s.old1 s.old2 }

/-- The decongestion service's domainInfoUpdated (src/CommonServices.cxx:765-811). -/
def domain (c : Cfg) (ts : Nat) (s : St) : St :=
  let s := recompute c (setIn s)
  { s with task := if s.last < s.cache then some (ts, s.cache) else s.task }

def relay (t : Nat) (s : St) : St := { s with slots := if t ∈ s.slots then s.slots else s.slots ++ [t] }

inductive Mv
  | srcRecv | srcSend | srcAnn | srcEos
  | s2Send | s2Ann | s2Eos
  | loop
  | pick | free | release
deriving DecidableEq, Repr, Hashable

def loop (c : Cfg) (s : St) : Option St :=
  match s.pc with
  | .top =>
    if c.pool then
      let s := recompute c s
      if s.last < s.cache then
        some { s with last := s.cache, pc := if c.callbackInLoop then .cb else .async }
      else some { s with pc := .async }
    else some { s with pc := .async }
  | .cb => some { report s with pc := .async }
  | .async =>
    match s.task with
    | some (ts, v) =>
      if ts ≤ s.cache then some { s with task := none, last := max s.last v, pc := .wait }
      else some { s with pc := .wait }
    | none => some { s with pc := .wait }
  | .wait =>
    if s.active || s.compl || !s.q1.isEmpty || !s.q2.isEmpty then
      some { s with active := false, compl := false, pc := .recv1 }
    else none
  | .recv1 =>
    match s.q1 with
    | [] => some { s with pc := .recv2 }
    | .data t :: q => some { relay t s with q1 := q, active := true, pc := .recv2 }
    | .ann v :: q => some { domain c v { s with old1 := v } with q1 := q, active := true, pc := .cb1 }
    | .eos :: q => some { domain c s.old1 { s with done1 := true } with q1 := q, active := true, pc := if c.callbackAtEos then .cb1 else .recv2 }
  | .cb1 => some { report s with pc := .recv2 }
  | .recv2 =>
    match s.q2 with
    | [] => some { s with pc := .disp }
    | .data t :: q => some { relay t s with q2 := q, active := true, pc := .disp }
    | .ann v :: q => some { domain c v { s with old2 := v } with q2 := q, active := true, pc := .cb2 }
    | .eos :: q => some { domain c s.old2 { s with done2 := true } with q2 := q, active := true, pc := if c.callbackAtEos then .cb2 else .disp }
  | .cb2 => some { report s with pc := .disp }
  | .disp =>
    if s.slots.isEmpty then some { s with pc := .top }
    else if c.pool then
      if s.th = .idle then some { s with th := .queued, pc := .top } else some { s with pc := .top }
    else some { recompute c s with slots := [], active := true, pc := .top }

def step (c : Cfg) (s : St) : Mv → Option St
  | .srcRecv =>
    if s.mid = false ∧ s.sent < c.N ∧ s.consumed + c.L ≤ s.sent then
      match s.fb with
      | v :: r => some { s with consumed := v, fb := r }
      | [] => none
    else none
  | .srcSend =>
    if s.mid = false ∧ s.sent < c.N ∧ s.sent < s.consumed + c.L then
      some { s with q1 := s.q1 ++ [.data s.sent], sent := s.sent + 1, mid := true }
    else none
  | .srcAnn =>
    if s.mid = true then
      some { s with q1 := s.q1 ++ [.ann (if c.hold && !c.releaseFirst then s.sent - 1 else s.sent)], mid := false }
    else none
  | .srcEos =>
    if s.mid = false ∧ s.sent = c.N ∧ s.eosS = false then some { s with q1 := s.q1 ++ [.eos], eosS := true } else none
  | .s2Send =>
    if s.mid2 = false ∧ s.eosS2 = false ∧ s.sent2 < c.M.getD 0 then
      some { s with q2 := s.q2 ++ [.data s.sent2], sent2 := s.sent2 + 1, mid2 := true } else none
  | .s2Ann =>
    if s.mid2 = true then
      some { s with q2 := s.q2 ++ [.ann (if c.hold && !c.releaseFirst then s.sent2 - 1 else s.sent2)], mid2 := false }
    else none
  | .s2Eos =>
    if s.mid2 = false ∧ s.eosS2 = false ∧ s.sent2 = c.M.getD 0 then
      some { s with q2 := s.q2 ++ [.eos], eosS2 := true } else none
  | .loop => loop c s
  | .pick => if s.th = .queued then some { recompute c s with th := .batch s.slots } else none
  | .free =>
    match s.th with
    | .batch (t :: r) => some { s with th := .batch r, mark := some t, slots := s.slots.filter (· != t) }
    | _ => none
  | .release =>
    match s.th with
    | .batch [] => some { s with th := .idle, mark := none, compl := true, active := true }
    | _ => none

def moves : List Mv :=
  [.srcRecv, .srcSend, .srcAnn, .srcEos, .s2Send, .s2Ann, .s2Eos, .loop, .pick, .free, .release]

theorem mem_moves (m : Mv) : m ∈ moves := by cases m <;> decide

def run (c : Cfg) (s : St) : List Mv → Option St
  | [] => some s
  | m :: ms => (step c s m).bind fun s' => run c s' ms

inductive Reach (c : Cfg) : St → Prop
  | init : Reach c (init c)
  | step {s s' m} : Reach c s → step c s m = some s' → Reach c s'

/-- Nothing can move and the limited source has not sent everything. -/
def stalled (c : Cfg) (s : St) : Bool := moves.all (fun m => (step c s m).isNone) && decide (s.sent < c.N)

theorem run_reach {c : Cfg} : ∀ {ms : List Mv} {s s' : St}, Reach c s → run c s ms = some s' → Reach c s'
  | [], _, _, h, hr => by cases hr; exact h
  | m :: ms, s, s', h, hr => by
    cases hs : step c s m with
    | none => simp [run, hs] at hr
    | some s1 => exact run_reach (.step h hs) (by simpa [run, hs] using hr)

/-- A reachable state in which nothing moves, the limited source having sent only `n < N`. -/
def Stalls (c : Cfg) (n : Nat) : Prop := ∃ s, Reach c s ∧ stalled c s = true ∧ s.sent = n

theorem stalls_of_run {c : Cfg} {n : Nat} (ms : List Mv)
    (h : ((run c (init c) ms).any fun s => stalled c s && s.sent == n) = true) : Stalls c n := by
  cases hr : run c (init c) ms with
  | none => simp [hr] at h
  | some s =>
    simp [hr] at h
    exact ⟨s, run_reach .init hr, h.1, h.2⟩

/-- In a stalled state no move at all is enabled. -/
theorem stalled_dead {c : Cfg} {s : St} (h : stalled c s = true) (m : Mv) : step c s m = none := by
  simp only [stalled, Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.1 m (mem_moves m)

def loops (n : Nat) : List Mv := List.replicate n .loop

/-- dev (hold, no fix), no pool, `L = 1`: the source announces timeframe 0 for timeframe 0, the sink
reports 0, and the source waits for 1. -/
theorem stall_dev :
    Stalls { N := 2, L := 1, pool := false, releaseFirst := false, callbackInLoop := false } 1 :=
  stalls_of_run ([.srcSend, .srcAnn] ++ loops 11 ++ [.srcRecv] ++ loops 10) (by decide +kernel)

/-- Only the first fix, with a pool, `L = 1`: the callback runs while the dispatch holds the oldest
possible output, the loop announces it afterwards without a callback. -/
theorem stall_fix1_pool :
    Stalls { N := 2, L := 1, pool := true, releaseFirst := true, callbackInLoop := false } 1 :=
  stalls_of_run ([.srcSend, .srcAnn] ++ loops 11 ++ [.srcRecv] ++ loops 4 ++ [.pick, .free, .release] ++ loops 6)
    (by decide +kernel)

/-- The same with `L = 2`: both timeframes in one batch. -/
theorem stall_fix1_pool2 :
    Stalls { N := 3, L := 2, pool := true, releaseFirst := true, callbackInLoop := false } 2 :=
  stalls_of_run ([.srcSend, .srcAnn, .srcSend, .srcAnn] ++ loops 11 ++ [.srcRecv] ++ loops 13 ++ [.srcRecv]
    ++ loops 4 ++ [.pick, .free, .free, .release] ++ loops 6) (by decide +kernel)

/-- **Both fixes, no pool, `L = 1`, two input channels**: the second source ends after one timeframe.
The limited source sends timeframe 1 and announces 2, which the sink reports as 1 (held by the second
channel); then the end of stream of the second channel moves the oldest possible output to 2, and
nothing reports it. -/
theorem stall_two_inputs :
    Stalls { N := 3, L := 1, M := some 1, pool := false, releaseFirst := true, callbackInLoop := true } 2 :=
  stalls_of_run ([.srcSend, .srcAnn, .s2Send, .s2Ann] ++ loops 11 ++ [.srcRecv] ++ loops 2
    ++ [.srcRecv, .srcSend, .srcAnn] ++ loops 6 ++ [.s2Eos] ++ loops 6 ++ [.srcRecv] ++ loops 10)
    (by decide +kernel)

theorem stall_two_inputs2 :
    Stalls { N := 4, L := 2, M := some 1, pool := false, releaseFirst := true, callbackInLoop := true } 3 :=
  stalls_of_run ([.srcSend, .srcAnn, .srcSend, .srcAnn, .s2Send, .s2Ann] ++ loops 11 ++ [.srcRecv] ++ loops 2
    ++ [.srcRecv, .srcSend, .srcAnn] ++ loops 12 ++ [.srcRecv] ++ loops 7 ++ [.s2Eos] ++ loops 6 ++ [.srcRecv]
    ++ loops 10) (by decide +kernel)

/-- Without the hold (and so without the need of either fix) it stops in the same way. -/
theorem stall_two_inputs_noHold :
    Stalls { N := 3, L := 1, M := some 1, pool := false, hold := false, releaseFirst := false,
             callbackInLoop := false } 2 :=
  stalls_of_run ([.srcSend, .srcAnn, .s2Send, .s2Ann] ++ loops 11 ++ [.srcRecv] ++ loops 2
    ++ [.srcRecv, .srcSend, .srcAnn] ++ loops 6 ++ [.s2Eos] ++ loops 6 ++ [.srcRecv] ++ loops 10)
    (by decide +kernel)

end DPL.FrameLimit
