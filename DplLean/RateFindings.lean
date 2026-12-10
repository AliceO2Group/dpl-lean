import DplLean.RateLimit

/-!
# Rate limiting: scenarios and findings

Traces of `DPL.RL.TS` (timeslice resource, reader = device 0, dummy sink = device 1,
another task = device 2) and of single `offerResources` calls for the shared-memory
resource. Every check is a kernel `decide`.

Events: `tick` = some other device produces a metric (e.g. the `--resources-monitoring`
tick, or a `maxRefreshLatency` republish); `deliverX` = the driver processes the oldest
pending metric chunk of device X and runs the callback (`ControlWebSocketHandler::endChunk`
→ ArrowSupport `metricHandling` → `offerResources`).
-/

namespace DPL.RL

def runB (L : Int) (es : List Ev) (ord := true) (fix := false) : Option TS :=
  (TS.init L).run .before fix ord L es
def runA (L : Int) (es : List Ev) (ord := true) (fix := false) : Option TS :=
  (TS.init L).run .after fix ord L es

def inFlight (s : TS) : Int := s.started - s.done

/-! ## PR #16324: the freed timeslice is not offered until another metric arrives

`--timeframes-rate-limit 1`. The driver offers 1 timeslice, the reader reads timeframe 0,
the driver processes `timeslices-started = 1`, the sink finishes the timeframe and the
driver processes `timeslices-done = consumed-timeframes = 1`. All devices are idle now. -/
def prTrace : List Ev :=
  [.tick, .deliverOther, .recv, .read, .deliverReader, .finish, .deliverSink]

/-- Before the patch: the callback for the completion starts its loop from the
availability left by the previous callback (−1: `before_uses_previous`), offers
nothing, and only its final recompute frees the slot (`available = 1`). -/
theorem pr_before_not_offered :
    ((runB 1 prTrace).map fun s => (s.transit, s.held, inFlight s, s.rs.available)) = some ([], 0, 0, 1) ∧
    ((runB 1 prTrace).map fun s => (s.rq.length, s.sq.length, s.oq)) = some (0, 0, 0) := by decide

/-- ... and nothing but another device's metric can move it: every other event is
disabled (the reader holds no offer and nothing is in flight). -/
theorem pr_before_stuck :
    ((runB 1 prTrace).map fun s =>
      (allEv.filter (· ≠ .tick)).all fun e => (s.step .before false true 1 e).isNone) = some true := by
  decide

/-- Only the next metric chunk (here a tick from another device) gets the offer out. -/
theorem pr_before_next_metric :
    ((runB 1 (prTrace ++ [.tick, .deliverOther])).map (·.transit)) = some [1] := by decide

/-- After the patch: the same callback offers the freed timeslice
(in general: `after_offers_freed`). -/
theorem pr_after_offered :
    ((runA 1 prTrace).map fun s => (s.transit, s.rs.offered, s.rs.available)) = some ([1], 2, 0) := by
  decide

/-! ## F2. The timeslice limit can be exceeded when the sink's metric overtakes the reader's

Both versions. `offerResources` for timeslices gets
offerConsumed = disposed = Σ `consumed-timeframes` = Σ `timeslices-done` (both only set
by the dummy sink, src/CommonDataProcessors.cxx), acquired = Σ `timeslices-started`
(the reader). So
`available = L + done - started - (offered - expired - done) = L - offered + expired + 2·done - started`.
Each metric is the latest value the driver has processed for that device. If the sink's
`timeslices-done` for a timeframe is processed before the reader's
`timeslices-started` for it, the driver sees `done > started` and the budget goes above
what is really free: with L = 1, after one timeframe read and done, the driver sees
started 0, done 1 and computes 2. The reader publishes `timeslices-started` in
`flushMetrics` at the next `preLoop` after it sent the timeframe
(AnalysisSupport/src/AODJAlienReaderHelpers.cxx; src/CommonServices.cxx), and the driver
processes each device's websocket independently, so this ordering is possible, though
the window is short (it needs the sink to finish the timeframe and the driver to
process its metrics before the reader's next loop iteration flushes).

Trace (L = 1): offer, read TF0, TF0 done, the driver processes the sink's metric (the
reader's is still pending), two more metric chunks from another device each give one
offer, the reader reads two timeframes: 2 in flight. -/
def f2Trace : List Ev :=
  [.tick, .deliverOther, .recv, .read, .finish, .deliverSink,
   .tick, .deliverOther, .tick, .deliverOther, .recv, .recv, .read, .read]

theorem f2_before : ((runB 1 f2Trace (ord := false)).map inFlight) = some 2 := by decide
theorem f2_after : ((runA 1 f2Trace (ord := false)).map inFlight) = some 2 := by decide

/-- With the reader's metric processed first (`ord`), the same events are not possible:
the sink's chunk waits (`ts_safe` proves in flight ≤ L for all traces then). -/
theorem f2_needs_overtaking : (runB 1 f2Trace).isNone = true ∧ (runA 1 f2Trace).isNone = true := by
  decide

/-- The candidate fix (offerConsumed = the reader's own consumed-offer count, i.e.
`timeslice-offer-number-consumed`, published together with `timeslices-started`) is
safe without any ordering (`ts_safe` with `fix = true`): here the second read is
refused because only one offer was made. -/
theorem f2_fix : (runB 1 f2Trace (ord := false) (fix := true)).isNone = true ∧
    (runA 1 f2Trace (ord := false) (fix := true)).isNone = true := by decide

/-! ## F3. Timeframes in flight are counted twice by the timeslice budget

With every metric processed, `available = L - 2·inFlight - held - transit`
(`fresh_budget`): a timeframe in flight is subtracted once as "in use"
(started − done) and once more as "offered but unused" (offered − expired − done),
because the offer it consumed is only counted as consumed when the timeframe is done.
So with all metrics fresh, a new timeframe is offered only while
`2·inFlight + held + transit < L`: with `--timeframes-rate-limit 2` the reader gets a
new offer only when nothing is in flight. Two in flight only happen when two offers
were made back to back while nothing was in flight. This also bounds what #16324 can
recover: after the patch, the completion of one of two timeframes in flight with L = 2
frees nothing.

Trace (after the patch, L = 2, every metric processed in order): two offers, two
reads, one done: one timeframe in flight, the limit is 2, and no offer is made. -/
def f3Trace : List Ev :=
  [.tick, .deliverOther, .tick, .deliverOther, .recv, .recv, .read, .read,
   .deliverReader, .deliverReader, .finish, .deliverSink]

theorem f3_after :
    ((runA 2 f3Trace).map fun s => (inFlight s, s.held, s.transit, s.rs.available)) = some (1, 0, [], 0) ∧
    ((runA 2 f3Trace).map fun s => (s.rq.length, s.sq.length)) = some (0, 0) := by decide

/-- The candidate fix offers the free slot in the same callback. -/
theorem f3_fix : ((runA 2 f3Trace (fix := true)).map fun s => (inFlight s, s.transit)) = some (1, [1]) := by
  decide

/-! ## Shared memory -/

/-- The shared-memory `ResourceSpec` (MB, offers 50..100 MB, metrics in bytes). -/
def shmSpec (L : Int) : ResourceSpec :=
  { maxAvailable := L, maxQuantum := 100, minQuantum := 50, scale := 1000000 }

def readerSink : List DevInfo := [⟨true, false, true⟩, ⟨true, false, false⟩]

def zeroSnap : Snap := ⟨0, 0, 0, 0⟩

def shm0 (L : Int) : ResourceState := { available := L, offered := 0, lastDeviceOffered := 0 }

/-- With 200 MB, two callbacks give 100 MB each. -/
theorem shm_two_offers :
    let r1 := offerResources .after (shmSpec 200) readerSink (shm0 200) zeroSnap
    let r2 := offerResources .after (shmSpec 200) readerSink r1.1 zeroSnap
    (r1.2, r2.2, r2.1.offered, r2.1.available) = ([(0, 100)], [(0, 100)], 200, 0) := by decide

/-- **The memory limit gates admission, it does not bound memory.** The reader is
scheduled once it holds ≥ 100 MB of offers and then sends the whole timeframe; only
`min(bytesSent, offer)` is taken from the offers (src/DataProcessor.cxx
`disposeResources`). Holding the two 100 MB offers, it reads a 350 MB timeframe:
the driver then sees created 350 MB, offers consumed 200 MB, i.e. 350 MB in use with
a 200 MB limit, and its budget is −150. No version can prevent this; the invariant the
code keeps is the gate (`after_gate`, `gate_bytes`), checked against the snapshot when
offering. -/
theorem shm_overshoot :
    budget (shmSpec 200) 200 ⟨200000000, 0, 350000000, 0⟩ = -150 := by decide

/-- The truncating division: 1 999 999 bytes in use count as 1 MB. -/
theorem shm_truncation : budget (shmSpec 2) 0 ⟨0, 0, 1999999, 0⟩ = 1 := by decide

/-- Minor: after an offer, the loop's `available < possibleOffer` check compares with
the size of the previous offer, not with `minQuantum`. Two readers, 150 MB: the first
gets 100 MB, the second nothing although 50 MB ≥ minQuantum remain; it only gets them
at the next callback, i.e. after another metric arrives (the same stall as #16324, for
the second reader). -/
def twoReaders : List DevInfo := [⟨true, false, true⟩, ⟨true, false, true⟩]

theorem shm_second_reader_waits :
    let r1 := offerResources .after (shmSpec 150) twoReaders (shm0 150) zeroSnap
    let r2 := offerResources .after (shmSpec 150) twoReaders r1.1 zeroSnap
    (r1.2, r1.1.available, r2.2) = ([(0, 100)], 50, [(1, 50)]) := by decide

/-! ## Round robin -/

/-- `lastDeviceOffered` moves past the last device offered, so with two readers and
timeslices the next callback starts at the other reader. -/
theorem rr_two_readers :
    let sp : ResourceSpec := { maxAvailable := 1, maxQuantum := 1, minQuantum := 1, scale := 1 }
    let r1 := offerResources .after sp twoReaders { available := 1, offered := 0, lastDeviceOffered := 0 } zeroSnap
    let r2 := offerResources .after sp twoReaders { r1.1 with offered := 0 } zeroSnap
    (r1.2, r1.1.lastDeviceOffered, r2.2) = ([(0, 1)], 1, [(1, 1)]) := by decide

end DPL.RL
