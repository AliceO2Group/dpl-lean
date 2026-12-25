import DplLean.Scenarios

/-!
# Findings: bad traces the model allows, and the C++ path which allows them

Each trace is checked by `decide` (kernel evaluation of the step function).

**In O2 #16376** (MT PR 3, merged as 828b3dec855a..97ae25d428d9) the commits of ktf's stack cited here are:
61e9fff9e543 → c00fec70e13d. The patches are the same; the analysis above stays at the revisions
it names.
-/

namespace DPL
open Device

/-! ## F1. A reentrant (or per-stream) processor can pick a slot which another of its
streams has picked and not yet completed.

`DataRelayer::getReadyToProcess` (src/DataRelayer.cxx) only looks at `mDirty`; it
does not skip slots with `mPicked` set. For a processor which is not reentrant this is
harmless: `dispatchMutex` is held from picking to the end of the dispatch
(src/DataProcessingDevice.cxx: `tryDispatchComputation`), so every slot it picked
has been completed before it picks again. Since 63658c696214 (and ffb54c0e8a9b for
"per-stream"), a reentrant processor releases `dispatchMutex` right after
`getReadyToProcess`, so a second stream can pick while the first one's batch is still
waiting for `completeSlot`. (`dispatchMutex` itself is 61e9fff9e543 of ktf's stack, after
PR 2, and on `dev` since #16376 (merged as c00fec70e13d, at 97ae25d428d9). On `dev` before
it and at PR 2, #16365 head 91f193b9116c, there is none: with
`DPL_THREADPOOL_SIZE>0` the pool streams dispatch one processor concurrently, so every
processor is in the reentrant case there. OutboundPR2.tRepick_pr2 is what that does to the
oldest possible announcements.) A picked slot becomes dirty again when

* the Run loop rescans on OOB_ACTIVITY (`DataProcessingDevice::Run`,
  `DataRelayer::rescan()` for every data processor; at b30c2125d579 :1394-1397, its metrics
  flush timer sets METRICS_MUST_FLUSH, DeviceState.h:38, not OOB_ACTIVITY, :50), or the ordered policy's
  decongestion rescans (src/CommonServices.cxx `advanceNextTimeslice` /
  oldest_possible_timeslice), or the drain's `index.rescan()` in `doHousekeeping`;
* `consumeWhenAllOrdered` returns ConsumeAndRescan: getReadyToProcess calls
  `mTimesliceIndex.rescan()` right after marking the slot picked, so the slot it
  just handed out is dirty again (and `startTime == 0` resets `nextTimeslice`, so
  timeslice 0 even comes out as Consume a second time);
* data for the same timeslice is relayed into it (consumeWhenAny / processWhenAny
  with inputs arriving one at a time).

The second stream then gets an action for the same slot. Whichever completes second
calls `completeSlot` on a slot which `consumeAllInputsForTimeslice` already
invalidated, and which `relay` may already have reused for a newer timeslice:
`completeSlot` does not check the timeslice, so that stream runs the newer
timeslice's inputs as the older one (and with it, `markAsDispatching` holds the
older timeslice while the newer one's slot is gone, so the oldest possible output
can be announced past the newer timeslice before its outputs). The newer timeslice
is lost: its slot is invalidated and its remaining inputs start a fresh, incomplete
slot.
-/

/-- Trace F1a: reentrant consumeWhenAll, two streams, an OOB rescan between the two picks. -/
def f1a : Option Device :=
  (mkDevice [mkProc (mkRelayer 1 2 1 (fun _ => 0) .consumeWhenAll) (reentrant := true)] (nStreams := 2)).run
    [.relay 0 0 5, .pick 0 0, .rescan 0, .pick 0 1, .complete 0 0, .finish 0 0, .relay 0 0 9, .complete 0 1]

/-- Stream 1 ran timeslice 9's slot as timeslice 5. -/
theorem f1a_mismatch :
    (f1a.map fun d => d.log.filter fun
      | .dispatched _ _ a v t g => !(v && t == a.ts && g == a.gen)
      | _ => false) =
    some [.dispatched 0 1 ⟨0, 5, .consume, 1⟩ true 9 2] := by decide

/-- Trace F1b: reentrant consumeWhenAny, two inputs arriving one at a time, no rescan. -/
def f1b : Option Device :=
  (mkDevice [mkProc (mkRelayer 2 2 1 (fun _ => 0) .consumeWhenAny) (reentrant := true)] (nStreams := 2)).run
    [.relay 0 0 5, .pick 0 0, .relay 0 1 5, .pick 0 1, .complete 0 0, .finish 0 0, .relay 0 0 9, .complete 0 1]

theorem f1b_mismatch : (f1b.map fun d => d.mismatches.length) = some 1 := by decide

/-- Trace F1c: reentrant (or per-stream) consumeWhenAllOrdered: no outside event needed,
the ConsumeAndRescan of the first pick makes the slot dirty again, and timeslice 0 is
handed out twice as Consume. -/
def f1c : Option Device :=
  (mkDevice [mkProc (mkRelayer 1 2 1 (fun _ => 0) .consumeWhenAllOrdered) (reentrant := true)] (nStreams := 2)).run
    [.relay 0 0 0, .pick 0 0, .pick 0 1]

theorem f1c_double_pick :
    (f1c.map fun d => (d.procs 0).streams.map fun s => s.batch.map fun a => (a.slot, a.ts, a.op)) =
    some [[(0, 0, .consume)], [(0, 0, .consume)]] := by decide

/-- For timeslices other than 0 the second pick is a Discard of the same slot instead
("Discarding timeslice 1 as it can never be consumed in order"), which then discards
whatever the slot holds when that stream reaches it. -/
def f1d : Option Device :=
  (mkDevice [mkProc (mkRelayer 1 2 1 (fun _ => 0) .consumeWhenAllOrdered) (reentrant := true)] (nStreams := 2)).run
    [.relay 0 0 0, .pick 0 0, .complete 0 0, .finish 0 0, .relay 0 0 1, .pick 0 0, .pick 0 1]

theorem f1d_double_pick :
    (f1d.map fun d => (d.procs 0).streams.map fun s => s.batch.map fun a => (a.slot, a.ts, a.op)) =
    some [[(0, 1, .consume)], [(0, 1, .discard)]] := by decide

/-- The same events on a processor which is not reentrant: the second pick is not
enabled (dispatchMutex), and once the first batch is done nothing is picked twice. -/
theorem f1a_nonreentrant_blocked :
    ((mkDevice [mkProc (mkRelayer 1 2 1 (fun _ => 0) .consumeWhenAll)] (nStreams := 2)).run
      [.relay 0 0 5, .pick 0 0, .rescan 0, .pick 0 1]).isNone = true := by decide

/-- Trace F1e: the consequence downstream. A reentrant processor feeding a muxed
neighbour over an in-process edge: after the double pick, the slot is reused by
timeslice 9, the oldest possible output moves to 9 and is announced, and only then does
the second stream finish its "timeslice 5" (which ran 9's data). The edge carries data 5,
then oldest 9, then data 5 again: the receiver must drop the last one as too old (in
the model the delivery is refused), and timeslice 9 is never output as such. -/
def f1e : Option Device :=
  (mkDevice [mkProc (mkRelayer 1 2 1 (fun _ => 0) .consumeWhenAll) (reentrant := true),
             mkProc (mkRelayer 1 2 1 (fun _ => 0) .consumeWhenAll)]
    (nStreams := 2) (edges := [⟨0, 1, 0, 0, []⟩])).run
    [.relay 0 0 5, .pick 0 0, .rescan 0, .pick 0 1, .complete 0 0, .finish 0 0,
     .relay 0 0 9, .oldest 0 0 9, .announce 0, .complete 0 1, .finish 0 1]

theorem f1e_edge : (f1e.map fun d => d.edges.map (·.q)) = some [[.data 5, .oldest 9, .data 5]] := by decide

theorem f1e_refused :
    (f1e.bind fun d => d.run [.deliver 0, .deliver 0, .deliver 0]).isNone = true := by decide

end DPL
