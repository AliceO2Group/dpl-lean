import DplLean.Model

/-!
# Scenarios: the model replayed against the C++ tests

`#guard` evaluates with the Lean interpreter (not a kernel proof); the small
counterexample traces of the findings are additionally checked by `decide` in
`DplLean/Findings.lean`.

**In O2 #16376** (MT PR 3, merged as 828b3dec855a..97ae25d428d9) the commits of ktf's stack cited here are:
29ae032f62a8 → 9e2b6ce72857, 95d2784a578d → ff9dca5c9788, 0f9f2dd5842d → 38ca3b1fb042. The
patches are the same, but for 95d2784a578d, which also loops over the data processors of a
device; ff9dca5c9788 does not, the same for a device with one data processor. The analysis above
stays at the revisions it names.
-/

namespace DPL

def mkRelayer (nIn nSlots nCh : Nat) (chanOf : Nat → Nat) (policy : PolicyKind) : Relayer :=
  { nIn, nSlots, nCh, chanOf, policy, slots := fun _ => {}, chanOldest := fun _ => 0,
    chanDone := fun _ => false, oldestIn := 0, pruneOps := [], nextTs := 0 }

def mkProc (r : Relayer) (reentrant : Bool := false) : Proc :=
  { r, reentrant, streams := [], lastAnn := 0, eosDone := false }

def dummyProc : Proc := mkProc (mkRelayer 0 0 0 (fun _ => 0) .consumeWhenAll)

def mkDevice (ps : List Proc) (serial : Bool := false) (nStreams : Nat := 1) (edges : List Edge := []) : Device :=
  { nProcs := ps.length, procs := fun i => ps[i]?.getD dummyProc, serial, nStreams, edges, log := [] }

namespace Device

/-- Does the event make progress (so that the driver cannot spin on it)? -/
def progress (d d' : Device) : Ev → Bool
  | .pick p _ => (d'.procs p).streams.length > (d.procs p).streams.length ||
      (d'.procs p).r.nextTs != (d.procs p).r.nextTs ||
      (List.range (d.procs p).r.nSlots).any fun k => ((d'.procs p).r.slots k).dirty != ((d.procs p).r.slots k).dirty
  | .prune p => !(d.procs p).r.pruneOps.isEmpty
  | .redrop p => (List.range (d.procs p).r.nSlots).any (d.procs p).r.stale
  | _ => true

def candidates (d : Device) : List Ev :=
  let ps := List.range d.nProcs
  (ps.flatMap fun p => (d.procs p).streams.flatMap fun st => [Ev.complete p st.id, Ev.finish p st.id])
  ++ (List.range d.edges.length).map Ev.deliver
  ++ ps.flatMap (fun p => (List.range d.nStreams).map (Ev.pick p))
  ++ ps.flatMap (fun p => [Ev.redrop p, Ev.prune p, Ev.announce p, Ev.skip p, Ev.eos p])

/-- A deterministic scheduler: take the first enabled event which makes progress. -/
def drive (d : Device) : Nat → Device
  | 0 => d
  | fuel + 1 =>
    match (d.candidates).findSome? (fun e => (d.step e).bind fun d' => if d.progress d' e then some d' else none) with
    | some d' => drive d' fuel
    | none => d

/-- Apply environment events, driving the device to quiescence after each. -/
def scenario (d : Device) (env : List Ev) (fuel : Nat := 2000) : Option Device :=
  env.foldlM (fun d e => (d.step e).map (drive · fuel)) (drive d fuel)

/-- Timeslices processor `p` dispatched with `op`, in order. -/
def dispatchedTs (d : Device) (p : Nat) (op : Op) : List TS :=
  d.log.filterMap fun
    | .dispatched q _ a _ _ _ => if q = p ∧ a.op = op then some a.ts else none
    | _ => none

def droppedTs (d : Device) (p : Nat) (why : DropWhy) : List TS :=
  d.log.filterMap fun
    | .dropped q _ _ t w => if q = p ∧ w = why then some t else none
    | _ => none

/-- Dispatches which found their slot holding something other than what was picked. -/
def mismatches (d : Device) : List Log :=
  d.log.filter fun
    | .dispatched _ _ a v t g => !(v && t == a.ts && g == a.gen)
    | _ => false

end Device

open Device

/-! ## test_DataRelayer.cxx, SECTION("TestRelay")
Two inputs on one channel, consumeWhenAll, pipeline 4: nothing ready after the first
input, slot 0 ready with Consume after the second. -/
def relayDev : Device := mkDevice [mkProc (mkRelayer 2 4 1 (fun _ => 0) .consumeWhenAll)]

#guard ((relayDev.run [.relay 0 0 0, .pick 0 0]).map fun d => (d.procs 0).streams.length) == some 0
#guard ((relayDev.run [.relay 0 0 0, .pick 0 0, .relay 0 1 0, .pick 0 0]).map fun d =>
          (d.procs 0).streams.map (·.batch)) == some [[⟨0, 0, .consume, 1⟩]]

/-! ## test_DataRelayer.cxx, SECTION("OldestPossibleInputKeepsPickedSlots") (29ae032f62a8)
Picked, then the oldest possible input moves past it: nothing dropped, still consumed. -/
def keepPicked : Option Device :=
  (mkDevice [mkProc (mkRelayer 1 4 1 (fun _ => 0) .consumeWhenAll)]).run
    [.relay 0 0 0, .pick 0 0, .oldest 0 0 1, .prune 0, .complete 0 0]
#guard (keepPicked.map fun d => (d.droppedTs 0 .prune, d.dispatchedTs 0 .consume, d.mismatches.length)) == some ([], [0], 0)

/-! ## test_TimesliceIndex.cxx, TEST_CASE("TestOldestPossibleTimeslice")
Two channels: oldest input is the min over channels (9, 10, 10), the oldest
possible output is held by the valid slot of 9, then moves to 10 once it is gone. -/
def tsIdx : Relayer := mkRelayer 2 3 2 (fun i => i) .consumeWhenAll
def tsIdxDev : Device := mkDevice [mkProc tsIdx]
def oldestInAfter (es : List Ev) : Option TS := (tsIdxDev.run es).map fun d => (d.procs 0).r.oldestIn
#guard oldestInAfter [.relay 0 0 9, .oldest 0 0 9, .relay 0 1 10, .oldest 0 1 10] == some 9
#guard oldestInAfter [.relay 0 0 9, .oldest 0 0 9, .relay 0 1 10, .oldest 0 1 10, .oldest 0 0 10] == some 10
#guard oldestInAfter [.relay 0 0 9, .oldest 0 0 9, .relay 0 1 10, .oldest 0 1 10, .oldest 0 0 10, .oldest 0 1 11] == some 10
#guard ((tsIdxDev.run [.relay 0 0 9, .oldest 0 0 9, .relay 0 1 10, .oldest 0 1 10, .oldest 0 0 10, .oldest 0 1 11]).map
          fun d => (d.procs 0).r.oldestOut []) == some 9

/-! ## test_ConsumeWhenAllOrderedGap.cxx (95d2784a578d, 0f9f2dd5842d, 296e1c06bedb)
producer → consumer (consumeWhenAllOrdered, inputs b, a on one channel); timeslice
`gap` only gets `a`; a last timeslice without data announces past the one before it
together with the end of stream. The consumer must see every timeslice but the gap,
in order, and the gap be dropped as incomplete, not left to the end of stream. -/
def gapEnv (n gap : Nat) : List Ev :=
  ((List.range n).flatMap fun t =>
    [Ev.relay 0 1 t] ++ (if t = gap then [] else [Ev.relay 0 0 t]) ++ [Ev.oldest 0 0 (t + 1)])
  ++ [Ev.oldest 0 0 n, Ev.chanEos 0 0]

def gapDev (streams : Nat) : Device :=
  mkDevice [mkProc (mkRelayer 2 4 1 (fun _ => 0) .consumeWhenAllOrdered)] (nStreams := streams)

def gapResult (streams : Nat) : Option (List TS × List TS × List TS × Bool) :=
  ((gapDev streams).scenario (gapEnv 8 3)).map fun d =>
    (d.dispatchedTs 0 .consume, d.droppedTs 0 .prune, d.droppedTs 0 .eos, (d.procs 0).eosDone)

#guard gapResult 1 == some ([0, 1, 2, 4, 5, 6, 7], [3], [], true)
#guard gapResult 4 == some ([0, 1, 2, 4, 5, 6, 7], [3], [], true)

-- The gap as the very last timeslice before the end of stream (296e1c06bedb).
#guard ((gapDev 1).scenario (gapEnv 5 4)).map (fun d =>
          (d.dispatchedTs 0 .consume, d.droppedTs 0 .prune, d.droppedTs 0 .eos)) == some ([0, 1, 2, 3], [4], [])

/-! ## test_MuxedProcessors.cxx (97dc04532b1e, 88eab9ea0936)
producer → processor → consumer, processor and consumer in one device, the edge
between them handed over in process. Each must get every message once, in order
when not reentrant, and both end. -/
def muxEnv (n : Nat) : List Ev :=
  ((List.range n).flatMap fun t => [Ev.relay 0 0 t, Ev.oldest 0 0 (t + 1)]) ++ [Ev.chanEos 0 0]

def muxDev (reentrant serial : Bool) (streams : Nat) : Device :=
  mkDevice [mkProc (mkRelayer 1 4 1 (fun _ => 0) .consumeWhenAll) reentrant,
            mkProc (mkRelayer 1 4 1 (fun _ => 0) .consumeWhenAll)]
    (serial := serial) (nStreams := streams) (edges := [⟨0, 1, 0, 0, []⟩])

def muxResult (reentrant serial : Bool) (streams : Nat) : Option (List TS × List TS × Bool × Bool × Nat) :=
  ((muxDev reentrant serial streams).scenario (muxEnv 6)).map fun d =>
    (d.dispatchedTs 0 .consume, d.dispatchedTs 1 .consume, (d.procs 0).eosDone, (d.procs 1).eosDone,
     d.mismatches.length)

#guard muxResult false false 1 == some ([0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], true, true, 0)
#guard muxResult false true 4 == some ([0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], true, true, 0)
-- MuxedProcessorsReentrant: the first member reentrant, four streams
#guard (muxResult true false 4).map (fun (a, b, e0, e1, m) => (a.length, b.length, e0, e1, m)) == some (6, 6, true, true, 0)

-- A burst: the whole input arrives before anything is dispatched; with four streams and
-- a reentrant member the whole ready set goes to the first stream which picks.
def burstEnv (n : Nat) : List Ev :=
  ((List.range n).map fun t => Ev.relay 0 0 t)

#guard (((muxDev true false 4).run (burstEnv 4 ++ [.pick 0 0, .pick 0 1])).map fun d =>
          ((d.procs 0).streams.map fun s => s.batch.map (·.ts))) == some [[0, 1, 2, 3]]

end DPL
namespace DPL
def firstStuck (d : Device) (env : List Ev) : Option (Nat × Ev) :=
  let rec go (d : Device) (i : Nat) : List Ev → Option (Nat × Ev)
    | [] => none
    | e :: es => match d.step e with
      | some d' => go (d'.drive 2000) (i+1) es
      | none => some (i, e)
  go (d.drive 2000) 0 env
#guard (firstStuck (gapDev 1) (gapEnv 8 3)).isNone
end DPL
