import DplLean.Basic

/-!
# Abstract model of DPL relaying and scheduling (O2 at 296e1c06bedb)

All C++ references are to `Framework/Core/` at sapling revision 296e1c06bedb
(tip of ktf's MT / mux stack on remote/dev 11fe3eaa3744).

What is abstracted away: payloads, headers, FairMQ, the SlotArena's byte
layout (a cell is just "present / not present"), time pipelining (one lane),
timers / conditions / sporadic inputs, the computing-quota offers, metrics,
the backpressure policies other than the default `BackpressureOp::Wait`
(`include/Framework/TimesliceIndex.h:mBackpressurePolicy`).

Concurrency is modelled as an interleaving of atomic steps, one per critical
section of the relayer mutex (`DataRelayer::mMutex`): the C++ calls that the
loop thread and the pool threads make each take that lock once, so a step here
is one such call.  Which thread runs a step is not modelled beyond the stream
which owns a batch: the loop (doPrepare / doHousekeeping) is simply one more
stream id.

On remote/dev, #16330 (merged as 0d267ec5d787) made the relayer store its messages in one
`SlotArena` per slot (`mArenas`, DataRelayer.h:214, under `mMutex`, DataRelayer.h:229), as
on the stack analysed here: `relay`, `getReadyToProcess`, `pruneCache`,
`setOldestPossibleInput` and `clear` changed only in where a cell is stored and how its
emptiness is tested (`mArenas[si].empty(mi)`), which this model abstracts as the
presence mask; their control flow is unchanged.

**In O2 #16376** (MT PR 3, merged as 828b3dec855a..97ae25d428d9) the commits of ktf's stack cited here are:
0f9f2dd5842d → 38ca3b1fb042, 742569915a1d → c2799350a645, 95d2784a578d → ff9dca5c9788,
e36200911cc9 → c00fec70e13d. The patches are the same, but for 95d2784a578d, which also loops
over the data processors of a device; ff9dca5c9788 does not, the same for a device with one data
processor. The analysis above stays at the revisions it names.
-/

namespace DPL

abbrev TS := Nat

/-- `CompletionPolicy::CompletionOp` (include/Framework/CompletionPolicy.h). -/
inductive Op where
  | consume | consumeExisting | process | discard | wait | retry | consumeAndRescan
  deriving DecidableEq, Repr, Inhabited

/-- The completion policies modelled, from src/CompletionPolicyHelpers.cxx:
`consumeWhenAll`, `consumeWhenAny`, `processWhenAny`, `consumeWhenAllOrdered`
(no sporadic / condition inputs). -/
inductive PolicyKind where
  | consumeWhenAll | consumeWhenAny | processWhenAny | consumeWhenAllOrdered
  deriving DecidableEq, Repr

/-- One slot of the relayer: `TimesliceIndex::mVariables[i]` (valid + timeslice),
`mDirty[i]`, `mPicked[i]` and `DataRelayer::mArenas[i]` (which cells are filled).

When a slot is invalidated (`TimesliceIndex::markAsInvalid`) the variables are
reset but the arena keeps its data until it is pruned, so `ts` keeps the stale
timeslice: that is what the headers still in the arena say, and what a policy
reading them (consumeWhenAllOrdered) sees.

`gen` is ghost state, not in the C++: it counts the associations of the slot
with a timeslice, so that an action picked for one association can be told
apart from a later one of the same slot. -/
structure Slot where
  valid : Bool := false
  ts : TS := 0
  present : Nat → Bool := fun _ => false
  dirty : Bool := false
  picked : Bool := false
  gen : Nat := 0

/-- `DataRelayer::RecordAction` (include/Framework/DataRelayer.h), plus the ghost
generation of the slot when it was picked. -/
structure Action where
  slot : Nat
  ts : TS
  op : Op
  gen : Nat
  deriving DecidableEq, Repr

inductive DropWhy where
  /-- `DataRelayer::pruneCache` via `prunePending` or the `needsCleaning` path of `relay`:
  data in a slot which the oldest possible input invalidated. -/
  | prune
  /-- `DataRelayer::clear` at the end of stream: "it was never processed". -/
  | eos
  deriving DecidableEq, Repr

/-- Ghost log of what happened to data. -/
inductive Log where
  /-- `tryDispatchComputation`/`getInputSpan`: `completeSlot(action.slot, action.op)` by stream `s`
  of processor `p`; records the slot as it was when completed. -/
  | dispatched (p s : Nat) (a : Action) (slotValid : Bool) (slotTs : TS) (slotGen : Nat)
  | dropped (p slot gen : Nat) (ts : TS) (why : DropWhy)
  | announced (p : Nat) (ts : TS)
  deriving DecidableEq, Repr

/-- The relayer of one data processor: `DataRelayer` + its `TimesliceIndex` +
the processor's input channels (`InputChannelInfo::oldestForChannel`, `state`)
and `DecongestionService::nextTimeslice` for the ordered policy. -/
structure Relayer where
  nIn : Nat
  nSlots : Nat
  nCh : Nat
  /-- channel each input arrives on -/
  chanOf : Nat → Nat
  policy : PolicyKind
  slots : Nat → Slot
  chanOldest : Nat → TS
  /-- `InputChannelState::Completed` with nothing left in `parts` (`done` lambda in
  `TimesliceIndex::setOldestPossibleInput`) -/
  chanDone : Nat → Bool
  oldestIn : TS
  pruneOps : List Nat
  nextTs : TS

namespace Relayer

def allPresent (r : Relayer) (s : Slot) : Bool := (List.range r.nIn).all s.present
def anyPresent (r : Relayer) (s : Slot) : Bool := (List.range r.nIn).any s.present

/-- The completion policy callbacks, src/CompletionPolicyHelpers.cxx:
`consumeWhenAll` (no sporadic inputs: Consume iff all present, else Wait),
`consumeWhenAny`, `processWhenAny`, and `consumeWhenAllOrdered` (as of 0f9f2dd5842d:
Wait if incomplete, Discard if behind `nextTimeslice`, Retry if ahead,
else bump `nextTimeslice` and ConsumeAndRescan).  Returns the op and the new
`nextTimeslice` (the ordered policy has a side effect at pick time). -/
def evalPolicy (r : Relayer) (s : Slot) (next : TS) : Op × TS :=
  match r.policy with
  | .consumeWhenAll => if r.allPresent s then (.consume, next) else (.wait, next)
  | .consumeWhenAny => if r.anyPresent s then (.consume, next) else (.wait, next)
  | .processWhenAny =>
    if r.allPresent s then (.consume, next) else if r.anyPresent s then (.process, next) else (.wait, next)
  | .consumeWhenAllOrdered =>
    if !r.allPresent s then (.wait, next) else
    let next := if s.ts = 0 then 0 else next
    if s.ts < next then (.discard, next)
    else if s.ts ≠ next then (.retry, next)
    else (.consumeAndRescan, next + 1)

/-- `DataRelayer::relay` (src/DataRelayer.cxx), one lane, default backpressure policy.
First a valid slot with the same timeslice, else the first invalid slot (pruning
what it still holds, `needsCleaning`), else `replaceLRUWith` answers `Wait`:
backpressure, the message stays in the channel (`none`). -/
def relay (r : Relayer) (p i : Nat) (t : TS) : Option (Relayer × List Log) :=
  match findIdx r.nSlots (fun k => (r.slots k).valid && (r.slots k).ts == t) with
  | some k =>
    let s := r.slots k
    some ({ r with slots := upd r.slots k { s with present := upd s.present i true, dirty := true } }, [])
  | none =>
    match findIdx r.nSlots (fun k => !(r.slots k).valid) with
    | some k =>
      let s := r.slots k
      let drop := if r.anyPresent s then [Log.dropped p k s.gen s.ts .prune] else []
      some ({ r with
        slots := upd r.slots k { valid := true, ts := t, present := upd (fun _ => false) i true,
                                 dirty := true, picked := s.picked, gen := s.gen + 1 },
        pruneOps := r.pruneOps.filter (· ≠ k) }, drop)
    | none => none

/-- The min part of `TimesliceIndex::setOldestPossibleInput`: the oldest possible
input is the minimum of `oldestForChannel` over this processor's channels which
can still send; if none can, it stays as it was. -/
def recomputeOldest (r : Relayer) : TS :=
  match optMin (List.range r.nCh) (fun c => !r.chanDone c) r.chanOldest with
  | some m => m
  | none => r.oldestIn

/-- The invalidation part of `DataRelayer::setOldestPossibleInput`
(`TimesliceIndex::validateSlot`): a slot neither dirty nor picked, valid and older
than the oldest possible input is invalidated and queued for pruning. -/
def stale (r : Relayer) (k : Nat) : Bool :=
  let s := r.slots k
  !s.dirty && !s.picked && s.valid && decide (s.ts < r.oldestIn)

def invalidateOld (r : Relayer) : Relayer :=
  { r with
    slots := fun k => if k < r.nSlots ∧ r.stale k = true then { r.slots k with valid := false } else r.slots k
    pruneOps := r.pruneOps ++ (List.range r.nSlots).filter r.stale }

/-- `DataRelayer::setOldestPossibleInput(proposed, channel)`. -/
def setOldest (r : Relayer) (c : Nat) (t : TS) : Relayer :=
  let r1 := { r with chanOldest := upd r.chanOldest c t }
  invalidateOld { r1 with oldestIn := r1.recomputeOldest }

/-- `DataRelayer::prunePending`: `pruneCache` on each queued slot, `onDrop` for
what it still holds. -/
def prunePending (r : Relayer) (p : Nat) : Relayer × List Log :=
  let logs := r.pruneOps.filterMap fun k =>
    let s := r.slots k
    if r.anyPresent s then some (Log.dropped p k s.gen s.ts .prune) else none
  ({ r with slots := fun k => if k ∈ r.pruneOps then { r.slots k with present := fun _ => false } else r.slots k,
            pruneOps := [] }, logs)

/-- `TimesliceIndex::rescan`. -/
def rescan (r : Relayer) : Relayer :=
  { r with slots := fun k => { r.slots k with dirty := true } }

/-- State of one pass of `getReadyToProcess`. -/
structure Pass where
  slots : Nat → Slot
  acts : List Action
  next : TS

/-- The body of the loop of `DataRelayer::getReadyToProcess` for slot `k`.
`updateCompletionResults` only adds an action (and marks the slot picked) when
the slot has a timeslice, i.e. is valid. -/
def visitOp (st : Pass) (k : Nat) (op : Op) (next' : TS) : Pass :=
  let s := st.slots k
  let pickedSlot : Slot := { s with picked := s.picked || s.valid }
  let addAct (o : Op) : List Action := if s.valid then st.acts ++ [⟨k, s.ts, o, s.gen⟩] else st.acts
  match op with
  | .consumeAndRescan =>
    -- updateCompletionResults(.., Consume) then mTimesliceIndex.rescan(): every slot dirty
    { slots := fun j => { (upd st.slots k pickedSlot) j with dirty := true }, acts := addAct .consume, next := next' }
  | .retry => { st with slots := upd st.slots k { s with dirty := true }, next := next' }
  | .wait => { st with slots := upd st.slots k { s with dirty := false }, next := next' }
  | o => { slots := upd st.slots k { pickedSlot with dirty := false }, acts := addAct o, next := next' }

def visit (r : Relayer) (st : Pass) (k : Nat) : Pass :=
  if (st.slots k).dirty then
    visitOp st k (r.evalPolicy (st.slots k) st.next).1 (r.evalPolicy (st.slots k) st.next).2
  else st

/-- Insertion by timeslice, before the first action with the same or a newer one: as `a`
  precedes the list it is inserted in, this keeps equal timeslices in their order. -/
def insertByTs (a : Action) : List Action → List Action
  | [] => [a]
  | b :: bs => if b.ts < a.ts then b :: insertByTs a bs else a :: b :: bs

/-- `std::stable_sort` by timeslice (structural, so that the kernel can evaluate it). -/
def sortByTs : List Action → List Action
  | [] => []
  | a :: as => insertByTs a (sortByTs as)

/-- `DataRelayer::getReadyToProcess`: visit the slots from the highest index down,
then `std::stable_sort` the actions by timeslice (742569915a1d). -/
def getReady (r : Relayer) : Relayer × List Action :=
  let st := ((List.range r.nSlots).reverse).foldl r.visit ⟨r.slots, [], r.nextTs⟩
  ({ r with slots := st.slots, nextTs := st.next }, sortByTs st.acts)

/-- `DataRelayer::completeSlot` → `consumeAllInputsForTimeslice` (Consume, Discard: the
arena is handed out, the slot invalidated and unpicked) or
`consumeExistingInputsForTimeslice` (the rest: unpicked, headers kept).  Neither
looks at which timeslice the slot holds now. The switch is on O2 `dev` since #16342
(e0117406d359), identical to 296e1c06bedb's; `dev` has no `mPicked`, so there `picked`
is a ghost (`Current.completeSlot_eq`). -/
def completeSlot (r : Relayer) (k : Nat) (op : Op) : Relayer :=
  let s := r.slots k
  match op with
  | .consume | .discard =>
    { r with slots := upd r.slots k { s with valid := false, present := fun _ => false, picked := false } }
  | _ => { r with slots := upd r.slots k { s with picked := false } }

/-- `DataRelayer::clear`, at the end of stream: what is still valid with data was
never processed (logged), everything is invalidated, unpicked and emptied. -/
def clear (r : Relayer) (p : Nat) : Relayer × List Log :=
  let logs := (List.range r.nSlots).filterMap fun k =>
    let s := r.slots k
    if s.valid && r.anyPresent s then some (Log.dropped p k s.gen s.ts .eos) else none
  ({ r with slots := fun k => { r.slots k with valid := false, present := fun _ => false, picked := false },
            pruneOps := [] }, logs)

/-- `TimesliceIndex::updateOldestPossibleOutput`: the minimum of the oldest possible
input, the timeslices of valid slots, and of the dispatches in flight
(`mDispatching`, 9d799681ab46; on dev since #16365, 92b695f8031e). -/
def oldestOut (r : Relayer) (dispatching : List TS) : TS :=
  let slotMin := (List.range r.nSlots).foldl
    (fun m k => if (r.slots k).valid then min m (r.slots k).ts else m) r.oldestIn
  dispatching.foldl min slotMin

end Relayer

/-- A stream dispatching for a processor: the batch picked by one
`tryDispatchComputation` and not yet completed, and `dispatching` (the
`markAsDispatching` entry of this stream: the action whose callback runs). -/
structure Stream where
  id : Nat
  batch : List Action
  cur : Option Action
  deriving Repr

/-- One data processor of a device (a mux member is one of these). -/
structure Proc where
  r : Relayer
  /-- `DataProcessorContext::reentrant`: labelled "reentrant" or "per-stream", with a pool -/
  reentrant : Bool
  streams : List Stream
  /-- `DecongestionService::lastTimeslice`: last oldest possible output announced -/
  lastAnn : TS
  /-- `DataProcessorContext::endOfStreamDone` -/
  eosDone : Bool

/-- What travels on an in-process edge between two members of a muxed device
(97dc04532b1e): data, oldest possible timeslice, end of stream, in order. -/
inductive Item where
  | data (t : TS) | oldest (t : TS) | eos
  deriving DecidableEq, Repr

structure Edge where
  src : Nat
  dst : Nat
  input : Nat
  chan : Nat
  q : List Item
  deriving Repr

/-- A device: one or more data processors (DPL_MUX_PROCESSORS) sharing a loop and
a pool of streams. -/
structure Device where
  nProcs : Nat
  procs : Nat → Proc
  /-- `sharedDispatchLock != nullptr`: the members are not all "thread-safe" -/
  serial : Bool
  nStreams : Nat
  edges : List Edge
  log : List Log

inductive Ev where
  /-- data for input `i` of processor `p` at timeslice `t` (`handleData` → `DataRelayer::relay`) -/
  | relay (p i t : Nat)
  /-- oldest possible timeslice `t` on channel `c` (`handleData` → `setOldestPossibleInput`) -/
  | oldest (p c t : Nat)
  /-- end of stream on channel `c` -/
  | chanEos (p c : Nat)
  /-- `DataRelayer::prunePending` (Run loop, dropAndAnnounceBeforeEndOfStream) -/
  | prune (p : Nat)
  /-- `dropWhatTheOldestPossibleInputMadeOld` (95d2784a578d): invalidate again -/
  | redrop (p : Nat)
  /-- `DataRelayer::rescan` from the Run loop on OOB_ACTIVITY -/
  | rescan (p : Nat)
  /-- `announceOldestPossibleOutput` -/
  | announce (p : Nat)
  /-- stream `s` runs `tryDispatchComputation` for `p` up to `getReadyToProcess` -/
  | pick (p s : Nat)
  /-- stream `s` reaches the next action of its batch: `markAsDispatching`, `completeSlot` -/
  | complete (p s : Nat)
  /-- stream `s` ends its dispatch: `markAsDispatching(INVALID, dispatching)` -/
  | finish (p s : Nat)
  /-- ordered policy, end-of-stream drain: `skipTimeslices` to the oldest valid slot, rescan -/
  | skip (p : Nat)
  /-- doHousekeeping end of stream for `p`: drain done, callbacks, EoS out, `relayer.clear()` -/
  | eos (p : Nat)
  /-- the loop moves one item from in-process edge `e` to its receiver -/
  | deliver (e : Nat)
  deriving DecidableEq, Repr

namespace Device

def setProc (d : Device) (p : Nat) (P : Proc) : Device := { d with procs := upd d.procs p P }

def busy (d : Device) (s : Nat) : Bool :=
  (List.range d.nProcs).any fun p => (d.procs p).streams.any (·.id == s)

/-- Outputs of a finished action go to the in-process edges out of `p`
(DataProcessor::doSend through the outbound queue, on dev since #16365, 3a41bb11ff47). Discard
makes no output. -/
def emitOutput (d : Device) (p : Nat) (a : Option Action) : Device :=
  match a with
  | some a => if a.op = .discard then d else
      { d with edges := d.edges.map fun e => if e.src = p then { e with q := e.q ++ [.data a.ts] } else e }
  | none => d

def emit (d : Device) (p : Nat) (it : Item) : Device :=
  { d with edges := d.edges.map fun e => if e.src = p then { e with q := e.q ++ [it] } else e }

/-- Upstream contract for data on channel `c`: not after its end of stream, and not
older than what it announced. The C++ does not check it (it relays anyway). -/
def dataOk (r : Relayer) (c t : Nat) : Bool := !r.chanDone c && decide (r.chanOldest c ≤ t)

/-- Upstream contract for an oldest possible timeslice on `c`: non decreasing.  The C++
(`TimesliceIndex::setOldestPossibleInput`) only logs "bogus oldest possible
timeslice" and goes on; the model refuses the step. -/
def oldestOk (r : Relayer) (c t : Nat) : Bool := !r.chanDone c && decide (r.chanOldest c ≤ t)

def doRelay (d : Device) (p i t : Nat) : Option Device :=
  let P := d.procs p
  if p < d.nProcs ∧ i < P.r.nIn ∧ dataOk P.r (P.r.chanOf i) t = true then
    match P.r.relay p i t with
    | some (r', logs) => some { d.setProc p { P with r := r' } with log := d.log ++ logs }
    | none => none
  else none

def doOldest (d : Device) (p c t : Nat) : Option Device :=
  let P := d.procs p
  if p < d.nProcs ∧ c < P.r.nCh ∧ oldestOk P.r c t = true then
    some (d.setProc p { P with r := P.r.setOldest c t })
  else none

def doChanEos (d : Device) (p c : Nat) : Option Device :=
  let P := d.procs p
  if p < d.nProcs ∧ c < P.r.nCh ∧ P.r.chanDone c = false then
    some (d.setProc p { P with r := { P.r with chanDone := upd P.r.chanDone c true } })
  else none

def doAnnounce (d : Device) (p : Nat) : Option Device :=
  let P := d.procs p
  let o := P.r.oldestOut (P.streams.filterMap fun s => s.cur.map (·.ts))
  -- DecongestionService (src/CommonServices.cxx, oldest_possible_timeslice): with the
  -- ordered policy the next timeslice to consume moves up to it, and all is rescanned.
  let r' := if P.r.policy = .consumeWhenAllOrdered ∧ P.r.nextTs < o
    then { P.r with nextTs := o }.rescan else P.r
  if p < d.nProcs ∧ P.lastAnn < o then
    some { (d.setProc p { P with r := r', lastAnn := o }).emit p (.oldest o) with log := d.log ++ [.announced p o] }
  else none

/-- `tryDispatchComputation` up to `getReadyToProcess`.  Preconditions: the stream is
free; a processor which is not reentrant holds `dispatchMutex` from picking to the
end of the dispatch, so it picks only when none of its streams dispatches
(e36200911cc9; reentrant: 63658c696214 releases it after picking); with
`sharedDispatchLock` only one member of the device dispatches at a time
(fb5a4d64ddbb; abstracted to "no other member has a stream in flight"). -/
def doPick (d : Device) (p s : Nat) : Option Device :=
  let P := d.procs p
  if p < d.nProcs ∧ s < d.nStreams ∧ d.busy s = false ∧ (P.reentrant = true ∨ P.streams = []) ∧
     (d.serial = false ∨ ∀ q, q < d.nProcs → q ≠ p → (d.procs q).streams = []) then
    let (r', acts) := P.r.getReady
    if acts = [] then some (d.setProc p { P with r := r' })
    else some (d.setProc p { P with r := r', streams := P.streams ++ [⟨s, acts, none⟩] })
  else none

def doComplete (d : Device) (p s : Nat) : Option Device :=
  let P := d.procs p
  match P.streams.find? (·.id == s) with
  | some ⟨_, a :: rest, cur⟩ =>
    if p < d.nProcs then
      let sl := P.r.slots a.slot
      let P' : Proc := { P with
        r := P.r.completeSlot a.slot a.op
        streams := P.streams.map fun st => if st.id = s then ⟨s, rest, some a⟩ else st }
      some { (d.setProc p P').emitOutput p cur with log := d.log ++ [.dispatched p s a sl.valid sl.ts sl.gen] }
    else none
  | _ => none

def doFinish (d : Device) (p s : Nat) : Option Device :=
  let P := d.procs p
  match P.streams.find? (·.id == s) with
  | some ⟨_, [], cur⟩ =>
    if p < d.nProcs then
      some ((d.setProc p { P with streams := P.streams.filter (·.id != s) }).emitOutput p cur)
    else none
  | _ => none

def allChanDone (r : Relayer) : Bool := (List.range r.nCh).all r.chanDone

def doSkip (d : Device) (p : Nat) : Option Device :=
  let P := d.procs p
  let valids := (List.range P.r.nSlots).filter fun k => (P.r.slots k).valid
  match valids.map (fun k => (P.r.slots k).ts) |>.min? with
  | some o =>
    if p < d.nProcs ∧ P.r.policy = .consumeWhenAllOrdered ∧ allChanDone P.r = true ∧ P.r.nextTs < o then
      some (d.setProc p { P with r := { P.r with nextTs := o }.rescan })
    else none
  | none => none

/-- End of stream of `p` (`doHousekeeping`): every input channel completed
(`allDone`), the drain found nothing more to dispatch (`tryDispatchComputation`
returned false), no stream of `p` in flight (`inFlightMutex` exclusive). Then
`dropAndAnnounceBeforeEndOfStream` (abstracted to a prune), EoS on the outputs,
`relayer.clear()`, `endOfStreamDone`. -/
def doEos (d : Device) (p : Nat) : Option Device :=
  let P := d.procs p
  if p < d.nProcs ∧ P.eosDone = false ∧ allChanDone P.r = true ∧ P.streams = [] ∧ P.r.getReady.2 = [] then
    -- the drain's last getReadyToProcess, then dropAndAnnounceBeforeEndOfStream:
    -- dropWhatTheOldestPossibleInputMadeOld + prunePending, then clear().
    let (r1, l1) := P.r.getReady.1.invalidateOld.prunePending p
    let (r2, l2) := r1.clear p
    some { (d.setProc p { P with r := r2, eosDone := true }).emit p .eos with log := d.log ++ l1 ++ l2 }
  else none

def doDeliver (d : Device) (e : Nat) : Option Device :=
  match d.edges[e]? with
  | some E =>
    match E.q with
    | it :: rest =>
      let d1 := { d with edges := d.edges.set e { E with q := rest } }
      match it with
      | .data t => d1.doRelay E.dst E.input t
      | .oldest t => d1.doOldest E.dst E.chan t
      | .eos => d1.doChanEos E.dst E.chan
    | [] => none
  | none => none

/-- The executable step function. `none`: the event is not enabled. -/
def step (d : Device) : Ev → Option Device
  | .relay p i t => d.doRelay p i t
  | .oldest p c t => d.doOldest p c t
  | .chanEos p c => d.doChanEos p c
  | .prune p =>
    if p < d.nProcs then
      let P := d.procs p
      let (r', logs) := P.r.prunePending p
      some { d.setProc p { P with r := r' } with log := d.log ++ logs }
    else none
  | .redrop p => if p < d.nProcs then some (d.setProc p { d.procs p with r := (d.procs p).r.invalidateOld }) else none
  | .rescan p => if p < d.nProcs then some (d.setProc p { d.procs p with r := (d.procs p).r.rescan }) else none
  | .announce p => d.doAnnounce p
  | .pick p s => d.doPick p s
  | .complete p s => d.doComplete p s
  | .finish p s => d.doFinish p s
  | .skip p => d.doSkip p
  | .eos p => d.doEos p
  | .deliver e => d.doDeliver e

/-- Run a list of events; fails at the first one not enabled. -/
def run (d : Device) : List Ev → Option Device
  | [] => some d
  | e :: es => match d.step e with
    | some d' => run d' es
    | none => none

end Device

/-- The transition relation. -/
def Step (d d' : Device) : Prop := ∃ e, d.step e = some d'

end DPL
