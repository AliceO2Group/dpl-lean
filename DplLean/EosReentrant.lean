import DplLean.Basic

/-!
# The end-of-stream drain of a reentrant processor (part 2)

**Where this is.** `Sys.tip` (the finding F-EoS) is the old tip of ktf's MT stack, O2
ae4d36d2fb3d, which the rebased stack (tip b3a495d5ee98, on remote/dev 73f2b83c8f62)
replaces: there the fix below is folded into 9e532ddd7915 "run the process callbacks of a
reentrant processor on several streams", the commit that brings the reentrant streams, so
the bug is on no current revision and the citations of the unfixed code are historical.
`Sys.fix` is the code of the rebased stack, after PR 2 (796807fa3586..6cda3f547ed0):
`hasPickedSlots` (DataRelayer.cxx:769-778 at b3a495d5ee98, from 9e532ddd7915), the drain
(DataProcessingDevice.cxx:2010-2024), the end of stream (:2057-2083) and the early return
of `tryDispatchComputation` (:2728-2733). None of it is on dev; `doRun` and
`processWhenAny` are the same as on dev. The line numbers in the rest of this comment are
those of ae4d36d2fb3d / 85d371b220bc.

At the tip of ktf's MT stack (O2 ae4d36d2fb3d), a processor labelled "reentrant"
holds `dispatchMutex` only while it picks (9e532ddd7915): its streams run their
actions concurrently, and a picked slot is skipped by every other pick until its
`completeSlot` (the F1 fix in `DataRelayer::getReadyToProcess`, and
`DataRelayer::hasDirtySlots`). The end of stream, in
`DataProcessingDevice::doHousekeeping` (src/DataProcessingDevice.cxx), runs on the loop:

1. drain: `while ((tryDispatchComputation(ref, completed, true) || dropAndAnnounceBeforeEndOfStream(ref)) && shouldProcess)`
   (`Ev.begin 0` ... `Ev.fin 0`, then `Ev.exitDrain` once a pick finds nothing);
2. `std::unique_lock inFlight(context.inFlightMutex)` (`Ev.lockW`): every
   `tryDispatchComputation` holds it shared from before the pick to its end;
3. the EoS callbacks, then `inFlight.unlock()` (`Ev.cb`);
4. `dropAndAnnounceBeforeEndOfStream`, then `DataProcessingHelpers::sendEndOfStream`
   per channel (`Ev.sendEos`; queued and drained through the outbound queue,
   970ff54cdb0d, so its position in `out` is its position on the channel);
5. `relayer.clear()` (`Ev.clear`, `DataRelayer::clear`), `endOfStreamDone`, Idle.

Pool streams run `run_callback` → `DataProcessingDevice::doRun` → `tryDispatchComputation`
for work items queued earlier by the loop (`uv_queue_work` when `hasDirtySlots()`,
`Ev.queue`); `doRun` only returns early when the state is Idle. Nothing stops such a
work item from starting after step 3.

Steps of one dispatch (`Ev.begin`: shared `inFlightMutex` + `getReadyToProcess`
under `dispatchMutex` and the relayer mutex; `Ev.act`: `getInputSpan` →
`DataRelayer::completeSlot`, which logs "DPL internal error: completing timeslice"
when the slot no longer holds what was picked, `errs`; `Ev.out`: the outputs of
the action, queued; `Ev.fin`: the end of `tryDispatchComputation`).

Policies: `consumeWhenAll` (`Pol.all`) and `processWhenAny` (`Pol.any`,
src/CompletionPolicyHelpers.cxx: Consume when every input is there, Process when
some are, Wait when none). Two inputs per timeslice. `Slot.has` counts the inputs
relayed, `Slot.fresh` the payloads not yet handed out (`consumeExistingInputsForTimeslice`
moves the payloads and keeps the headers).

Ghosts recorded by `DataRelayer::clear` (`Ev.clear`):
* `dropPending`: valid slots which are dirty and for which the policy would not
  Wait: a pick would have dispatched them, and nothing ever will;
* `dropReady`: valid slots for which the policy would not Wait (for consumeWhenAll:
  the complete ones);
* `warned`: slots with payloads never handed out, which 8baaf10db471 reports as
  "never processed". A slot whose payloads a Process already took is cleared
  without a word.

`Sys.fix` is the fix (`exitDrain` waits until no slot is picked; the
in-flight lock is kept from the EoS callbacks to `clear`, and a dispatch which
gets the lock after the end of stream does nothing). It is O2 85d371b220bc, on
top of ae4d36d2fb3d (src/DataProcessingDevice.cxx and src/DataRelayer.cxx there), and
part of 9e532ddd7915 in the rebased stack:
* the drain's `waitForOtherStreams` (DataProcessingDevice.cxx:2010-2024), a third
  alternative of the drain's condition: for a reentrant processor with a slot
  picked (`DataRelayer::hasPickedSlots`), take `inFlightMutex` exclusively, i.e.
  wait until every stream is out (`Sys.allOut`), and go round once more. So the
  drain leaves only once no slot is picked (`exitDrain`'s `anyPicked = false`),
  the other streams' `act`/`out`/`fin` happening while it waits. It also leaves
  when slots are still picked with nothing in flight, which no stream will ever
  complete; not reachable here, where a slot is picked only inside a stream's
  `begin`..`fin`;
* the end of stream keeps `inFlightMutex` until after `relayer.clear()` and
  `endOfStreamDone = true` (DataProcessingDevice.cxx:2057-2083), the model's
  `writer` from `lockW` to `clear`;
* `DataProcessingDevice::tryDispatchComputation` returns false right after the
  shared `inFlightMutex` once `endOfStreamDone` (DataProcessingDevice.cxx:2707-2712),
  the model's `Sys.over` in `begin`. `endOfStreamDone` is set at the end rather than
  at `lockW`, which is the same: no `begin` can happen while the lock is held.

**In O2 #16376** (MT PR 3, merged as 828b3dec855a..97ae25d428d9) the commits of ktf's stack cited here are:
8baaf10db471 → a6e1048abcd7. The patches are the same; the analysis above stays at the revisions
it names.
-/

namespace DPL.EosR

inductive Pol | all | any
  deriving DecidableEq, Repr

inductive Op | wait | process | consume
  deriving DecidableEq, Repr

structure Slot where
  ts : Nat := 0
  valid : Bool := false
  dirty : Bool := false
  picked : Bool := false
  has : Nat := 0
  fresh : Nat := 0
  deriving DecidableEq, Repr

def op : Pol → Slot → Op
  | .all, sl => if 2 ≤ sl.has then .consume else .wait
  | .any, sl => if 2 ≤ sl.has then .consume else if sl.has = 0 then .wait else .process

structure St where
  queued : Bool := false
  inside : Bool := false
  batch : List (Nat × Nat × Op) := []
  cur : Option Nat := none
  deriving DecidableEq, Repr

inductive Ph | streaming | draining | waitW | held | post2 | post3 | done
  deriving DecidableEq, Repr

inductive Out | data (t : Nat) | eos
  deriving DecidableEq, Repr

structure Sys where
  fix : Bool
  pol : Pol
  nSlots : Nat
  nStreams : Nat
  slots : Nat → Slot
  streams : Nat → St
  ph : Ph
  writer : Bool
  closed : Bool
  out : List Out
  consumed : List Nat
  dropPending : List Nat
  dropReady : List Nat
  warned : List Nat
  errs : Nat

namespace Sys

def vis (s : Sys) (k : Nat) : Bool :=
  (s.slots k).valid && (s.slots k).dirty && !(s.slots k).picked

def anyVis (s : Sys) : Bool := (List.range s.nSlots).any s.vis

def anyPicked (s : Sys) : Bool := (List.range s.nSlots).any fun k => (s.slots k).picked

def allOut (s : Sys) : Bool := (List.range s.nStreams).all fun i => !(s.streams i).inside

/-- `getReadyToProcess`: every visible slot is looked at and made clean; those the
policy does not Wait for are picked. -/
def passSlots (s : Sys) : Nat → Slot := fun k =>
  if k < s.nSlots ∧ s.vis k = true then
    { s.slots k with dirty := false, picked := op s.pol (s.slots k) != .wait }
  else s.slots k

def passBatch (s : Sys) : List (Nat × Nat × Op) :=
  (List.range s.nSlots).filterMap fun k =>
    if s.vis k = true ∧ op s.pol (s.slots k) ≠ .wait then some (k, (s.slots k).ts, op s.pol (s.slots k)) else none

def setSt (s : Sys) (i : Nat) (st : St) : Sys := { s with streams := upd s.streams i st }

/-- The data processor has ended: Idle, or (fix) closed. -/
def over (s : Sys) : Bool := s.ph == .done || (s.fix && s.closed)

end Sys

inductive Ev
  /-- Input `t` relayed into slot `k` (a new timeslice, or the second input). -/
  | relay (k t : Nat)
  | eosIn
  | queue (i : Nat)
  | begin (i : Nat)
  | act (i : Nat)
  | out (i : Nat)
  | fin (i : Nat)
  | exitDrain
  | lockW
  | cb
  | sendEos
  | clear
  deriving DecidableEq, Repr

/-- Environment events: only before the end of stream. -/
def Ev.env : Ev → Bool
  | .relay .. | .eosIn | .queue _ => true
  | _ => false

open Sys

def step (s : Sys) : Ev → Option Sys
  | .relay k t =>
    let sl := s.slots k
    if s.ph = .streaming ∧ k < s.nSlots then
      if sl.valid = true ∧ sl.ts = t ∧ sl.has < 2 then
        some { s with slots := upd s.slots k { sl with has := sl.has + 1, fresh := sl.fresh + 1, dirty := true } }
      else if sl.valid = false ∧ sl.picked = false then
        some { s with slots := upd s.slots k { ts := t, valid := true, dirty := true, has := 1, fresh := 1 } }
      else none
    else none
  | .eosIn => if s.ph = .streaming then some { s with ph := .draining } else none
  | .queue i =>
    let st := s.streams i
    if s.ph = .streaming ∧ 1 ≤ i ∧ i < s.nStreams ∧ st.queued = false ∧ st.inside = false ∧ s.anyVis = true then
      some (s.setSt i { st with queued := true })
    else none
  | .begin i =>
    let st := s.streams i
    if i < s.nStreams ∧ st.inside = false ∧ s.writer = false ∧
        ((i = 0 ∧ s.ph = .draining ∧ s.anyVis = true) ∨ (i ≠ 0 ∧ st.queued = true)) then
      if s.over = true then some (s.setSt i { st with inside := true, queued := false, batch := [] })
      else some { s.setSt i { st with inside := true, queued := false, batch := s.passBatch } with slots := s.passSlots }
    else none
  | .act i =>
    let st := s.streams i
    match st.batch with
    | (k, t, o) :: rest =>
      if i < s.nStreams ∧ st.inside = true ∧ st.cur = none then
        let sl := s.slots k
        let err := if sl.picked = true ∧ sl.valid = true ∧ sl.ts = t then 0 else 1
        let sl' : Slot := if o = .consume then {} else { sl with picked := false, fresh := 0 }
        some { s.setSt i { st with batch := rest, cur := some t } with
          slots := upd s.slots k sl'
          consumed := if o = .consume then s.consumed ++ [t] else s.consumed
          errs := s.errs + err }
      else none
    | [] => none
  | .out i =>
    let st := s.streams i
    match st.cur with
    | some t => if i < s.nStreams then some { s.setSt i { st with cur := none } with out := s.out ++ [.data t] } else none
    | none => none
  | .fin i =>
    let st := s.streams i
    if i < s.nStreams ∧ st.inside = true ∧ st.batch = [] ∧ st.cur = none then
      some (s.setSt i { st with inside := false })
    else none
  | .exitDrain =>
    if s.ph = .draining ∧ (s.streams 0).inside = false ∧ s.anyVis = false ∧
        (s.fix = true → s.anyPicked = false) then
      some { s with ph := .waitW }
    else none
  | .lockW =>
    if s.ph = .waitW ∧ s.allOut = true then
      some { s with ph := .held, writer := true, closed := s.fix }
    else none
  | .cb => if s.ph = .held then some { s with ph := .post2, writer := s.fix } else none
  | .sendEos => if s.ph = .post2 then some { s with ph := .post3, out := s.out ++ [.eos] } else none
  | .clear =>
    if s.ph = .post3 then
      let ks := List.range s.nSlots
      some { s with
        ph := .done, writer := false
        dropPending := ks.filter fun k => (s.slots k).valid && (s.slots k).dirty && op s.pol (s.slots k) != .wait
        dropReady := ks.filter fun k => (s.slots k).valid && op s.pol (s.slots k) != .wait
        warned := ks.filter fun k => (s.slots k).valid && 0 < (s.slots k).fresh
        slots := fun _ => {} }
    else none

def Sys.run (s : Sys) : List Ev → Option Sys
  | [] => some s
  | e :: es => (step s e).bind fun s' => Sys.run s' es

def mk (fix : Bool) (pol : Pol) (nSlots nStreams : Nat) : Sys where
  fix := fix
  pol := pol
  nSlots := nSlots
  nStreams := nStreams
  slots := fun _ => {}
  streams := fun _ => {}
  ph := .streaming
  writer := false
  closed := false
  out := []
  consumed := []
  dropPending := []
  dropReady := []
  warned := []
  errs := 0

/-! ## Findings at the stack tip (traces checked by `decide`)

F-EoS-a. processWhenAny, two streams. Pool stream 1 picks timeslice 5 with one of
its two inputs (Process). The second input is relayed while the slot is picked,
then the end of stream arrives. The drain's pick skips the picked slot, finds
nothing, and the drain ends. Stream 1 completes its Process (which hands out both
payloads and leaves the slot dirty and complete), the EoS goes out, and `clear()`
drops the slot: the Consume of timeslice 5 never runs, and since its payloads were
handed out, `clear()` does not warn either. Without the label the drain's
`tryDispatchComputation` would have waited on `dispatchMutex` and then consumed it. -/

def evA : List Ev :=
  [.relay 0 5, .queue 1, .begin 1, .relay 0 5, .eosIn, .exitDrain,
   .act 1, .out 1, .fin 1, .lockW, .cb, .sendEos, .clear]

def tA : Option Sys := (mk false .any 1 2).run evA

theorem tA_drops_pending :
    tA.map (fun s => (s.consumed, s.dropPending, s.warned, s.out)) =
      some ([], [0], [], [.data 5, .eos]) := by decide

/-- With the fix the drain cannot end while slot 0 is picked ... -/
theorem tA_fix_blocked : (mk true .any 1 2).run evA = none := by decide

/-- ... and once stream 1 is done the drain consumes timeslice 5 itself. -/
theorem tA_fix :
    ((mk true .any 1 2).run
      [.relay 0 5, .queue 1, .begin 1, .relay 0 5, .eosIn, .act 1, .out 1, .fin 1,
       .begin 0, .act 0, .out 0, .fin 0, .exitDrain, .lockW, .cb, .sendEos, .clear]).map
      (fun s => (s.consumed, s.dropPending, s.out)) =
      some ([5], [], [.data 5, .data 5, .eos]) := by decide

/-! F-EoS-b. As F-EoS-a, with a second pool work item (stream 2) queued while the
slot was dirty and not yet started. It starts after `inFlight.unlock()`, picks the
now complete slot and consumes it while the loop sends the end of stream and clears
the relayer: its output goes out after the end of stream on the same channel, and
its `completeSlot` finds the slot cleared ("DPL internal error"). -/

def evB : List Ev :=
  [.relay 0 5, .queue 1, .queue 2, .begin 1, .relay 0 5, .eosIn, .exitDrain,
   .act 1, .out 1, .fin 1, .lockW, .cb, .begin 2, .sendEos, .clear, .act 2, .out 2, .fin 2]

def tB : Option Sys := (mk false .any 1 3).run evB

theorem tB_after_eos :
    tB.map (fun s => (s.out, s.errs, s.consumed)) = some ([.data 5, .eos, .data 5], 1, [5]) := by decide

/-- With the fix: stream 2 cannot start while the end of stream holds the lock, and
after it finds the processor closed. -/
theorem tB_fix :
    ((mk true .any 1 3).run
      [.relay 0 5, .queue 1, .queue 2, .begin 1, .relay 0 5, .eosIn, .act 1, .out 1, .fin 1,
       .begin 0, .act 0, .out 0, .fin 0, .exitDrain, .lockW, .cb, .sendEos, .clear,
       .begin 2, .fin 2]).map (fun s => (s.out, s.errs, s.consumed)) =
      some ([.data 5, .data 5, .eos], 0, [5]) ∧
    (mk true .any 1 3).run
      [.relay 0 5, .queue 1, .queue 2, .begin 1, .relay 0 5, .eosIn, .act 1, .out 1, .fin 1,
       .begin 0, .act 0, .out 0, .fin 0, .exitDrain, .lockW, .cb, .begin 2] = none := by decide

/-- consumeWhenAll: the same events cannot even produce a pending slot: a slot is
picked only once complete, so no input can arrive while it is picked. -/
theorem tA_all : (mk false .all 1 2).run [.relay 0 5, .relay 0 5, .queue 1, .begin 1, .relay 0 5] = none ∧
    ((mk false .all 1 2).run [.relay 0 5, .relay 0 5, .queue 1, .begin 1, .eosIn, .exitDrain,
      .act 1, .out 1, .fin 1, .lockW, .cb, .sendEos, .clear]).map
      (fun s => (s.consumed, s.dropReady, s.out)) = some ([5], [], [.data 5, .eos]) := by decide

end DPL.EosR
