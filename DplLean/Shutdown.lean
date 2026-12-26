import DplLean.Basic
import DplLean.QuotaClaim

/-!
# Shutdown with thread-pool work in flight

O2 remote/dev **6d5fac0a9646** (MT PR 3, #16376, merged: `DPL_THREADPOOL_SIZE>0`). What
happens on Stop, SIGTERM/SIGINT, quit and end of stream while pool threads are still
dispatching, draining the outbound queue, or have a completion queued in uv.

## The code

Line numbers are those of 6d5fac0a9646 (src/ is `Framework/Core/src`).

* `DataProcessingDevice::Run` (src/DataProcessingDevice.cxx:1253-1570). The loop runs
  `while (state.transitionHandling != TransitionHandlingState::Expired || anyStreamRunning())`
  (:1279), where `anyStreamRunning` (:1270-1272) is "some `TaskStreamInfo::running`".
  Each iteration: `updateStateTransition` (:1316-1321), the asynchronous queue and the
  metrics, `uv_run` (:1365), which runs the timers and the pool completions, then
  `doPrepare` (:1397, receive and relay, `Ev.relay`, `Ev.inputEos`), then the choice of a
  stream which is not running (:1404-1412) and, unless the transition expired (:1419),
  either `uv_queue_work(state.loop, stream.task, run_callback, run_completion)` when
  `DataRelayer::hasDirtySlots()` (`Ev.queue`), or `run_callback` and `run_completion`
  inline (`Ev.inline`) (:1500-1509). `stream.running = true` is set before (:1490).
* `run_callback` (:221-231), on a pool thread: `DataProcessingDevice::doRun` (:1749-1765),
  which returns at once when the state is Idle and otherwise calls
  `tryDispatchComputation` (:2324-2788). That holds `context.dispatchMutex` from
  `getReadyToProcess` to its end (:2503), dispatches what is ready (`Ev.acquire`, picks
  under the lock; `Ev.finish`, runs it, sends its outputs through the outbound queue and
  releases the lock), and, if then `state.streaming == StreamingState::EndOfStreaming &&
  !drainingAtEndOfStream`, broadcasts the end of stream and switches to Idle (:2777-2785).
  It returns false before that when nothing is ready (:2507-2511).
* `run_completion` (:271-315), on the loop, from `uv_run`: the quota, then
  `DataProcessingDevice::doHousekeeping` (:1771-1890), then `task->running = false`
  (`Ev.complete`). So `running` is false only once the work callback has returned
  (libuv runs the done callback after the work callback).
* `doHousekeeping` (`Ev.hk1`, `Ev.hk2`, `Ev.drain`, `Ev.cb`, `Ev.send`): returns at Idle;
  dangling inputs and one `tryDispatchComputation` (`hk1`); if `context.allDone` and
  Streaming, EndOfStreaming (:1803-1806, `hk2`); then, in EndOfStreaming (:1808-1879): the
  drain `tryDispatchComputation(ref, completed, true)` until nothing is ready (:1820-1840,
  `drain`), the EndOfStream callbacks (:1853-1858, `cb`: their outputs, `Out.eosData`),
  `sendEndOfStream` on every output channel, `relayer.clear()` and Idle (:1861-1868,
  `send`). None of it holds `dispatchMutex` except inside `tryDispatchComputation`.
* After `Run` returns, `PostRun` (:1229-1245: `stopPollers`, the Stop callbacks, among them
  the writers' file close of writerstop, if merged), `ResetTask` (:1892-1909:
  `DataRelayer::clear`, which reports "Dropping timeslice ... it was never processed"
  for what is still there, src/DataRelayer.cxx:995-1039), `Reset`; then `doChild` returns
  and destroys the device and the services (src/runDataProcessing.cxx:1139-1143). This
  is `Ev.exit`, `Ev.teardown`.
* Stop, SIGTERM and SIGINT (FairMQ's control plugin) and the driver's quit all reach the
  device as a new FairMQ state: `DataProcessingHelpers::updateStateTransition`
  (src/DataProcessingHelpers.cxx:314-365) makes `transitionHandling` Requested, with the
  grace timer `on_transition_requested_expired` (:297-312) to make it Expired, or Expired at
  once (`Ev.request`, `Ev.expire`); `Run` also makes it Expired once Idle (:1318-1321).
  It never goes back within a run.

## The model

One processor (the `dispatchMutex` serialises it), `n` pool streams, an ordered consumer
(`consumeWhenAllOrdered`, src/CompletionPolicyHelpers.cxx:177-210) of one input: a
timeslice is ready when it is the next one (`Sys.ready`), and a pick consumes it and moves
the next one on (`Sys.consume`). One pick takes one timeslice: `getReadyToProcess` visits
the slots from the last one down (src/DataRelayer.cxx:816), so with timeslice `k` in slot
`k` the next one is found only on the following pass (`ConsumeAndRescan` keeps it dirty).
Dirty is "something pending". Steps are atomic: a pick, a dispatch with its sends, and
each part of the housekeeping. The user code of a dispatch and every send terminate: a
send blocked by backpressure returns when the transition interrupts the transports
(FairMQ `Device::InterruptTransports` on a new transition; `shmem::Socket::Send` returns
`TransferCode::interrupted`).

## Results

1. **No use after release** (`exit_all_free`, `torn_no_pool`): `Run` leaves only when no
   stream is running, so no pool thread and no completion is left once the services go;
   from then on no pool step is possible.
2. **No hang** (`progress`, `step_dec`, `run_bound`): once the transition expired, some
   step is always possible until the teardown, and every step decreases `measure`: every
   interleaving reaches the teardown in at most `measure s` steps.
3. **Outputs on Stop / exit** (`stop_outputs`): at the teardown every timeslice relayed
   was dispatched with its outputs handed to the channels, or dropped by
   `DataRelayer::clear`, which reports it.
4. **Finding F-Stop-EoS: the end of stream overtakes outputs** (`tEos_dev`). With two pool
   streams, a pool dispatch which ends while the loop's housekeeping is in its
   end-of-stream drain broadcasts the end of stream itself (:2777-2785), and the loop's
   EndOfStream callback outputs and second end of stream go out after it
   (`dev_eos_not_last`). Fix: pool dispatches leave the end of stream to the housekeeping
   (`Sys.fix`; in O2, `doRun` passes `drainingAtEndOfStream = true` at :1762, or the
   broadcast at :2777-2785 goes, since `run_completion` always runs the housekeeping
   after a dispatch): then the end of stream is the last thing sent, once
   (`fix_eos_last`), for every interleaving and every number of streams.
5. **The computing quota** (last section): `Sys` alone lets any free stream be queued.
   In `Run` a stream is dispatched only with offers which are enough, and a device which
   gets no offers from the driver (every device but the AOD reader) has one, offer 0,
   held by its stream until the completion: one stream at a time, the housekeeping never
   overlaps a pool dispatch, and F-Stop-EoS is unreachable at dev (`quota_one_stream`,
   `quota_hk_alone`, `quota_eos_last`). It needs a second offer (`drv_eos_not_last`).
   Results 1-3 and the fix hold under the quota (`qreach_reach`).

Not modelled: exceptions (an exception which leaves `Run` on the loop while a pool
dispatch runs unwinds `doChild` and destroys the device under it before `callMain`'s
rethrow terminates; one which leaves `run_callback` on a pool thread terminates at once),
sends cut by FairMQ's interrupt (the sending policies ignore `TransferCode::interrupted`,
src/SendingPolicy.cxx:58-65: on Stop under backpressure an output is dropped without a
word, with or without a pool), timer-only devices (`updateStateTransition` switches them
to EndOfStreaming, :326-328, and a dispatch then broadcasts and goes Idle, so the
housekeeping returns before the EndOfStream callbacks, with or without a pool), several
processors per device and reentrant streams (not on dev).
-/

namespace DPL.Stop

/-- `DeviceState::transitionHandling` (src/DeviceState.h:120). -/
inductive TH | none | requested | expired
  deriving DecidableEq, Repr

/-- `StreamingState`. -/
inductive SS | streaming | eosing | idle
  deriving DecidableEq, Repr

/-- A pool stream (`TaskStreamInfo` and its `uv_work_t`): `free` is `running = false`;
`queued` is queued in uv, not yet past `dispatchMutex`; `holding t` is inside
`tryDispatchComputation` with the lock, dispatching timeslice `t`; `done` is
`run_callback` returned, `run_completion` pending on the loop. -/
inductive Ph | free | queued | holding (t : Nat) | done
  deriving DecidableEq, Repr

/-- Where the loop thread is: the loop body, the parts of `doHousekeeping`, after
`Run` (`exited`: `PostRun`/`ResetTask`), after the services are destroyed (`torn`). -/
inductive Pc | loop | hk1 | hk2 | drain | cb | send | exited | torn
  deriving DecidableEq, Repr

/-- What goes out on the output channel, in order. -/
inductive Out | data (t : Nat) | eosData | eos
  deriving DecidableEq, Repr

structure Sys where
  /-- Pool dispatches do not broadcast the end of stream. -/
  fix : Bool
  /-- `DPL_THREADPOOL_SIZE`. -/
  n : Nat
  streams : Nat → Ph
  th : TH
  ss : SS
  pc : Pc
  /-- What upstream still sends. -/
  upstream : List Nat
  /-- `context.allDone`: every input channel saw its end of stream. -/
  inputsDone : Bool
  pending : List Nat
  /-- `DecongestionService::nextTimeslice`. -/
  next : Nat
  out : List Out
  relayed : List Nat
  consumed : List Nat
  /-- Dropped by `DataRelayer::clear`, with its "never processed" report. -/
  dropped : List Nat

namespace Sys

def isHolding : Ph → Bool
  | .holding _ => true
  | _ => false

def anyHolding (s : Sys) : Bool := (List.range s.n).any fun i => isHolding (s.streams i)

def allFree (s : Sys) : Bool := (List.range s.n).all fun i => s.streams i == .free

def ready (s : Sys) : Bool := s.pending.contains s.next

def consume (s : Sys) : Sys :=
  { s with pending := s.pending.erase s.next, next := s.next + 1, consumed := s.consumed ++ [s.next] }

def setP (s : Sys) (i : Nat) (p : Ph) : Sys := { s with streams := upd s.streams i p }

end Sys

open Sys

inductive Ev
  | relay | inputEos | request | expire
  | queue (i : Nat) | inline (i : Nat) | acquire (i : Nat) | finish (i : Nat) | complete (i : Nat)
  | hk1 | hk2 | drain | cb | send | exit | teardown
  deriving DecidableEq, Repr

def step (s : Sys) : Ev → Option Sys
  | .relay =>
    match s.upstream with
    | t :: rest =>
      if s.pc = .loop then
        some { s with upstream := rest, pending := s.pending ++ [t], relayed := s.relayed ++ [t] }
      else none
    | [] => none
  | .inputEos =>
    if s.pc = .loop ∧ s.upstream = [] ∧ s.inputsDone = false then some { s with inputsDone := true } else none
  | .request => if s.th = .none then some { s with th := .requested } else none
  | .expire => if s.th = .requested then some { s with th := .expired } else none
  | .queue i =>
    if s.pc = .loop ∧ i < s.n ∧ s.streams i = .free ∧ s.th ≠ .expired ∧ s.pending ≠ [] then
      some (s.setP i .queued)
    else none
  | .inline i =>
    if s.pc = .loop ∧ i < s.n ∧ s.streams i = .free ∧ s.th ≠ .expired ∧ s.pending = [] ∧
        s.anyHolding = false then
      some { s with pc := .hk1 }
    else none
  | .acquire i =>
    if i < s.n ∧ s.streams i = .queued ∧ s.anyHolding = false then
      if s.ss ≠ .idle ∧ s.ready = true then some (s.consume.setP i (.holding s.next))
      else some (s.setP i .done)
    else none
  | .finish i =>
    match s.streams i with
    | .holding t =>
      if i < s.n then
        if s.ss = .eosing ∧ s.fix = false then
          some { s.setP i .done with out := s.out ++ [.data t, .eos], ss := .idle }
        else some { s.setP i .done with out := s.out ++ [.data t] }
      else none
    | _ => none
  | .complete i =>
    if s.pc = .loop ∧ i < s.n ∧ s.streams i = .done then some { s.setP i .free with pc := .hk1 } else none
  | .hk1 =>
    if s.pc = .hk1 then
      if s.ss = .idle then some { s with pc := .loop }
      else if s.anyHolding = false then
        if s.ready = true then some { s.consume with pc := .hk2, out := s.out ++ [.data s.next] }
        else some { s with pc := .hk2 }
      else none
    else none
  | .hk2 =>
    if s.pc = .hk2 then
      if s.inputsDone = true ∧ s.ss = .streaming then some { s with ss := .eosing, pc := .drain }
      else if s.ss = .eosing then some { s with pc := .drain }
      else some { s with pc := .loop }
    else none
  | .drain =>
    if s.pc = .drain ∧ s.anyHolding = false then
      if s.ready = true then some { s.consume with out := s.out ++ [.data s.next] }
      else some { s with pc := .cb }
    else none
  | .cb => if s.pc = .cb then some { s with pc := .send, out := s.out ++ [.eosData] } else none
  | .send =>
    if s.pc = .send then
      some { s with pc := .loop, out := s.out ++ [.eos], ss := .idle, dropped := s.dropped ++ s.pending, pending := [] }
    else none
  | .exit => if s.pc = .loop ∧ s.th = .expired ∧ s.allFree = true then some { s with pc := .exited } else none
  | .teardown =>
    if s.pc = .exited then some { s with pc := .torn, dropped := s.dropped ++ s.pending, pending := [] } else none

def Sys.run (s : Sys) : List Ev → Option Sys
  | [] => some s
  | e :: es => (step s e).bind fun s' => Sys.run s' es

def init (fix : Bool) (n : Nat) (up : List Nat) : Sys where
  fix := fix
  n := n
  streams := fun _ => .free
  th := .none
  ss := .streaming
  pc := .loop
  upstream := up
  inputsDone := false
  pending := []
  next := 0
  out := []
  relayed := []
  consumed := []
  dropped := []

inductive Reach : Sys → Prop
  | init (fix : Bool) (n : Nat) (up : List Nat) : Reach (init fix n up)
  | step {s s' : Sys} {e : Ev} : Reach s → step s e = some s' → Reach s'

/-! ## F-Stop-EoS (trace checked by `decide`)

Two pool streams, upstream sends timeslices 0, 1, 2 and its end of stream. As in
`Run`, the first dispatch goes to stream 1 (the last one not running, :1404-1412).

1. 0 is relayed; stream 1 is queued and picks it (`next` = 1).
2. 1 and 2 are relayed, then upstream's end of stream (`allDone`); stream 0 is queued
   (slots are dirty: 2 is `Retry`), its worker is not yet at `dispatchMutex`.
3. Stream 1 sends the outputs of 0; still Streaming, so no end of stream. Its completion
   runs `doHousekeeping` on the loop: `tryDispatchComputation` gets the lock first and
   dispatches 1 (`next` = 2).
4. Stream 0 gets the lock and picks 2. The housekeeping goes on: `allDone`, so
   EndOfStreaming (:1803-1806), and the drain waits for the lock.
5. Stream 0 ends its dispatch of 2, sees EndOfStreaming with `drainingAtEndOfStream`
   false, and broadcasts the end of stream and switches to Idle (:2777-2785).
6. The drain finds nothing; the EndOfStream callbacks run and their outputs go out after
   the end of stream, followed by a second end of stream.

A downstream which has seen the first end of stream on every input runs its own end of
stream and clears its relayer: what comes after it on that channel is never processed.
Data still ready in step 6 (a timeslice 3) would be dispatched after it too. Needs two
streams and a dispatch which becomes ready only after the housekeeping's first pick:
with `consumeWhenAllOrdered` (`Retry` until in order) that is the next timeslice. -/

def evEos : List Ev :=
  [.relay, .queue 1, .acquire 1, .relay, .relay, .inputEos, .queue 0,
   .finish 1, .complete 1, .hk1, .acquire 0, .hk2, .finish 0, .drain, .cb, .send]

theorem tEos_dev :
    ((init false 2 [0, 1, 2]).run evEos).map (·.out) =
      some [.data 0, .data 1, .data 2, .eos, .eosData, .eos] := by decide

/-- With the fix the same schedule sends the end of stream last, once. -/
theorem tEos_fix :
    ((init true 2 [0, 1, 2]).run evEos).map (·.out) =
      some [.data 0, .data 1, .data 2, .eosData, .eos] := by decide

/-! ## Proofs -/

theorem anyHolding_false {s : Sys} : s.anyHolding = false ↔ ∀ i < s.n, isHolding (s.streams i) = false := by
  simp [anyHolding, List.any_eq_false]

theorem allFree_true {s : Sys} : s.allFree = true ↔ ∀ i < s.n, s.streams i = .free := by
  simp [allFree, List.all_eq_true]

/-- The loop leaves only with every stream free; everything relayed is consumed, pending
or dropped; everything consumed is out or being dispatched by a stream. -/
structure Inv (s : Sys) : Prop where
  free : s.pc = .exited ∨ s.pc = .torn → ∀ i < s.n, s.streams i = .free
  relayed : ∀ t ∈ s.relayed, t ∈ s.consumed ∨ t ∈ s.pending ∨ t ∈ s.dropped
  consumed : ∀ t ∈ s.consumed, Out.data t ∈ s.out ∨ ∃ i < s.n, s.streams i = .holding t
  torn : s.pc = .torn → s.pending = []

theorem inv_init (fix : Bool) (n : Nat) (up : List Nat) : Inv (init fix n up) :=
  ⟨by simp [init], by simp [init], by simp [init], by simp [init]⟩

theorem mem_erase_or {l : List Nat} {a t : Nat} (h : t ∈ l) : t = a ∨ t ∈ l.erase a := by
  by_cases e : t = a
  · exact .inl e
  · exact .inr ((List.mem_erase_of_ne e).2 h)

theorem cons_upd {C : List Nat} {O : List Out} {n i : Nat} {f : Nat → Ph} {p : Ph}
    (h3 : ∀ t ∈ C, Out.data t ∈ O ∨ ∃ j < n, f j = .holding t) (hi : ∀ t, f i ≠ .holding t) :
    ∀ t ∈ C, Out.data t ∈ O ∨ ∃ j < n, upd f i p j = .holding t := by
  intro t ht
  rcases h3 t ht with h | ⟨j, hj, hf⟩
  · exact .inl h
  · refine .inr ⟨j, hj, ?_⟩
    have : j ≠ i := fun e => hi t (e ▸ hf)
    rw [upd_ne _ _ this]; exact hf

theorem rel_consume {s : Sys}
    (h2 : ∀ t ∈ s.relayed, t ∈ s.consumed ∨ t ∈ s.pending ∨ t ∈ s.dropped) :
    ∀ t ∈ s.relayed, t ∈ s.consumed ++ [s.next] ∨ t ∈ s.pending.erase s.next ∨ t ∈ s.dropped := by
  intro t ht
  rcases h2 t ht with h | h | h
  · exact .inl (List.mem_append_left _ h)
  · rcases mem_erase_or (a := s.next) h with e | e
    · exact .inl (by simp [e])
    · exact .inr (.inl e)
  · exact .inr (.inr h)

theorem inv_step {s s' : Sys} {e : Ev} (hi : Inv s) (h : step s e = some s') : Inv s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hi
  cases e with
  | relay =>
    simp only [step] at h
    split at h
    · split at h
      · cases h
        refine ⟨by simp_all, ?_, h3, by simp_all⟩
        intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht ⊢
        rcases ht with ht | rfl
        · rcases h2 t ht with h | h | h <;> simp [h]
        · simp
      · cases h
    · cases h
  | inputEos =>
    simp only [step] at h; split at h
    · cases h; exact ⟨by simp_all, h2, h3, by simp_all⟩
    · cases h
  | request =>
    simp only [step] at h; split at h
    · cases h; exact ⟨h1, h2, h3, h4⟩
    · cases h
  | expire =>
    simp only [step] at h; split at h
    · cases h; exact ⟨h1, h2, h3, h4⟩
    · cases h
  | queue i =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      exact ⟨by simp_all [setP], h2, cons_upd h3 (by simp [c.2.2.1]), by simp_all [setP]⟩
    · cases h
  | inline i =>
    simp only [step] at h; split at h
    · cases h; exact ⟨by simp_all, h2, h3, by simp_all⟩
    · cases h
  | acquire i =>
    simp only [step] at h; split at h
    · rename_i c
      have hpc : ¬(s.pc = .exited ∨ s.pc = .torn) := fun hp => by
        have := h1 hp i c.1; simp_all
      split at h
      · cases h
        refine ⟨fun hp => absurd hp hpc, rel_consume h2, ?_, fun hp => absurd (.inr hp) hpc⟩
        simp only [setP, consume]
        intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact cons_upd h3 (by simp [c.2.1]) t ht
        · simp only [List.mem_singleton] at ht
          exact .inr ⟨i, c.1, by simp [ht]⟩
      · cases h
        exact ⟨fun hp => absurd hp hpc, h2, cons_upd h3 (by simp [c.2.1]), fun hp => absurd (.inr hp) hpc⟩
    · cases h
  | finish i =>
    simp only [step] at h
    split at h
    · rename_i t0 hs
      have hpc : ¬(s.pc = .exited ∨ s.pc = .torn) := fun hp => by
        split at h
        · have := h1 hp i ‹_›; simp_all
        · cases h
      have hc : ∀ t ∈ s.consumed, Out.data t ∈ s.out ++ [.data t0] ∨
          ∃ j < s.n, upd s.streams i .done j = .holding t := by
        intro t ht
        rcases h3 t ht with h | ⟨j, hj, hf⟩
        · exact .inl (List.mem_append_left _ h)
        · by_cases e : j = i
          · subst e; rw [hs] at hf; cases hf; exact .inl (by simp)
          · exact .inr ⟨j, hj, by rw [upd_ne _ _ e]; exact hf⟩
      split at h
      · split at h
        · cases h
          refine ⟨fun hp => absurd hp hpc, h2, ?_, fun hp => absurd (.inr hp) hpc⟩
          intro t ht
          rcases hc t ht with h | h
          · exact .inl (by simp only [List.mem_append, List.mem_cons] at h ⊢; rcases h with h | h <;> simp_all)
          · exact .inr h
        · cases h
          exact ⟨fun hp => absurd hp hpc, h2, hc, fun hp => absurd (.inr hp) hpc⟩
      · cases h
    · cases h
  | complete i =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      exact ⟨by simp_all, h2, cons_upd h3 (by simp [c.2.2]), by simp_all⟩
    · cases h
  | hk1 =>
    simp only [step] at h; split at h
    · rename_i c
      split at h
      · cases h; exact ⟨by simp_all, h2, h3, by simp_all⟩
      · split at h
        · split at h
          · cases h
            refine ⟨by simp_all, rel_consume h2, ?_, by simp_all⟩
            intro t ht
            simp only [consume, List.mem_append, List.mem_singleton] at ht ⊢
            rcases ht with ht | rfl
            · rcases h3 t ht with h | h
              · exact .inl (.inl h)
              · exact .inr h
            · exact .inl (.inr rfl)
          · cases h; exact ⟨by simp_all, h2, h3, by simp_all⟩
        · cases h
    · cases h
  | hk2 =>
    simp only [step] at h; split at h
    · split at h
      · cases h; exact ⟨by simp_all, h2, h3, by simp_all⟩
      · split at h
        · cases h; exact ⟨by simp_all, h2, h3, by simp_all⟩
        · cases h; exact ⟨by simp_all, h2, h3, by simp_all⟩
    · cases h
  | drain =>
    simp only [step] at h; split at h
    · split at h
      · cases h
        refine ⟨by simp_all [consume], rel_consume h2, ?_, by simp_all [consume]⟩
        intro t ht
        simp only [consume, List.mem_append, List.mem_singleton] at ht ⊢
        rcases ht with ht | rfl
        · rcases h3 t ht with h | h
          · exact .inl (.inl h)
          · exact .inr h
        · exact .inl (.inr rfl)
      · cases h; exact ⟨by simp_all, h2, h3, by simp_all⟩
    · cases h
  | cb =>
    simp only [step] at h; split at h
    · cases h
      refine ⟨by simp_all, h2, ?_, by simp_all⟩
      intro t ht; rcases h3 t ht with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr h
    · cases h
  | send =>
    simp only [step] at h; split at h
    · cases h
      refine ⟨by simp_all, ?_, ?_, by simp_all⟩
      · intro t ht; rcases h2 t ht with h | h | h <;> simp [h]
      · intro t ht; rcases h3 t ht with h | h
        · exact .inl (List.mem_append_left _ h)
        · exact .inr h
    · cases h
  | exit =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      refine ⟨fun _ => allFree_true.1 c.2.2, h2, h3, by simp⟩
    · cases h
  | teardown =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      refine ⟨fun _ => h1 (.inl c), ?_, h3, by simp⟩
      intro t ht; rcases h2 t ht with h | h | h <;> simp [h]
    · cases h


theorem reach_inv {s : Sys} (h : Reach s) : Inv s := by
  induction h with
  | init fix n up => exact inv_init fix n up
  | step _ hs ih => exact inv_step ih hs

/-- **No use after release.** Once `Run` has returned (`PostRun`, `ResetTask`) or the
services are gone, no stream is running: no pool thread is dispatching and no completion
is queued in uv. -/
theorem exit_all_free {s : Sys} (h : Reach s) (hp : s.pc = .exited ∨ s.pc = .torn) :
    ∀ i < s.n, s.streams i = .free :=
  (reach_inv h).free hp

/-- After the teardown no pool step, and no completion, can happen. -/
theorem torn_no_pool {s : Sys} (h : Reach s) (hp : s.pc = .torn) (i : Nat) :
    step s (.acquire i) = none ∧ step s (.finish i) = none ∧ step s (.complete i) = none := by
  have hf := exit_all_free h (.inr hp)
  refine ⟨?_, ?_, ?_⟩
  · simp only [step]; split
    · rename_i c; have := hf i c.1; simp_all
    · rfl
  · simp only [step]; split
    · split
      · rename_i hs _; have := hf i ‹_›; simp_all
      · rfl
    · rfl
  · simp [step, hp]

/-- **Outputs on Stop / exit.** At the teardown every timeslice relayed was dispatched
and its outputs handed to the channel, or dropped by `DataRelayer::clear`, which says so. -/
theorem stop_outputs {s : Sys} (h : Reach s) (hp : s.pc = .torn) :
    ∀ t ∈ s.relayed, Out.data t ∈ s.out ∨ t ∈ s.dropped := by
  obtain ⟨h1, h2, h3, h4⟩ := reach_inv h
  intro t ht
  rcases h2 t ht with hc | hpend | hd
  · rcases h3 t hc with ho | ⟨i, hi, hs⟩
    · exact .inl ho
    · have := h1 (.inr hp) i hi; simp_all
  · simp [h4 hp] at hpend
  · exact .inr hd

/-! ## No hang -/

def rank : Ph → Nat
  | .free => 0
  | .done => 1
  | .holding _ => 2
  | .queued => 3

def pcRank : Pc → Nat
  | .torn => 0
  | .exited => 1
  | .loop => 2
  | .send => 3
  | .cb => 4
  | .drain => 5
  | .hk2 => 6
  | .hk1 => 7

def rsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => rsum f k + f k

theorem rsum_congr {f g : Nat → Nat} : ∀ {k : Nat}, (∀ j < k, g j = f j) → rsum g k = rsum f k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [rsum]
    rw [rsum_congr (fun j hj => h j (by omega)), h k (by omega)]

theorem rsum_upd (f : Nat → Nat) (i v : Nat) :
    ∀ {k : Nat}, i < k → rsum (fun j => if j = i then v else f j) k + f i = rsum f k + v
  | 0, h => absurd h (by omega)
  | k + 1, h => by
    simp only [rsum]
    by_cases e : i = k
    · subst e
      rw [rsum_congr (f := f) (fun j hj => by simp; omega)]
      simp; omega
    · have := rsum_upd f i v (k := k) (by omega)
      have hk : (if k = i then v else f k) = f k := by simp; omega
      rw [hk]; omega

/-- The work left in the streams. -/
def R (f : Nat → Ph) (n : Nat) : Nat := rsum (fun i => rank (f i)) n

/-- What is left to do once the transition expired: the work of the streams (a queued
one picks, dispatches and completes), what upstream still sends, what is pending, and
where the loop is. -/
def nd (b : Bool) : Nat := cond b 0 1

def measure (s : Sys) : Nat :=
  8 * R s.streams s.n + 2 * s.upstream.length + s.pending.length + nd s.inputsDone + pcRank s.pc

theorem R_upd (f : Nat → Ph) (n i : Nat) (p : Ph) (hi : i < n) :
    R (upd f i p) n + rank (f i) = R f n + rank p := by
  have := rsum_upd (fun j => rank (f j)) i (rank p) hi
  simp only [R, upd_apply]
  rw [← this]; congr 1; apply rsum_congr; intro j _; split <;> rfl

theorem len_erase {l : List Nat} {a : Nat} (h : l.contains a = true) :
    (l.erase a).length + 1 = l.length := by
  have hm : a ∈ l := by simpa using h
  have := List.length_erase_of_mem hm
  have hp := List.length_pos_of_mem hm
  omega

theorem step_th {s s' : Sys} {e : Ev} (hx : s.th = .expired) (h : step s e = some s') :
    s'.th = .expired := by
  cases e <;> simp only [step] at h <;> (repeat' split at h) <;>
    (try simp only [Option.some.injEq, Option.reduceCtorEq] at h) <;> (try cases h) <;>
    simp_all [setP, consume]

/-- Every step after the expiry decreases `measure`. -/
theorem step_dec {s s' : Sys} {e : Ev} (hx : s.th = .expired) (h : step s e = some s') :
    measure s' < measure s := by
  cases e with
  | relay =>
    simp only [step] at h
    cases hu : s.upstream with
    | nil => simp [hu] at h
    | cons t rest =>
      simp only [hu] at h
      split at h
      · cases h; simp [measure, hu]; omega
      · cases h
  | inputEos =>
    simp only [step] at h; split at h
    · rename_i c; cases h; simp [measure, nd, c.2.2]
    · cases h
  | request => simp [step, hx] at h
  | expire => simp [step, hx] at h
  | queue i => simp [step, hx] at h
  | inline i => simp [step, hx] at h
  | acquire i =>
    simp only [step] at h; split at h
    · rename_i c
      split at h
      · rename_i r; cases h
        have m := R_upd s.streams s.n i (.holding s.next) c.1
        have l := len_erase r.2
        rw [c.2.1] at m
        simp only [measure, consume, setP, rank] at m ⊢
        omega
      · cases h
        have m := R_upd s.streams s.n i .done c.1
        rw [c.2.1] at m
        simp only [measure, setP, rank] at m ⊢
        omega
    · cases h
  | finish i =>
    simp only [step] at h; split at h
    · rename_i t0 hs
      split at h
      · have m := R_upd s.streams s.n i .done ‹_›
        rw [hs] at m
        split at h <;> cases h <;> simp only [measure, rank, setP] at m ⊢ <;> omega
      · cases h
    · cases h
  | complete i =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      have m := R_upd s.streams s.n i .free c.2.1
      rw [c.2.2] at m
      simp only [measure, setP, c.1, rank, pcRank] at m ⊢
      omega
    · cases h
  | hk1 =>
    simp only [step] at h; split at h
    · rename_i c
      split at h
      · cases h; simp [measure, c, pcRank]
      · split at h
        · split at h
          · rename_i r; cases h; have l := len_erase r
            simp only [measure, consume, c, pcRank]; omega
          · cases h; simp [measure, c, pcRank]
        · cases h
    · cases h
  | hk2 =>
    simp only [step] at h; split at h
    · rename_i c
      split at h
      · cases h; simp [measure, c, pcRank]
      · split at h
        · cases h; simp [measure, c, pcRank]
        · cases h; simp [measure, c, pcRank]
    · cases h
  | drain =>
    simp only [step] at h; split at h
    · rename_i c
      split at h
      · rename_i r; cases h; have l := len_erase r
        simp only [measure, consume]; omega
      · cases h; simp [measure, c.1, pcRank]
    · cases h
  | cb =>
    simp only [step] at h; split at h
    · rename_i c; cases h; simp [measure, c, pcRank]
    · cases h
  | send =>
    simp only [step] at h; split at h
    · rename_i c; cases h; simp [measure, c, pcRank]; omega
    · cases h
  | exit =>
    simp only [step] at h; split at h
    · rename_i c; cases h; simp [measure, c.1, pcRank]
    · cases h
  | teardown =>
    simp only [step] at h; split at h
    · rename_i c; cases h; simp [measure, c, pcRank]; omega
    · cases h

/-- **No hang**, part 1: after the expiry every sequence of steps is at most
`measure s` long, for every interleaving. -/
theorem run_bound {s : Sys} (hx : s.th = .expired) :
    ∀ (es : List Ev) {s' : Sys}, s.run es = some s' → es.length ≤ measure s := by
  intro es
  induction es generalizing s with
  | nil => intro _ _; simp
  | cons e es ih =>
    intro s' h
    simp only [Sys.run] at h
    cases hs : step s e with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs, Option.bind_some] at h
      have := ih (step_th hx hs) h
      have := step_dec hx hs
      simp; omega

/-- **No hang**, part 2: until the teardown some step is always possible: a stream
holding the lock can finish; otherwise the loop's housekeeping can go on, or a queued
stream pick, a done one complete, or, every stream free, `Run` return. Together with
`run_bound`: every interleaving after the expiry reaches the teardown. -/
theorem progress (s : Sys) (hx : s.th = .expired) (hp : s.pc ≠ .torn) :
    ∃ e s', step s e = some s' := by
  by_cases ha : s.anyHolding = true
  · obtain ⟨j, hj, hh⟩ : ∃ j < s.n, isHolding (s.streams j) = true := by
      simpa [anyHolding] using ha
    cases hs : s.streams j with
    | holding t =>
      refine ⟨.finish j, ?_⟩
      simp only [step, hs, hj, ↓reduceIte]
      split <;> simp
    | _ => simp [hs, isHolding] at hh
  · have ha : s.anyHolding = false := by simpa using ha
    cases hpc : s.pc with
    | torn => exact absurd hpc hp
    | exited => exact ⟨.teardown, by simp [step, hpc]⟩
    | hk1 =>
      refine ⟨.hk1, ?_⟩
      simp only [step, hpc, ha, ↓reduceIte]
      split
      · simp
      · split <;> simp
    | hk2 =>
      refine ⟨.hk2, ?_⟩
      simp only [step, hpc, ↓reduceIte]
      split
      · simp
      · split <;> simp
    | drain =>
      refine ⟨.drain, ?_⟩
      simp only [step, hpc, ha, and_self, ↓reduceIte]
      split <;> simp
    | cb => exact ⟨.cb, by simp [step, hpc]⟩
    | send => exact ⟨.send, by simp [step, hpc]⟩
    | loop =>
      by_cases hf : s.allFree = true
      · exact ⟨.exit, by simp [step, hpc, hx, hf]⟩
      · obtain ⟨i, hi, hne⟩ : ∃ i < s.n, s.streams i ≠ .free := by
          simpa [allFree] using hf
        cases hs : s.streams i with
        | free => exact absurd hs hne
        | queued =>
          refine ⟨.acquire i, ?_⟩
          simp only [step, hi, hs, ha, and_self, ↓reduceIte]
          split <;> simp
        | holding t =>
          have := (anyHolding_false.1 ha) i hi; simp [hs, isHolding] at this
        | done => exact ⟨.complete i, by simp [step, hpc, hi, hs]⟩

theorem step_n {s s' : Sys} {e : Ev} (h : step s e = some s') : s'.n = s.n ∧ s'.fix = s.fix := by
  cases e <;> simp only [step] at h <;> (repeat' split at h) <;>
    (try simp only [Option.some.injEq, Option.reduceCtorEq] at h) <;> (try cases h) <;>
    simp_all [setP, consume]

/-! ## The end of stream -/

theorem run_reach {s s' : Sys} (h : Reach s) : ∀ {es : List Ev}, s.run es = some s' → Reach s' := by
  intro es
  induction es generalizing s with
  | nil => intro h'; simp [Sys.run] at h'; exact h' ▸ h
  | cons e es ih =>
    intro h'
    simp only [Sys.run] at h'
    cases hs : step s e with
    | none => simp [hs] at h'
    | some s1 => simp only [hs, Option.bind_some] at h'; exact ih (Reach.step h hs) h'

/-- At dev the end of stream is not the last thing sent: `tEos_dev` is reachable. -/
theorem dev_eos_not_last : ∃ s, Reach s ∧ ∃ xs ys, s.out = xs ++ Out.eos :: ys ∧ ys ≠ [] := by
  cases h : (init false 2 [0, 1, 2]).run evEos with
  | none => have := tEos_dev; rw [h] at this; cases this
  | some s =>
    have ho : s.out = [.data 0, .data 1, .data 2, .eos, .eosData, .eos] := by
      have := tEos_dev; rw [h] at this; simpa using this
    exact ⟨s, run_reach (Reach.init false 2 [0, 1, 2]) h, [.data 0, .data 1, .data 2], [.eosData, .eos],
      by rw [ho]; rfl, by simp⟩

theorem anyHolding_upd {s : Sys} {i : Nat} {p : Ph} (h : s.anyHolding = false) (hp : isHolding p = false) :
    (s.setP i p).anyHolding = false := by
  rw [anyHolding_false] at h ⊢
  intro j hj
  simp only [setP, upd_apply]
  split
  · exact hp
  · exact h j hj

/-- What the fix keeps. -/
structure FixInv (s : Sys) : Prop where
  done : s.ss = .eosing → s.inputsDone = true
  up : s.inputsDone = true → s.upstream = []
  drain : s.pc = .drain → s.ss = .eosing
  cb : s.pc = .cb ∨ s.pc = .send → s.ss = .eosing ∧ s.ready = false ∧ s.anyHolding = false
  eos : Out.eos ∈ s.out → s.ss = .idle ∧ s.inputsDone = true ∧ s.anyHolding = false ∧
    (s.pc = .loop ∨ s.pc = .hk1 ∨ s.pc = .exited ∨ s.pc = .torn) ∧
    ∃ xs, s.out = xs ++ [.eos] ∧ Out.eos ∉ xs

theorem fixInv_init (fix : Bool) (n : Nat) (up : List Nat) : FixInv (init fix n up) :=
  ⟨by simp [init], by simp [init], by simp [init], by simp [init], by simp [init]⟩

/-- `FixInv` is kept by every step if pool dispatches leave the end of stream to the
housekeeping (`fix`), or if no stream holds the lock in EndOfStreaming (as under the
quota, `quota_eos_last`). -/
theorem fixInv_step {s s' : Sys} {e : Ev}
    (hf : s.fix = true ∨ ∀ i < s.n, isHolding (s.streams i) = true → s.ss ≠ .eosing)
    (hi : FixInv s) (h : step s e = some s') :
    FixInv s' := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := hi
  cases e with
  | relay =>
    simp only [step] at h
    cases hu : s.upstream with
    | nil => simp [hu] at h
    | cons t rest =>
      simp only [hu] at h
      split at h
      · rename_i c; cases h
        have hd : s.inputsDone = false := by
          cases hb : s.inputsDone
          · rfl
          · simp [k2 hb] at hu
        refine ⟨fun e => by simp_all, fun e => by simp_all, fun e => by simp_all, fun e => by simp_all, ?_⟩
        intro he; have := (k5 he).2.1; simp_all
      · cases h
  | inputEos =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      refine ⟨fun _ => rfl, fun _ => c.2.1, fun e => by simp_all, fun e => by simp_all, ?_⟩
      intro he; have := (k5 he).2.1; simp_all
    · cases h
  | request =>
    simp only [step] at h; split at h
    · cases h; exact ⟨k1, k2, k3, k4, k5⟩
    · cases h
  | expire =>
    simp only [step] at h; split at h
    · cases h; exact ⟨k1, k2, k3, k4, k5⟩
    · cases h
  | queue i =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      refine ⟨k1, k2, fun e => by simp_all [setP], fun e => by simp_all [setP], ?_⟩
      intro he
      obtain ⟨a, b, d, f, g⟩ := k5 he
      exact ⟨a, b, anyHolding_upd d rfl, by simp [setP, c.1], g⟩
    · cases h
  | inline i =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      refine ⟨k1, k2, fun e => by simp_all, fun e => by simp_all, ?_⟩
      intro he
      obtain ⟨a, b, d, f, g⟩ := k5 he
      exact ⟨a, b, d, by simp, g⟩
    · cases h
  | acquire i =>
    simp only [step] at h; split at h
    · rename_i c
      split at h
      · rename_i r; cases h
        refine ⟨k1, k2, k3, ?_, ?_⟩
        · intro hp
          have := (k4 hp).2.1; simp_all
        · intro he
          have := (k5 he).1; simp_all
      · cases h
        refine ⟨k1, k2, k3, ?_, ?_⟩
        · intro hp
          obtain ⟨a, b, d⟩ := k4 hp
          exact ⟨a, b, anyHolding_upd d rfl⟩
        · intro he
          obtain ⟨a, b, d, f, g⟩ := k5 he
          exact ⟨a, b, anyHolding_upd d rfl, f, g⟩
    · cases h
  | finish i =>
    simp only [step] at h; split at h
    · rename_i t0 hs
      have hh : s.anyHolding = true := by
        cases hb : s.anyHolding
        · exfalso
          split at h
          · have := (anyHolding_false.1 hb) i ‹_›; simp [hs, isHolding] at this
          · cases h
        · rfl
      split at h
      · rename_i hin
        split at h
        · rename_i c
          rcases hf with hf | hf
          · simp [hf] at c
          · exact absurd c.1 (hf i hin (by simp [hs, isHolding]))
        · cases h
          refine ⟨k1, k2, k3, fun hp => by have := (k4 hp).2.2; simp_all, ?_⟩
          intro he
          have : Out.eos ∈ s.out := by simpa using he
          have := (k5 this).2.2.1; simp_all
      · cases h
    · cases h
  | complete i =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      refine ⟨k1, k2, fun e => by simp_all, fun e => by simp_all, ?_⟩
      intro he
      obtain ⟨a, b, d, f, g⟩ := k5 he
      exact ⟨a, b, anyHolding_upd d rfl, by simp, g⟩
    · cases h
  | hk1 =>
    simp only [step] at h; split at h
    · rename_i c
      split at h
      · cases h
        refine ⟨k1, k2, fun e => by simp_all, fun e => by simp_all, ?_⟩
        intro he; obtain ⟨a, b, d, f, g⟩ := k5 he; exact ⟨a, b, d, by simp, g⟩
      · rename_i ni
        have hne : Out.eos ∉ s.out := fun he => ni (k5 he).1
        split at h
        · split at h
          · cases h
            refine ⟨k1, k2, fun e => by simp_all, fun e => by simp_all, ?_⟩
            intro he; simp at he; exact absurd he hne
          · cases h
            refine ⟨k1, k2, fun e => by simp_all, fun e => by simp_all, ?_⟩
            intro he; exact absurd he hne
        · cases h
    · cases h
  | hk2 =>
    simp only [step] at h; split at h
    · rename_i c
      have hne : Out.eos ∉ s.out := fun he => by have := (k5 he).2.2.2.1; simp_all
      split at h
      · rename_i d; cases h
        exact ⟨fun _ => d.1, k2, fun _ => rfl, fun e => by simp_all, fun he => absurd he hne⟩
      · split at h
        · rename_i _ d; cases h
          exact ⟨k1, k2, fun _ => d, fun e => by simp_all, fun he => absurd he hne⟩
        · cases h
          exact ⟨k1, k2, fun e => by simp_all, fun e => by simp_all, fun he => absurd he hne⟩
    · cases h
  | drain =>
    simp only [step] at h; split at h
    · rename_i c
      have hne : Out.eos ∉ s.out := fun he => by have := (k5 he).2.2.2.1; simp_all
      split at h
      · cases h
        refine ⟨k1, k2, fun _ => k3 c.1, fun e => by simp [consume, c.1] at e, ?_⟩
        intro he; simp at he; exact absurd he hne
      · rename_i r; cases h
        exact ⟨k1, k2, fun e => by simp_all, fun _ => ⟨k3 c.1, (by simpa using r : s.ready = false), c.2⟩, fun he => absurd he hne⟩
    · cases h
  | cb =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      have hne : Out.eos ∉ s.out := fun he => by have := (k5 he).2.2.2.1; simp_all
      refine ⟨k1, k2, fun e => by simp_all, fun _ => k4 (.inl c), ?_⟩
      intro he; simp at he; exact absurd he hne
    · cases h
  | send =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      have hne : Out.eos ∉ s.out := fun he => by have := (k5 he).2.2.2.1; simp_all
      obtain ⟨a, b, d⟩ := k4 (.inr c)
      exact ⟨fun e => by simp at e, k2, fun e => by simp at e, fun e => by simp at e,
        fun _ => ⟨rfl, k1 a, d, by simp, s.out, rfl, hne⟩⟩
    · cases h
  | exit =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      refine ⟨k1, k2, fun e => by simp at e, fun e => by simp at e, ?_⟩
      intro he; obtain ⟨a, b, d, f, g⟩ := k5 he; exact ⟨a, b, d, by simp, g⟩
    · cases h
  | teardown =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      refine ⟨k1, k2, fun e => by simp at e, fun e => by simp at e, ?_⟩
      intro he; obtain ⟨a, b, d, f, g⟩ := k5 he; exact ⟨a, b, d, by simp, g⟩
    · cases h

theorem reach_fixInv {s : Sys} (h : Reach s) (hf : s.fix = true) : FixInv s := by
  induction h with
  | init fix n up => exact fixInv_init fix n up
  | step hr hs ih =>
    have := (step_n hs).2
    exact fixInv_step (.inl (by rw [← this]; exact hf)) (ih (by rw [← this]; exact hf)) hs

/-- **The fix.** If pool dispatches leave the end of stream to the housekeeping, the end
of stream is the last thing the device sends, and it sends it once, for every
interleaving and every number of streams. -/
theorem fix_eos_last {s : Sys} (h : Reach s) (hf : s.fix = true) :
    ∀ xs ys, s.out = xs ++ Out.eos :: ys → ys = [] := by
  intro xs ys ho
  have he : Out.eos ∈ s.out := by rw [ho]; simp
  obtain ⟨-, -, -, -, zs, hz, hn⟩ := (reach_fixInv h hf).eos he
  rw [ho] at hz
  rcases List.eq_nil_or_concat ys with rfl | ⟨L, b, rfl⟩
  · rfl
  · exfalso
    have : (xs ++ Out.eos :: L) ++ [b] = zs ++ [Out.eos] := by simpa using hz
    have := (List.append_inj' this rfl).1
    exact hn (this ▸ by simp)

/-! ## The computing quota

`Run` dispatches on a stream only if `ComputingQuotaEvaluator::selectOffer` says the
offers are enough (src/DataProcessingDevice.cxx:1441, :1488), and `run_completion` gives
them back (`handleExpired`, `dispose`, :311-312) before the housekeeping (:313). The
offers are `QuotaClaim`'s (`SOffer`, `handleExpired`, `dispose`, `updateOffers`, the
evaluator of dev since 10e621402a6d, `Var.current`); here with the request of
`trivialTask` (src/ResourcePolicyHelpers.cxx:22-30: `Enough` for any offer), the policy of
every device but `internal-dpl-aod-reader.*` (src/ResourcePolicy.cxx:19-25).

* Offer 0 is valid, empty and never expires (`runtime = -1`,
  src/ComputingQuotaEvaluator.cxx:39-46, :155-156). Nothing invalidates it: only expired
  offers are pushed to `mExpiredOffers` (:157-162), `dispose` returns at it (:242-244), the
  SIGUSR1 handler and `updateOffers` fill invalid slots only.
* `selectOffer` skips an offer of another stream (:150-154). With `trivialTask` the first
  valid, free (or own), unexpired offer is `Enough` (:192-198) and is claimed (:203-206):
  offer 0, until its stream's completion disposes it.
* More offers come from the driver (`/shm-offer`, `/timeslice-offer`, `runtime = 10000`,
  src/WSDriverClient.cxx:113-121, :139-147), sent only to `internal-dpl-aod-reader`
  (src/ArrowSupport.cxx:192-198): `QS.drv`. The SIGUSR1 handler fills the first invalid
  slot with 1 GB (src/DataProcessingDevice.cxx:562-586, `Q.sig`) without setting
  `runtime` or `received`: in a slot never filled by `updateOffers` (the only writer of
  `received`, src/ComputingQuotaEvaluator.cxx:278) both are 0, and `0 + 0 < now`
  (`uv_now` > 0) expires it at the next select (:157). `Q.sel` expires every valid slot
  of `runtime` 0; other expiries are free (the select's `ex`), as in `QuotaClaim`.
  Driver offers have `runtime` 10000, so a slot of `runtime` 0 was never filled.
* A failed select runs `handleExpired` (src/DataProcessingDevice.cxx:1557): `QEv.fail`.
  The consumers (:307-309) change only `sharedMemory` and `timeslices`, which neither
  `trivialTask` nor the expiry reads: not modelled.

**Results.** Without driver offers (every device but the AOD reader): at most one stream
runs (`quota_one_stream`), the housekeeping never overlaps a pool dispatch
(`quota_hk_alone`), and the end of stream is last and once at dev, without the fix
(`quota_eos_last`): F-Stop-EoS is unreachable. With one more offer the trace of
`tEos_dev` is a run (`qtEos_drv`, `drv_eos_not_last`); the same schedule without it is
refused at the second select (`qtEos_nodrv`). Every run of the quota model is a run of
`Sys` with steps of the evaluator alone in between (`qreach_reach`), so `exit_all_free`,
`stop_outputs`, `fix_eos_last` hold (`q_exit_all_free`, `q_stop_outputs`,
`q_fix_eos_last`), every step after the expiry which changes `Sys` decreases `measure`
(`q_dec`), and some step is always possible until the teardown (`qprogress`). -/

namespace Q

abbrev SOffer := QuotaClaim.SOffer
abbrev V : Quota.Version := QuotaClaim.Var.current.v

/-- `selectOffer` (src/ComputingQuotaEvaluator.cxx:134-207) for stream `u` with
`trivialTask`'s request: the slots, `enough`, what was pushed to `mExpiredOffers`. -/
def sel (u : Int) (exp : Nat → Bool) : Nat → List SOffer → List SOffer × Bool × List Nat
  | _, [] => ([], false, [])
  | i, o :: os =>
    if o.valid then
      if o.user != -1 && o.user != u then
        let r := sel u exp (i + 1) os
        (o :: r.1, r.2)
      else if decide (0 ≤ o.runtime) && (o.runtime == 0 || exp i) then
        let r := sel u exp (i + 1) os
        (o :: r.1, r.2.1, i :: r.2.2)
      else ({ o with user := u } :: os, true, [])
    else
      let r := sel u exp (i + 1) os
      (o :: r.1, r.2)

/-- The SIGUSR1 handler's 1 GB offer in the first invalid slot. -/
def sigFill : List SOffer → List SOffer
  | [] => []
  | o :: os => if o.valid then o :: sigFill os else { o with shm := 1000000000, valid := true, user := -1 } :: os

def sig (sl : List SOffer) : List SOffer :=
  if sl.any (fun o => o.valid && o.shm != 0) then sl else sigFill sl

/-- `handleExpired` then `dispose` of stream `u` (`run_completion`, :311-312). -/
def release (u : Int) (pexp : List Nat) (sl : List SOffer) : List SOffer :=
  QuotaClaim.dispose V u 0 (QuotaClaim.handleExpired V pexp sl).1

end Q

/-- `Sys` with the evaluator of its device. `drv`: the driver sends it offers (only the
AOD reader). -/
structure QS where
  s : Sys
  slots : List QuotaClaim.SOffer
  pexp : List Nat
  drv : Bool

inductive QEv
  /-- A `Sys` step; `queue` and `inline` need a select which is enough (with expiry `ex`). -/
  | ev (e : Ev) (ex : List Nat)
  /-- A select which is not enough, then `handleExpired` (:1557). -/
  | fail (i : Nat) (ex : List Nat)
  /-- SIGUSR1. -/
  | sig
  /-- The loop moves the driver's offers into the evaluator (:1381-1384). -/
  | offers (ps : List Quota.Offer)

/-- The quota part of a `Sys` step `e` to `s'`. -/
def qev (x : QS) (ex : List Nat) (s' : Sys) : Ev → Option QS
  | .queue i =>
    let r := Q.sel i ex.contains 0 x.slots
    if r.2.1 then some { x with s := s', slots := r.1, pexp := x.pexp ++ r.2.2 } else none
  | .inline i =>
    let r := Q.sel i ex.contains 0 x.slots
    if r.2.1 then some { x with s := s', slots := Q.release i (x.pexp ++ r.2.2) r.1, pexp := [] }
    else none
  | .complete i => some { x with s := s', slots := Q.release i x.pexp x.slots, pexp := [] }
  | _ => some { x with s := s' }

def qstep (x : QS) : QEv → Option QS
  | .ev e ex => (step x.s e).bind fun s' => qev x ex s' e
  | .fail i ex =>
    if x.s.pc = .loop ∧ i < x.s.n ∧ x.s.streams i = .free ∧ x.s.th ≠ .expired then
      let r := Q.sel i ex.contains 0 x.slots
      if r.2.1 then none
      else some { x with slots := (QuotaClaim.handleExpired Q.V (x.pexp ++ r.2.2) r.1).1, pexp := [] }
    else none
  | .sig => some { x with slots := Q.sig x.slots }
  | .offers ps =>
    let lp := ps.map QuotaClaim.lift
    if x.drv = true ∧ ps.all Quota.DriverOffer = true ∧ QuotaClaim.into0 x.slots lp = false then
      some { x with slots := (QuotaClaim.updateOffers x.slots lp).1 }
    else none

def QS.run (x : QS) : List QEv → Option QS
  | [] => some x
  | e :: es => (qstep x e).bind fun x' => QS.run x' es

/-- `m` slots besides offer 0 (31 in the C++, `MAX_INFLIGHT_OFFERS`). -/
def QS.init (fix : Bool) (n : Nat) (up : List Nat) (drv : Bool) (m : Nat) : QS :=
  ⟨_root_.DPL.Stop.init fix n up, QuotaClaim.slot0 :: List.replicate m QuotaClaim.unused, [], drv⟩

inductive QReach : QS → Prop
  | init (fix : Bool) (n : Nat) (up : List Nat) (drv : Bool) (m : Nat) : QReach (QS.init fix n up drv m)
  | step {x x' : QS} {e : QEv} : QReach x → qstep x e = some x' → QReach x'

/-! ### F-Stop-EoS needs a second offer -/

/-- `evEos` with one driver offer first: the second select (stream 0, offer 0 held by
stream 1) takes it. -/
def qevEos : List QEv :=
  .offers [Quota.tsOffer 1] :: evEos.map (fun e => .ev e [])

theorem qtEos_drv :
    ((QS.init false 2 [0, 1, 2] true 31).run qevEos).map (·.s.out) =
      some [.data 0, .data 1, .data 2, .eos, .eosData, .eos] := by decide

/-- Without it, offer 0 is held by stream 1 and stream 0's select fails. -/
theorem qtEos_nodrv :
    (QS.init false 2 [0, 1, 2] false 31).run (evEos.map (fun e => .ev e [])) = none := by decide

/-! ### Every run is a run of `Sys` -/

theorem qev_s {x x' : QS} {ex : List Nat} {s' : Sys} {e : Ev} (h : qev x ex s' e = some x') :
    x'.s = s' ∧ x'.drv = x.drv := by
  cases e <;> simp only [qev] at h <;> (try split at h) <;>
    (try simp only [Option.some.injEq, reduceCtorEq] at h) <;> (try subst h) <;> simp_all

theorem qstep_s {x x' : QS} {e : QEv} (h : qstep x e = some x') :
    x'.drv = x.drv ∧ (x'.s = x.s ∨ ∃ e', step x.s e' = some x'.s) := by
  cases e with
  | ev e ex =>
    simp only [qstep] at h
    cases hs : step x.s e with
    | none => simp [hs] at h
    | some s' =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨a, b⟩ := qev_s h
      exact ⟨b, .inr ⟨e, by rw [hs, a]⟩⟩
  | fail i ex =>
    simp only [qstep] at h; split at h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, .inl rfl⟩
    · cases h
  | sig => simp only [qstep, Option.some.injEq] at h; subst h; exact ⟨rfl, .inl rfl⟩
  | offers ps =>
    simp only [qstep] at h; split at h
    · cases h; exact ⟨rfl, .inl rfl⟩
    · cases h

theorem qreach_reach {x : QS} (h : QReach x) : Reach x.s := by
  induction h with
  | init fix n up drv m => exact Reach.init fix n up
  | step _ hs ih =>
    rcases (qstep_s hs).2 with e | ⟨e', h'⟩
    · exact e ▸ ih
    · exact Reach.step ih h'

theorem q_exit_all_free {x : QS} (h : QReach x) (hp : x.s.pc = .exited ∨ x.s.pc = .torn) :
    ∀ i < x.s.n, x.s.streams i = .free := exit_all_free (qreach_reach h) hp

theorem q_stop_outputs {x : QS} (h : QReach x) (hp : x.s.pc = .torn) :
    ∀ t ∈ x.s.relayed, Out.data t ∈ x.s.out ∨ t ∈ x.s.dropped := stop_outputs (qreach_reach h) hp

theorem q_fix_eos_last {x : QS} (h : QReach x) (hf : x.s.fix = true) :
    ∀ xs ys, x.s.out = xs ++ Out.eos :: ys → ys = [] := fix_eos_last (qreach_reach h) hf

/-- After the expiry a step changes `Sys` only by decreasing `measure`: the others
(SIGUSR1, driver offers) touch the evaluator alone; a failed select is not possible. -/
theorem q_dec {x x' : QS} {e : QEv} (hx : x.s.th = .expired) (h : qstep x e = some x') :
    x'.s = x.s ∨ measure x'.s < measure x.s := by
  rcases (qstep_s h).2 with e | ⟨e', h'⟩
  · exact .inl e
  · exact .inr (step_dec hx h')

theorem qprogress (x : QS) (hx : x.s.th = .expired) (hp : x.s.pc ≠ .torn) :
    ∃ e x', qstep x e = some x' := by
  obtain ⟨e, s', h⟩ := progress x.s hx hp
  refine ⟨.ev e [], ?_⟩
  cases e <;> first | (exfalso; simp [step, hx] at h; done) | simp [qstep, qev, h]

/-! ### Without driver offers: one stream, F-Stop-EoS unreachable -/

namespace Q

def Good (o : SOffer) : Prop := o.user = -1 ∧ o.runtime = 0

theorem sel_rest (u : Int) (exp : Nat → Bool) :
    ∀ (l : List SOffer) (i : Nat), (∀ o ∈ l, Good o) →
      (sel u exp i l).1 = l ∧ (sel u exp i l).2.1 = false ∧ ∀ k ∈ (sel u exp i l).2.2, i ≤ k
  | [], i, _ => by simp [sel]
  | o :: os, i, h => by
    have ho := h o (by simp)
    obtain ⟨r1, r2, r3⟩ := sel_rest u exp os (i + 1) (fun o' h' => h o' (by simp [h']))
    unfold Good at ho
    by_cases hv : o.valid = true
    · have e : sel u exp i (o :: os) =
          (o :: (sel u exp (i + 1) os).1, (sel u exp (i + 1) os).2.1, i :: (sel u exp (i + 1) os).2.2) := by
        simp [sel, hv, ho.1, ho.2]
      rw [e]
      refine ⟨by simp [r1], r2, ?_⟩
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact Nat.le_refl _
      · have := r3 k hk; omega
    · have e : sel u exp i (o :: os) = (o :: (sel u exp (i + 1) os).1, (sel u exp (i + 1) os).2) := by
        simp [sel, hv]
      rw [e]
      refine ⟨by simp [r1], r2, fun k hk => by have := r3 k hk; omega⟩

theorem modifyAt_good (c : SOffer) (hc : Good c) :
    ∀ (j : Nat) (l : List SOffer), (∀ o ∈ l, Good o) → ∀ o ∈ Quota.modifyAt (fun _ => c) j l, Good o
  | _, [], _ => by simp [Quota.modifyAt]
  | 0, x :: xs, h => by
    intro o ho; simp only [Quota.modifyAt, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact hc
    · exact h o (by simp [ho])
  | j + 1, x :: xs, h => by
    intro o ho; simp only [Quota.modifyAt, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact h _ (by simp)
    · exact modifyAt_good c hc j xs (fun o' h' => h o' (by simp [h'])) o ho

theorem expireOne_good (o : SOffer) (h : Good o) : Good (QuotaClaim.expireOne V o).1 := by
  unfold Good at h ⊢
  unfold QuotaClaim.expireOne
  split <;> simp [h.2, V, QuotaClaim.Var.current, QuotaClaim.Var.pr16394]

theorem handle_good (o0 : SOffer) :
    ∀ (ks : List Nat) (rest : List SOffer), (∀ k ∈ ks, 1 ≤ k) → (∀ o ∈ rest, Good o) →
      ∃ rest', (QuotaClaim.handleExpired V ks (o0 :: rest)).1 = o0 :: rest' ∧ ∀ o ∈ rest', Good o
  | [], rest, _, h => ⟨rest, by simp [QuotaClaim.handleExpired], h⟩
  | k :: ks, rest, hk, h => by
    have k1 : 1 ≤ k := hk k (by simp)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hks : ∀ k ∈ ks, 1 ≤ k := fun k h' => hk k (by simp [h'])
    simp only [QuotaClaim.handleExpired, List.getElem?_cons_succ]
    cases hr : rest[j]? with
    | none => exact handle_good o0 ks rest hks h
    | some o =>
      have hm : o ∈ rest := List.mem_of_getElem? hr
      simp only [Quota.modifyAt]
      exact handle_good o0 ks _ hks (modifyAt_good _ (expireOne_good o (h o hm)) j rest h)

theorem dispose_rest (u : Int) (hu : u ≠ -1) :
    ∀ (i : Nat) (l : List SOffer), (∀ o ∈ l, Good o) → QuotaClaim.dispose V u i l = l
  | _, [], _ => by simp [QuotaClaim.dispose]
  | i, o :: os, h => by
    have ho := (h o (by simp)).1
    have : o.user ≠ u := by rw [ho]; exact fun e => hu e.symm
    simp only [QuotaClaim.dispose, this, ite_false]
    rw [dispose_rest u hu (i + 1) os (fun o' h' => h o' (by simp [h']))]

theorem dispose_head (u : Int) (hu : u ≠ -1) (o0 : SOffer) (rest : List SOffer) (h : ∀ o ∈ rest, Good o) :
    QuotaClaim.dispose V u 0 (o0 :: rest) = (if o0.user = u then { o0 with user := -1 } else o0) :: rest := by
  by_cases e : o0.user = u
  · simp [QuotaClaim.dispose, e]
  · simp only [QuotaClaim.dispose, e, ite_false]
    rw [dispose_rest u hu 1 rest h]

theorem sigFill_good : ∀ (l : List SOffer), (∀ o ∈ l, Good o) → ∀ o ∈ sigFill l, Good o
  | [], _ => by simp [sigFill]
  | x :: xs, h => by
    intro o ho
    simp only [sigFill] at ho
    split at ho
    · simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact h _ (by simp)
      · exact sigFill_good xs (fun o' h' => h o' (by simp [h'])) o ho
    · simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact ⟨rfl, (h x (by simp)).2⟩
      · exact h o (by simp [ho])

theorem sig_head (o0 : SOffer) (rest : List SOffer) (hv : o0.valid = true) (h : ∀ o ∈ rest, Good o) :
    ∃ rest', sig (o0 :: rest) = o0 :: rest' ∧ ∀ o ∈ rest', Good o := by
  unfold sig
  split
  · exact ⟨rest, rfl, h⟩
  · exact ⟨sigFill rest, by simp [sigFill, hv], sigFill_good rest h⟩

/-- The select on offer 0 first: claimed if free or own, else nothing is enough. -/
theorem sel_head (u : Int) (exp : Nat → Bool) (o0 : SOffer) (rest : List SOffer)
    (hv : o0.valid = true) (hr : o0.runtime = -1) (h : ∀ o ∈ rest, Good o) :
    ((o0.user = -1 ∨ o0.user = u) ∧ sel u exp 0 (o0 :: rest) = ({ o0 with user := u } :: rest, true, [])) ∨
    ((sel u exp 0 (o0 :: rest)).1 = o0 :: rest ∧ (sel u exp 0 (o0 :: rest)).2.1 = false ∧
      ∀ k ∈ (sel u exp 0 (o0 :: rest)).2.2, 1 ≤ k) := by
  obtain ⟨r1, r2, r3⟩ := sel_rest u exp rest 1 h
  by_cases ho : o0.user != -1 && o0.user != u
  · right
    simp only [sel, hv, ho, ite_true]
    exact ⟨by rw [r1], r2, r3⟩
  · left
    have : o0.user = -1 ∨ o0.user = u := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at ho
      by_cases e : o0.user = -1
      · exact .inl e
      · exact .inr (ho e)
    refine ⟨this, ?_⟩
    simp only [sel, hv, Bool.not_eq_true] at ho ⊢
    simp [ho, hr]

end Q

open Q in
/-- Offer 0 heads the slots and is held by the one stream which runs, the others are
free, empty of users and of `runtime` 0; the housekeeping runs with every stream free;
EndOfStreaming only inside the housekeeping's end of stream. -/
structure QInv (x : QS) : Prop where
  drv : x.drv = false
  slots : ∃ o0 rest, x.slots = o0 :: rest ∧ o0.valid = true ∧ o0.runtime = -1 ∧ (∀ o ∈ rest, Good o) ∧
    ∀ i < x.s.n, x.s.streams i ≠ .free → o0.user = i
  pexp : ∀ k ∈ x.pexp, 1 ≤ k
  hk : x.s.pc = .hk1 ∨ x.s.pc = .hk2 ∨ x.s.pc = .drain ∨ x.s.pc = .cb ∨ x.s.pc = .send →
    ∀ i < x.s.n, x.s.streams i = .free
  eos : x.s.ss = .eosing → x.s.pc = .drain ∨ x.s.pc = .cb ∨ x.s.pc = .send

/-- The `Sys` part of `QInv` for the steps which do not touch the quota. -/
theorem pass_ok {s s' : Sys} {e : Ev} {u : Int} (he : ∀ i, e ≠ .queue i ∧ e ≠ .inline i ∧ e ≠ .complete i)
    (h : step s e = some s')
    (hc : ∀ i < s.n, s.streams i ≠ .free → u = i)
    (hk : s.pc = .hk1 ∨ s.pc = .hk2 ∨ s.pc = .drain ∨ s.pc = .cb ∨ s.pc = .send → ∀ i < s.n, s.streams i = .free)
    (hq : s.ss = .eosing → s.pc = .drain ∨ s.pc = .cb ∨ s.pc = .send) :
    (∀ i < s'.n, s'.streams i ≠ .free → u = i) ∧
    (s'.pc = .hk1 ∨ s'.pc = .hk2 ∨ s'.pc = .drain ∨ s'.pc = .cb ∨ s'.pc = .send → ∀ i < s'.n, s'.streams i = .free) ∧
    (s'.ss = .eosing → s'.pc = .drain ∨ s'.pc = .cb ∨ s'.pc = .send) := by
  cases e with
  | queue i => exact absurd rfl (he i).1
  | inline i => exact absurd rfl (he i).2.1
  | complete i => exact absurd rfl (he i).2.2
  | acquire i =>
    simp only [step] at h; split at h
    · rename_i c
      have hnf : ∀ j < s.n, upd s.streams i (Ph.holding s.next) j ≠ .free → s.streams j ≠ .free := by
        intro j _ hj; by_cases e : j = i
        · subst e; simp [c.2.1]
        · rwa [upd_ne _ _ e] at hj
      have hnf' : ∀ j < s.n, upd s.streams i Ph.done j ≠ .free → s.streams j ≠ .free := by
        intro j _ hj; by_cases e : j = i
        · subst e; simp [c.2.1]
        · rwa [upd_ne _ _ e] at hj
      have hpc : ¬(s.pc = .hk1 ∨ s.pc = .hk2 ∨ s.pc = .drain ∨ s.pc = .cb ∨ s.pc = .send) := fun hp => by
        have := hk hp i c.1; simp_all
      split at h
      · cases h
        refine ⟨fun j hj hf => hc j hj (hnf j hj hf), fun hp => absurd hp hpc, fun hs => absurd (hq hs) ?_⟩
        intro hh; exact hpc (by rcases hh with h | h | h <;> simp [h])
      · cases h
        refine ⟨fun j hj hf => hc j hj (hnf' j hj hf), fun hp => absurd hp hpc, fun hs => absurd (hq hs) ?_⟩
        intro hh; exact hpc (by rcases hh with h | h | h <;> simp [h])
    · cases h
  | finish i =>
    simp only [step] at h; split at h
    · rename_i t0 hs
      split at h
      · rename_i hi
        have hnf : ∀ j < s.n, upd s.streams i Ph.done j ≠ .free → s.streams j ≠ .free := by
          intro j _ hj; by_cases e : j = i
          · subst e; simp [hs]
          · rwa [upd_ne _ _ e] at hj
        have hpc : ¬(s.pc = .hk1 ∨ s.pc = .hk2 ∨ s.pc = .drain ∨ s.pc = .cb ∨ s.pc = .send) := fun hp => by
          have := hk hp i hi; simp_all
        have hnq : ¬ s.ss = .eosing := fun hs' => hpc (by rcases hq hs' with h | h | h <;> simp [h])
        split at h
        · rename_i c; exact absurd c.1 hnq
        · cases h
          exact ⟨fun j hj hf => hc j hj (hnf j hj hf), fun hp => absurd hp hpc, fun hs' => absurd hs' hnq⟩
      · cases h
    · cases h
  | relay =>
    simp only [step] at h; split at h
    · split at h
      · rename_i c; cases h; exact ⟨hc, fun hp => by simp_all, fun hs => by simp_all⟩
      · cases h
    · cases h
  | inputEos =>
    simp only [step] at h; split at h
    · cases h; exact ⟨hc, fun hp => by simp_all, fun hs => by simp_all⟩
    · cases h
  | request =>
    simp only [step] at h; split at h
    · cases h; exact ⟨hc, hk, hq⟩
    · cases h
  | expire =>
    simp only [step] at h; split at h
    · cases h; exact ⟨hc, hk, hq⟩
    · cases h
  | hk1 =>
    simp only [step] at h; split at h
    · rename_i c
      have hf := hk (.inl c)
      split at h
      · cases h; exact ⟨hc, fun hp => by simp_all, fun hs => by simp_all⟩
      · split at h
        · split at h
          · cases h; refine ⟨hc, fun _ => hf, fun hs => ?_⟩
            have := hq hs; simp_all
          · cases h; refine ⟨hc, fun _ => hf, fun hs => ?_⟩
            have := hq hs; simp_all
        · cases h
    · cases h
  | hk2 =>
    simp only [step] at h; split at h
    · rename_i c
      have hf := hk (.inr (.inl c))
      split at h
      · cases h; exact ⟨hc, fun _ => hf, fun _ => by simp⟩
      · split at h
        · cases h; exact ⟨hc, fun _ => hf, fun _ => by simp⟩
        · rename_i _ d; cases h; exact ⟨hc, fun hp => by simp_all, fun hs => absurd hs d⟩
    · cases h
  | drain =>
    simp only [step] at h; split at h
    · rename_i c
      have hf := hk (.inr (.inr (.inl c.1)))
      split at h
      · cases h; exact ⟨hc, fun _ => hf, fun _ => by simp [consume, c.1]⟩
      · cases h; exact ⟨hc, fun _ => hf, fun _ => by simp⟩
    · cases h
  | cb =>
    simp only [step] at h; split at h
    · rename_i c
      have hf := hk (.inr (.inr (.inr (.inl c))))
      cases h; exact ⟨hc, fun _ => hf, fun _ => by simp⟩
    · cases h
  | send =>
    simp only [step] at h; split at h
    · cases h; exact ⟨hc, fun hp => by simp at hp, fun hs => by simp at hs⟩
    · cases h
  | exit =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      refine ⟨hc, fun hp => by simp at hp, fun hs => ?_⟩
      have := hq hs; simp_all
    · cases h
  | teardown =>
    simp only [step] at h; split at h
    · rename_i c; cases h
      refine ⟨hc, fun hp => by simp at hp, fun hs => ?_⟩
      have := hq hs; simp_all
    · cases h

open Q in
theorem qinv_init (fix : Bool) (n : Nat) (up : List Nat) (m : Nat) : QInv (QS.init fix n up false m) where
  drv := rfl
  slots := ⟨QuotaClaim.slot0, List.replicate m QuotaClaim.unused, rfl, rfl, rfl,
    fun o ho => by
      rw [List.eq_of_mem_replicate ho]; exact ⟨rfl, rfl⟩,
    fun i _ hf => absurd rfl hf⟩
  pexp := by simp [QS.init]
  hk := fun hp => by simp [QS.init, init] at hp
  eos := fun hs => by simp [QS.init, init] at hs

theorem not_neg_one (i : Nat) : (i : Int) ≠ -1 := by omega

open Q in
theorem qinv_step {x x' : QS} {e : QEv} (hi : QInv x) (h : qstep x e = some x') : QInv x' := by
  obtain ⟨hd, ⟨o0, rest, hsl, hv, hr, hg, hc⟩, hpe, hk, hq⟩ := hi
  cases e with
  | ev e ex =>
    simp only [qstep] at h
    cases hs : step x.s e with
    | none => simp [hs] at h
    | some s' =>
      simp only [hs, Option.bind_some] at h
      cases e with
      | queue i =>
        simp only [step] at hs; split at hs
        · rename_i c; cases hs
          simp only [qev] at h
          split at h
          · rename_i en
            rcases sel_head i ex.contains o0 rest hv hr hg with ⟨hu, hsel⟩ | ⟨_, hf, _⟩
            · rw [hsl, hsel] at h; cases h
              refine ⟨hd, ⟨{ o0 with user := i }, rest, rfl, hv, hr, hg, ?_⟩, ?_, ?_, ?_⟩
              · intro j hj hf
                by_cases e : j = i
                · subst e; rfl
                · simp only [setP, upd_ne _ _ e] at hf
                  have := hc j hj hf
                  rcases hu with hu | hu
                  · rw [hu] at this; exact absurd this.symm (not_neg_one j)
                  · simp only; rw [← hu, this]
              · simpa using hpe
              · intro hp; simp [setP, c.1] at hp
              · intro hs'; have := hq hs'; simp_all [setP]
            · rw [hsl] at en; exact absurd en (by simp [hf])
          · cases h
        · cases hs
      | inline i =>
        simp only [step] at hs; split at hs
        · rename_i c; cases hs
          simp only [qev] at h
          split at h
          · rename_i en
            rcases sel_head i ex.contains o0 rest hv hr hg with ⟨hu, hsel⟩ | ⟨_, hf, _⟩
            · rw [hsl, hsel] at h; cases h
              have allf : ∀ j < x.s.n, x.s.streams j = .free := by
                intro j hj
                by_cases hf : x.s.streams j = .free
                · exact hf
                · have := hc j hj hf
                  rcases hu with hu | hu
                  · rw [hu] at this; exact absurd this.symm (not_neg_one j)
                  · have : j = i := by omega
                    subst this; exact absurd c.2.2.1 hf
              obtain ⟨rest', he, hg'⟩ := handle_good { o0 with user := (i : Int) } (x.pexp ++ []) rest
                (by simpa using hpe) hg
              refine ⟨hd, ⟨{ o0 with user := -1 }, rest', ?_, hv, hr, hg', fun j hj hf => absurd (allf j hj) hf⟩,
                by simp, fun _ => allf, ?_⟩
              · simp only [release, he]
                rw [dispose_head i (not_neg_one i) _ rest' hg']; simp
              · intro hs'; have := hq hs'; simp_all
            · rw [hsl] at en; exact absurd en (by simp [hf])
          · cases h
        · cases hs
      | complete i =>
        simp only [step] at hs; split at hs
        · rename_i c; cases hs
          simp only [qev, Option.some.injEq] at h; subst h
          have hu : o0.user = i := hc i c.2.1 (by simp [c.2.2])
          have allf : ∀ j < x.s.n, upd x.s.streams i .free j = .free := by
            intro j hj
            by_cases e : j = i
            · subst e; simp
            · rw [upd_ne _ _ e]
              by_cases hf : x.s.streams j = .free
              · exact hf
              · have := hc j hj hf; rw [hu] at this; exact absurd (by omega) e
          obtain ⟨rest', he, hg'⟩ := handle_good o0 x.pexp rest hpe hg
          refine ⟨hd, ⟨{ o0 with user := -1 }, rest', ?_, hv, hr, hg', fun j hj hf => absurd (allf j hj) hf⟩,
            by simp, fun _ => allf, ?_⟩
          · simp only [release, hsl, he]
            rw [dispose_head i (not_neg_one i) _ rest' hg']; simp [hu]
          · intro hs'; have := hq hs'; simp_all
        · cases hs
      | _ =>
        simp only [qev, Option.some.injEq] at h; subst h
        obtain ⟨a, b, d⟩ := pass_ok (u := o0.user) (by intro i; simp) hs hc hk hq
        exact ⟨hd, ⟨o0, rest, hsl, hv, hr, hg, by have := step_n hs; simp only at a ⊢; rw [this.1] at a ⊢; exact a⟩,
          hpe, b, d⟩
  | fail i ex =>
    simp only [qstep] at h; split at h
    · split at h
      · cases h
      · rename_i en; cases h
        rcases sel_head i ex.contains o0 rest hv hr hg with ⟨_, hsel⟩ | ⟨h1, _, h3⟩
        · rw [hsl, hsel] at en; simp at en
        · obtain ⟨rest', he, hg'⟩ := handle_good o0 (x.pexp ++ (sel i ex.contains 0 (o0 :: rest)).2.2) rest
            (by intro k hk; simp only [List.mem_append] at hk; rcases hk with hk | hk
                · exact hpe k hk
                · exact h3 k hk) hg
          refine ⟨hd, ⟨o0, rest', ?_, hv, hr, hg', hc⟩, by simp, hk, hq⟩
          simp only [hsl, h1]; exact he
    · cases h
  | sig =>
    simp only [qstep, Option.some.injEq] at h; subst h
    obtain ⟨rest', he, hg'⟩ := sig_head o0 rest hv hg
    exact ⟨hd, ⟨o0, rest', by simp only [hsl, he], hv, hr, hg', hc⟩, hpe, hk, hq⟩
  | offers ps =>
    simp only [qstep] at h; split at h
    · rename_i c; simp [hd] at c
    · cases h

theorem quota_inv {x : QS} (h : QReach x) (hd : x.drv = false) : QInv x := by
  induction h with
  | init fix n up drv m => cases hd; exact qinv_init fix n up m
  | step _ hs ih => exact qinv_step (ih (by rw [← (qstep_s hs).1]; exact hd)) hs

/-- **One stream.** Without driver offers at most one stream runs (queued, dispatching
or with its completion pending): the one which holds offer 0. -/
theorem quota_one_stream {x : QS} (h : QReach x) (hd : x.drv = false) :
    ∀ i < x.s.n, ∀ j < x.s.n, x.s.streams i ≠ .free → x.s.streams j ≠ .free → i = j := by
  obtain ⟨_, ⟨o0, _, _, _, _, _, hc⟩, _, _, _⟩ := quota_inv h hd
  intro i hi j hj fi fj
  have := (hc i hi fi).symm.trans (hc j hj fj)
  omega

/-- **The housekeeping runs alone.** Without driver offers no stream runs while the loop
is in `doHousekeeping` (inline or in a completion). -/
theorem quota_hk_alone {x : QS} (h : QReach x) (hd : x.drv = false)
    (hp : x.s.pc = .hk1 ∨ x.s.pc = .hk2 ∨ x.s.pc = .drain ∨ x.s.pc = .cb ∨ x.s.pc = .send) :
    ∀ i < x.s.n, x.s.streams i = .free := (quota_inv h hd).hk hp

theorem quota_fixInv {x : QS} (h : QReach x) (hd : x.drv = false) : FixInv x.s := by
  induction h with
  | init fix n up drv m => exact fixInv_init fix n up
  | @step x0 x1 e0 hr hs ih =>
    have hd0 : x0.drv = false := by rw [← (qstep_s hs).1]; exact hd
    have qi := quota_inv hr hd0
    rcases (qstep_s hs).2 with e | ⟨e', h'⟩
    · rw [e]; exact ih hd0
    · refine fixInv_step (.inr fun i hi hh hs' => ?_) (ih hd0) h'
      have := qi.hk (by rcases qi.eos hs' with h | h | h <;> simp [h]) i hi
      simp [this, isHolding] at hh

/-- **F-Stop-EoS is unreachable at dev without driver offers.** Without the fix, for
every interleaving and number of streams, the end of stream is the last thing sent, once:
the only stream which runs holds offer 0 until its completion, so no pool dispatch ends
in the housekeeping's end of stream. -/
theorem quota_eos_last {x : QS} (h : QReach x) (hd : x.drv = false) :
    ∀ xs ys, x.s.out = xs ++ Out.eos :: ys → ys = [] := by
  intro xs ys ho
  have he : Out.eos ∈ x.s.out := by rw [ho]; simp
  obtain ⟨-, -, -, -, zs, hz, hn⟩ := (quota_fixInv h hd).eos he
  rw [ho] at hz
  rcases List.eq_nil_or_concat ys with rfl | ⟨L, b, rfl⟩
  · rfl
  · exfalso
    have : (xs ++ Out.eos :: L) ++ [b] = zs ++ [Out.eos] := by simpa using hz
    have := (List.append_inj' this rfl).1
    exact hn (this ▸ by simp)

theorem qrun_reach {x x' : QS} (h : QReach x) : ∀ {es : List QEv}, x.run es = some x' → QReach x' := by
  intro es
  induction es generalizing x with
  | nil => intro h'; simp [QS.run] at h'; exact h' ▸ h
  | cons e es ih =>
    intro h'
    simp only [QS.run] at h'
    cases hs : qstep x e with
    | none => simp [hs] at h'
    | some x1 => simp only [hs, Option.bind_some] at h'; exact ih (QReach.step h hs) h'

/-- **With a second offer F-Stop-EoS is back** (at dev, without the fix): a device which
receives one offer besides offer 0 reaches `tEos_dev`'s output. -/
theorem drv_eos_not_last :
    ∃ x, QReach x ∧ x.drv = true ∧ x.s.fix = false ∧ ∃ xs ys, x.s.out = xs ++ Out.eos :: ys ∧ ys ≠ [] := by
  cases h : (QS.init false 2 [0, 1, 2] true 31).run qevEos with
  | none => have := qtEos_drv; rw [h] at this; cases this
  | some x =>
    have ho : x.s.out = [.data 0, .data 1, .data 2, .eos, .eosData, .eos] := by
      have := qtEos_drv; rw [h] at this; simpa using this
    have hr := qrun_reach (QReach.init false 2 [0, 1, 2] true 31) h
    have hd : x.drv = true := by
      have : ((QS.init false 2 [0, 1, 2] true 31).run qevEos).map (·.drv) = some true := by decide
      rw [h] at this; simpa using this
    have hf : x.s.fix = false := by
      have : ((QS.init false 2 [0, 1, 2] true 31).run qevEos).map (·.s.fix) = some false := by decide
      rw [h] at this; simpa using this
    exact ⟨x, hr, hd, hf, [.data 0, .data 1, .data 2], [.eosData, .eos], by rw [ho]; rfl, by simp⟩

end DPL.Stop
