import DplLean.Basic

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

theorem fixInv_init (n : Nat) (up : List Nat) : FixInv (init true n up) :=
  ⟨by simp [init], by simp [init], by simp [init], by simp [init], by simp [init]⟩

theorem fixInv_step {s s' : Sys} {e : Ev} (hf : s.fix = true) (hi : FixInv s) (h : step s e = some s') :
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
      · split at h
        · rename_i c; simp [hf] at c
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
  | init fix n up => cases hf; exact fixInv_init n up
  | step hr hs ih =>
    have := (step_n hs).2
    exact fixInv_step (by rw [← this]; exact hf) (ih (by rw [← this]; exact hf)) hs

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

end DPL.Stop
