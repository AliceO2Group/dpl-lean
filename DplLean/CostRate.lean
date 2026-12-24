/-!
# What bounds the message rate of a producer → consumer DPL workflow

**Where this is.** The code: MT PR 3, O2 #16376 (merged as 828b3dec855a..97ae25d428d9), line numbers of
6885e60a93ae (its 10th commit on the PR branch, merged as 38ca3b1fb042, where DataProcessingDevice.cxx from :2001 on is one line further down; at its head 97ae25d428d9 the CommonServices.cxx lines from :680
on are 2 further down, the other files cited are the same). The
measurements: on the local drafts (tip a97fe427eff4 on 3504e7a8dbca, `~/src/O2@prrebase` /
`~/src/O2@msgrate`, the same patches and the same `DataProcessingDevice.cxx`; unchanged in
`O2@prrebase` 98b82514ee4c); FairMQ `~/src/sw/SOURCES/FairMQ/none/0`, boost 1.90.0
(`~/src/sw/SOURCES/boost/v1.90.0-alice1/0`). The workflow is rescost's
`o2-testworkflows-rescost-rate`: a source `rate-producer` with no inputs (one `Enumeration`
route) making `P` parts of 16 B per timeslice, and `rate-consumer` taking them; shared memory
(`ipc://...,transport=shmem`, ChannelSpecHelpers.cxx:156-166, chosen when both devices are on
the same host, DeviceSpecHelpers.cxx:1317-1335).

**Status.** The model takes the stage costs as **parameters**. `Measured` fills them with the
stage timers of O2@msgrate dccee1e45820 "TEMP msgrate" (wall time per timeslice in each stage,
`~/src/data/msgrate-20261216/stages.txt`, run `shm-p1-b`), the `sample` profiles
(`samples/prof-shm-p1-*.txt`) and a micro-benchmark of the non-blocking system calls
(`micro/sysnb.c`). What the measurements changed:
* **not stop-and-wait**: about 60 timeslices are in flight (send-to-callback latency 4 ms at
  15 kHz). The producer spends 63 % of its wall time blocked in `zmq_msg_send` (the oldest-possible
  send, its pipe full: `--fairmq-send-buffer-size` is 4), so it waits for the consumer. The
  free pipeline (`pE`) holds, and the **consumer's wall time per timeslice** binds (`consumer_binds`);
* **the shared-memory lock is not it**: `--no-IPC` (zeromq over tcp, no managed segment) runs at the
  same 15.1 kHz as shared memory (14.7–15.4);
* the consumer is busy all the time but on the CPU only 0.44 of it: on this Mac (Darwin 27.2,
  M1 Max) a non-blocking `kevent` (timeout 0) takes 12–13 µs of wall time for 1.3 µs of CPU and
  `poll` (timeout 0) 7.6–9.4 µs for 1.7 µs, while a spin loop gets a full core and `getppid`
  takes 0.11 µs. The consumer makes two passes per timeslice, each with one `uv_run(UV_RUN_NOWAIT)`
  (`kevent`) and one `ZMQ_EVENTS` (`poll`), so about 54 µs of its 67 µs are those calls.
  (The `Sanity` section below was written before the measurements. It is kept as written, and
  the measurements refute its stop-and-wait reading.)

## The path, stage by stage (what each parameter stands for)

Producer, one `Run()` iteration per timeslice:

* `pLoop` — the body of `Run()` before and around `uv_run` (DataProcessingDevice.cxx:1278-1381):
  `DriverClient::flushPending` (:1295), `updateStateTransition` (:1316), `prunePending` and the
  pool-only drop / announce (:1349-1352, no-ops at pool 0, :238-268), the `AsyncQueue` run
  (:1355), `uv_run` (:1361) — `UV_RUN_NOWAIT` because the last iteration was active
  (`shouldNotWait`, :1301-1303: a source has no `activeSignals`, its `Enumeration` route is
  `enumDrivenConfigurator`, DeviceSpecHelpers.cxx:1109-1114), still one `kevent` — `doPrepare`
  (:1570-1743, no input channel to read), stream choice and `selectOffer` (:1400-1437; the
  producer is a `trivialTask`, ResourcePolicy.cxx:19-25, so never rate limited);
* `pHouse` — `run_completion` (:271-315): quota `consume`/`handleExpired`/`dispose`, then
  `doHousekeeping` (:1766-1886): `preDanglingCallbacks` / `postDanglingCallbacks`
  (`sendRelayerMetrics`, `flushStates`, CommonServices.cxx:1310-1315, :1345-1350);
* `pCreate` — `processDanglingInputs` (DataRelayer.cxx:132-269) running the enumeration
  creator (LifetimeHelpers.cxx:72-117: scans the slots, associates the timeslice) and its
  expiration handler (a header and a payload message);
* `pDispatch` — `tryDispatchComputation` (:2318-2782) for one action: `getReadyToProcess`,
  `getInputSpan`, the pre-processing callbacks (called at :2603-2604 *and* :2667-2669),
  stats (:2509-2552), finalise / post-processing / post-dispatching / post-forwarding
  callbacks, without the sends;
* `pPart` per part — the user's `make<char>` (DataAllocator.cxx:84-170: `headerMessageFromOutput`
  :108, a header and a payload `CreateMessage` in the managed segment, FairMQ
  shmem/Manager.h:673-727);
* `pAnnounce` — the source's oldest-possible announcement after every timeslice: the
  decongestion `postForwarding` (CommonServices.cxx:685-747) builds a `DomainInfoHeader`
  message (DataProcessingHelpers.cxx:157-177) for every output channel (:733, :209-217);
* `pSend` per message — `drainOutbound` (DataProcessingHelpers.cxx:120-155) → the channel's
  sending policy → `shmem::Socket::Send` (FairMQ shmem/Socket.h:204-262: one `zmq_msg_send`
  of the meta headers). Per timeslice there are `msgs` = 2 messages on the channel: the data
  multipart and the oldest-possible one.

Consumer, one `Run()` iteration per **message**: `doPrepare` receives one multipart per
channel per iteration (DataProcessingDevice.cxx:1705-1727: one `Receive`, `handleData`,
`break`), then `ZMQ_EVENTS` (:1732) decides whether the next `uv_run` waits.

* `cLoop` — the same `Run()` body as `pLoop`, `uv_run` included, and `cHouse` the same
  housekeeping as `pHouse` (every iteration ends in `run_completion`, :1503-1504);
* `cRecv` per message — `shmem::Socket::Receive` (Socket.h:264-320: one `zmq_msg_recv`, one
  `shmem::Message` per part) and `handleData` (:1958-2267: header walk, `relay` or the
  `DomainInfo` update, :2205-2238);
* `cDispatch` — `tryDispatchComputation` for the consumer's action; `cPart` per part — the
  input record's views and, when the slot is released, the shared-memory `Deallocate` of the
  part's two messages (Manager.h:729-745).

Between them:

* `d` — the forward latency: from the producer's `zmq_msg_send` to the consumer's loop taking
  the message: libzmq's I/O threads on both sides, and, when the consumer sleeps in
  `uv_run(UV_RUN_ONCE)`, its wake-up on the socket's `ZMQ_FD` (`on_socket_polled`, :334-368);
* `b` — the backward coupling: the time from the consumer finishing timeslice `i` to the
  producer being able to start timeslice `i + k`, if the producer has to wait for it at all
  (`k` is the window). **No such window is written in DPL** for this workflow: the producer is
  a `trivialTask` (no timeslice offers), the channels buffer 1000 messages
  (ChannelSpec.h:53-54, :72-73). What can still couple them is shared: on macOS boost uses its
  spin mutex for the managed segment (`BOOST_INTERPROCESS_BUGGY_POSIX_PROCESS_SHARED` for
  `__APPLE__`, interprocess/detail/workaround.hpp; `spin_mutex`, sync/interprocess_mutex.hpp:35-52;
  its waits yield and then sleep a tick, sync/spin/wait.hpp:120-150), taken by the producer's
  allocations and the consumer's deallocations (`Lock`).

## What is proved

1. `Pipe`: any schedule obeying the producer's, the link's and the consumer's precedence.
   `finish_ge_prod`, `finish_ge_cons`, `throughput_cpu`: the `n`-th timeslice is consumed no
   earlier than `n · max sP sC` — the CPU bound, `1 / max sP sC`.
2. `Win`: with a window `k` and backward coupling `b`, `finish_window`:
   `E (j·k) ≥ (j+1)·R − b` with the cycle `R = sP + d + sC + b`, so the rate is at most
   `k / R`; at `k = 1` this is stop-and-wait.
3. Both bounds are reached. `swE` (stop-and-wait, ASAP) satisfies `Win` with `k = 1` and
   finishes timeslice `i` at exactly `(i+1)·(sP+d+sC) + i·b` (`sw_closed`). `pE` (the free
   pipeline, ASAP) satisfies `Pipe` and finishes by `sP + d + sC + i·max sP sC` (`pE_le`):
   with enough buffering the forward latency `d` is paid once, not per timeslice
   (`pipe_d_once`).
4. `Lock`: a critical section held `lP` by the producer and `lC` by the consumer per timeslice
   on one shared lock bounds the rate by `1 / (lP + lC)` (`lock_bound`), whatever the window.
5. Per-timeslice costs from the stages (`Stages.sP`, `Stages.sC`) and the candidate fixes:
   * `fix_drain` — receive until the socket is empty (one iteration per timeslice instead of
     `msgs`): the consumer saves `(msgs − 1) · (cLoop + cHouse)`;
   * `fix_announce` — no separate oldest-possible message per timeslice from a source (`msgs`
     2 → 1; e.g. carry it in the data, or announce only when it is not implied): the producer
     saves `pAnnounce + pSend`, the consumer `cRecv` and, without the drain, one iteration;
   * `fix_preproc` — call the pre-processing callbacks once (`pDispatch`, `cDispatch` lose the
     duplicate share `dup`);
   * `fix_decouple` — whatever couples the two (`b`, `k = 1`) removed: the period goes from
     `R = sP + d + sC + b` to `max sP sC` (`decouple_gain`: at least `R − max sP sC`).
6. `Sanity`: with rescost's numbers.
   * At 15.8 kHz the period is 63 291 ns, more than twice the producer's whole CPU per
     timeslice (≤ 31 000 ns, all threads): a free pipeline with that CPU and any `d` up to the
     period would finish faster than measured (`free_pipe_faster`). So the 16 kHz is **not a
     CPU throughput limit**: each timeslice waits on the critical path.
   * Stop-and-wait fits: with `sP` = 29 300–31 000 the producer's busy share `sP / R` is
     0.46–0.49, inside the measured 0.45–0.5 (`sw_cores`); `d + b` is what is left of `R`
     once both CPUs are subtracted.
   * At 10 parts (13.2 kHz, 75 758 ns) the stop-and-wait model predicts the period growth
     from the per-part CPU of both sides (rescost: +6 030 ns producer, +8 450 ns consumer per
     timeslice for 9 more parts): 14 480 ns against 12 467 measured (16 % over), the free
     pipeline 8 450 (32 % under) (`parts_fit`). Both use process CPU (all threads, not only the
     loop), so this ranks the models, it does not fix the parameters.

**Left out.** Why a non-blocking `kevent` / `poll` leaves the CPU for about 10 µs on this Mac
(it is not CPU contention: a spin loop gets a full core); Linux was not measured. Also left out: the
distribution of costs (everything is a constant per timeslice), the pool (`DPL_THREADPOOL_SIZE`
> 0 moves the consumer's dispatch to a pool thread; rescost sees the same rate at pool 4),
the end of stream, the driver.
-/

namespace DPL.CostRate

/-! ## Schedules -/

/-- Any schedule of a producer and a consumer with costs `sP`, `sC` per timeslice and forward
latency `d`: `S i` / `F i` producer start / finish of timeslice `i`, `C i` / `E i` the
consumer's. Each side does one timeslice at a time; the consumer starts `i` no earlier than `d`
after the producer finished it. -/
structure Pipe (sP sC d : Nat) where
  S : Nat → Nat
  F : Nat → Nat
  C : Nat → Nat
  E : Nat → Nat
  hF : ∀ i, S i + sP ≤ F i
  hP : ∀ i, F i ≤ S (i + 1)
  hA : ∀ i, F i + d ≤ C i
  hQ : ∀ i, E i ≤ C (i + 1)
  hE : ∀ i, C i + sC ≤ E i

/-- A pipeline with a window: the producer starts `i + k` no earlier than `b` after the
consumer finished `i`. -/
structure Win (sP sC d b k : Nat) extends Pipe sP sC d where
  hW : ∀ i, E i + b ≤ S (i + k)

section Sched

variable {sP sC d b k : Nat}

theorem Pipe.prod_ge (p : Pipe sP sC d) : ∀ i, (i + 1) * sP ≤ p.F i
  | 0 => by have := p.hF 0; omega
  | i + 1 => by
    have h1 := p.prod_ge i; have h2 := p.hP i; have h3 := p.hF (i + 1)
    rw [Nat.succ_mul]; omega

theorem Pipe.cons_ge (p : Pipe sP sC d) : ∀ i, sP + d + (i + 1) * sC ≤ p.E i
  | 0 => by have := p.prod_ge 0; have := p.hA 0; have := p.hE 0; omega
  | i + 1 => by
    have h1 := p.cons_ge i; have h2 := p.hQ i; have h3 := p.hE (i + 1)
    rw [Nat.succ_mul]; omega

/-- The `i`-th timeslice is consumed no earlier than the producer made `i + 1` of them, plus
the latency and one consumer step. -/
theorem finish_ge_prod (p : Pipe sP sC d) (i : Nat) : (i + 1) * sP + d + sC ≤ p.E i := by
  have := p.prod_ge i; have := p.hA i; have := p.hE i; omega

theorem finish_ge_cons (p : Pipe sP sC d) (i : Nat) : sP + d + (i + 1) * sC ≤ p.E i :=
  p.cons_ge i

/-- **The CPU bound.** Whatever the schedule, `n` timeslices take at least `n · max sP sC`. -/
theorem throughput_cpu (p : Pipe sP sC d) (i : Nat) : (i + 1) * max sP sC ≤ p.E i := by
  have h1 := finish_ge_prod p i; have h2 := finish_ge_cons p i
  rcases Nat.le_total sP sC with h | h
  · rw [Nat.max_eq_right h]; omega
  · rw [Nat.max_eq_left h]; omega

/-- One window step: `k` timeslices later the consumer has finished at least a whole cycle
`sP + d + sC + b` later. -/
theorem Win.step (w : Win sP sC d b k) (i : Nat) : w.E i + (sP + d + sC + b) ≤ w.E (i + k) := by
  have := w.hW i; have := w.hF (i + k); have := w.hA (i + k); have := w.hE (i + k); omega

/-- **The window bound.** `E (j·k) + b ≥ (j + 1) · R`, `R = sP + d + sC + b`: at most `k`
timeslices per cycle `R`. -/
theorem finish_window (w : Win sP sC d b k) : ∀ j, (j + 1) * (sP + d + sC + b) ≤ w.E (j * k) + b
  | 0 => by
    have := finish_ge_prod w.toPipe 0; simp; omega
  | j + 1 => by
    have h1 := finish_window w j
    have h2 := w.step (j * k)
    rw [show (j + 1) * k = j * k + k by rw [Nat.succ_mul]]
    rw [Nat.succ_mul]; omega

/-! ## Both bounds are reached -/

/-- Stop-and-wait, as soon as possible: the consumer's finish times. -/
def swE (sP sC d b : Nat) : Nat → Nat
  | 0 => sP + d + sC
  | i + 1 => swE sP sC d b i + b + sP + d + sC

def swS (sP sC d b : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => swE sP sC d b i + b

/-- Stop-and-wait obeys the window constraint with `k = 1`. -/
def swWin (sP sC d b : Nat) : Win sP sC d b 1 where
  S := swS sP sC d b
  F i := swS sP sC d b i + sP
  C i := swS sP sC d b i + sP + d
  E := swE sP sC d b
  hF _ := Nat.le_refl _
  hP i := by cases i <;> simp [swS, swE] <;> omega
  hA _ := Nat.le_refl _
  hQ i := by cases i <;> simp [swS, swE] <;> omega
  hE i := by cases i <;> simp [swS, swE] <;> omega
  hW i := by cases i <;> simp [swS, swE]

/-- **Stop-and-wait, exactly**: `(i + 1)·(sP + d + sC) + i·b`, i.e. one timeslice per cycle. -/
theorem sw_closed (i : Nat) : swE sP sC d b i = (i + 1) * (sP + d + sC) + i * b := by
  induction i with
  | zero => simp [swE]
  | succ i ih => simp only [swE, ih, Nat.succ_mul]; omega

/-- The free pipeline, as soon as possible: the producer never waits. -/
def pE (sP sC d : Nat) : Nat → Nat
  | 0 => sP + d + sC
  | i + 1 => max ((i + 2) * sP + d) (pE sP sC d i) + sC

def pipeASAP (sP sC d : Nat) : Pipe sP sC d where
  S i := i * sP
  F i := (i + 1) * sP
  C i := pE sP sC d i - sC
  E := pE sP sC d
  hF i := by rw [Nat.succ_mul]; omega
  hP i := Nat.le_refl _
  hA i := by
    cases i with
    | zero => simp [pE]
    | succ n =>
      have e : (n + 1 + 1) * sP = (n + 2) * sP := rfl
      simp only [pE]; rw [e]; omega
  hQ i := by simp [pE]; omega
  hE i := by cases i <;> simp [pE] <;> omega

/-- **The free pipeline reaches the CPU bound**: `d` and the first producer step are paid once. -/
theorem pE_le : ∀ i, pE sP sC d i ≤ sP + d + sC + i * max sP sC
  | 0 => by simp [pE]
  | i + 1 => by
    have ih := pE_le i
    have hm1 : sP ≤ max sP sC := Nat.le_max_left _ _
    have hm2 : sC ≤ max sP sC := Nat.le_max_right _ _
    have hmul : i * sP ≤ i * max sP sC := Nat.mul_le_mul_left _ hm1
    have e1 : (i + 2) * sP = i * sP + 2 * sP := Nat.add_mul _ _ _
    have e2 : (i + 1) * max sP sC = i * max sP sC + max sP sC := Nat.succ_mul _ _
    simp only [pE]; rw [e1, e2]; omega

/-- With buffering the forward latency is paid once: over `n` timeslices it adds `d`, not
`n · d`. -/
theorem pipe_d_once (i : Nat) : pE sP sC d i ≤ d + (i + 1) * (max sP sC) + max sP sC := by
  have := @pE_le sP sC d i
  have hm1 : sP ≤ max sP sC := Nat.le_max_left _ _
  have hm2 : sC ≤ max sP sC := Nat.le_max_right _ _
  rw [Nat.succ_mul]; omega

/-! ## One shared lock -/

/-- Each timeslice holds one lock `lP` in the producer and `lC` in the consumer, in intervals
that do not overlap: `pIn i`, `cIn i` the times they take it. Then `n` timeslices need
`n · (lP + lC)` of lock time, which is a lower bound on the time to do them. -/
structure Lock (lP lC : Nat) where
  pIn : Nat → Nat
  cIn : Nat → Nat
  /-- The lock's holds in order: producer `i`, consumer `i`, producer `i + 1`, ... is one valid
  order; any order gives the same total, this one is enough for a lower bound. -/
  hPC : ∀ i, pIn i + lP ≤ cIn i
  hCP : ∀ i, cIn i + lC ≤ pIn (i + 1)

theorem lock_ge {lP lC : Nat} (l : Lock lP lC) : ∀ i, l.pIn 0 + i * (lP + lC) ≤ l.pIn i
  | 0 => by simp
  | i + 1 => by
    have := lock_ge l i; have := l.hPC i; have := l.hCP i
    rw [Nat.succ_mul]; omega

/-- **The lock bound**: `n` timeslices take at least `n · (lP + lC)`, a rate of at most
`1 / (lP + lC)` whatever the window. -/
theorem lock_bound {lP lC : Nat} (l : Lock lP lC) (n : Nat) : n * (lP + lC) ≤ l.pIn n - l.pIn 0 := by
  have := lock_ge l n; omega

end Sched

/-! ## Costs per timeslice from the stages, and the fixes -/

/-- The stage costs (ns, parameters). See the module doc for what each one is. -/
structure Stages where
  pLoop : Nat
  pHouse : Nat
  pCreate : Nat
  pDispatch : Nat
  pPart : Nat
  pAnnounce : Nat
  pSend : Nat
  cLoop : Nat
  cHouse : Nat
  cRecv : Nat
  cDispatch : Nat
  cPart : Nat
  /-- Messages on the channel per timeslice: the data, and the oldest-possible announcement. -/
  msgs : Nat := 2
  /-- Whether the consumer receives every pending message in one iteration. -/
  drain : Bool := false
  /-- Whether the source announces its oldest possible output in a message of its own. -/
  announce : Bool := true

/-- Consumer loop iterations per timeslice: one per message (DataProcessingDevice.cxx:1705-1727),
or one if it drains the socket. -/
def Stages.iters (s : Stages) : Nat := if s.drain then 1 else s.msgs

def Stages.sP (s : Stages) (parts : Nat) : Nat :=
  s.pLoop + s.pHouse + s.pCreate + s.pDispatch + parts * s.pPart
    + (if s.announce then s.pAnnounce else 0) + s.msgs * s.pSend

def Stages.sC (s : Stages) (parts : Nat) : Nat :=
  s.iters * (s.cLoop + s.cHouse) + s.msgs * s.cRecv + s.cDispatch + parts * s.cPart

/-- The code at #16376 (38ca3b1fb042; measured as a97fe427eff4): two messages, one received per
iteration, a separate announcement. -/
def Stages.atTip (s : Stages) : Prop := s.msgs = 2 ∧ s.drain = false ∧ s.announce = true

theorem tip_iters (s : Stages) (h : s.atTip) : s.iters = 2 := by
  obtain ⟨h1, h2, _⟩ := h; simp [Stages.iters, h1, h2]

/-- **Fix: drain the socket.** -/
def Stages.withDrain (s : Stages) : Stages := { s with drain := true }

theorem fix_drain (s : Stages) (parts : Nat) (h : s.drain = false) (hm : 1 ≤ s.msgs) :
    s.withDrain.sC parts + (s.msgs - 1) * (s.cLoop + s.cHouse) = s.sC parts ∧
      s.withDrain.sP parts = s.sP parts := by
  refine ⟨?_, rfl⟩
  simp only [Stages.sC, Stages.iters, Stages.withDrain, h]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have : s.msgs * (s.cLoop + s.cHouse) = 1 * (s.cLoop + s.cHouse) + (s.msgs - 1) * (s.cLoop + s.cHouse) := by
    rw [← Nat.add_mul]; congr 1; omega
  rw [this]; omega

/-- **Fix: no separate announcement per timeslice from a source.** -/
def Stages.withoutAnnounce (s : Stages) : Stages := { s with msgs := 1, announce := false }

theorem fix_announce (s : Stages) (parts : Nat) (h : s.atTip) :
    s.withoutAnnounce.sP parts + s.pAnnounce + s.pSend = s.sP parts ∧
      s.withoutAnnounce.sC parts + s.cRecv + (s.cLoop + s.cHouse) = s.sC parts := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor
  · simp only [Stages.sP, Stages.withoutAnnounce, h1, h3]; simp; omega
  · simp only [Stages.sC, Stages.iters, Stages.withoutAnnounce, h1, h2]; simp; omega

/-- Both: one message and one iteration per timeslice. -/
theorem fix_both (s : Stages) (parts : Nat) (h : s.atTip) :
    s.withoutAnnounce.withDrain.sC parts + s.cRecv + (s.cLoop + s.cHouse) = s.sC parts := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Stages.sC, Stages.iters, Stages.withoutAnnounce, Stages.withDrain, h1, h2]; simp; omega

/-- **Fix: the pre-processing callbacks once.** `dup` is the part of each dispatch spent in the
duplicate calls (:2603-2604 repeated at :2667-2669). -/
def Stages.withoutDup (s : Stages) (dupP dupC : Nat) : Stages :=
  { s with pDispatch := s.pDispatch - dupP, cDispatch := s.cDispatch - dupC }

theorem fix_preproc (s : Stages) (parts dupP dupC : Nat) (hp : dupP ≤ s.pDispatch) (hc : dupC ≤ s.cDispatch) :
    (s.withoutDup dupP dupC).sP parts + dupP = s.sP parts ∧
      (s.withoutDup dupP dupC).sC parts + dupC = s.sC parts := by
  cases s with
  | mk pL pH pC pD pPa pA pS cL cH cR cD cP m dr an =>
    cases dr <;> cases an <;> simp [Stages.sP, Stages.sC, Stages.iters, Stages.withoutDup] at * <;> omega

/-- **Fix: decouple.** From stop-and-wait to the free pipeline, per timeslice in the long run:
from `R = sP + d + sC + b` down to `max sP sC`. -/
theorem decouple_gain (sP sC d b : Nat) : max sP sC + d + min sP sC + b = sP + d + sC + b := by
  simp only [Nat.max_def, Nat.min_def]; split <;> omega

/-- Every fix above lowers both costs or leaves them: monotone, so they compose. -/
theorem fixes_monotone (s : Stages) (parts : Nat) (h : s.atTip) :
    s.withoutAnnounce.withDrain.sP parts ≤ s.sP parts ∧ s.withoutAnnounce.withDrain.sC parts ≤ s.sC parts := by
  have h1 := (fix_announce s parts h).1
  have h2 := fix_both s parts h
  exact ⟨by simp only [Stages.withDrain] at *; simp only [Stages.sP] at h1 ⊢; omega, by omega⟩

/-! ## Sanity check against rescost's end-to-end numbers (ns) -/

namespace Sanity

/-- 15.8 kHz flat out at 1 part. -/
def R1 : Nat := 63291
/-- 13.2 kHz at 10 parts. -/
def R10 : Nat := 75758

/-- The free pipeline with the producer's whole CPU (≤ 31 000 ns, all threads, so above its
loop's busy time), a consumer no more expensive and any forward latency up to a period would
finish every timeslice from the third on faster than measured: the measured rate is not the CPU
bound. -/
theorem free_pipe_faster (sP sC d : Nat) (hP : sP ≤ 31000) (hC : sC ≤ 31000) (hd : d ≤ R1) (i : Nat) (hi : 2 ≤ i) :
    pE sP sC d i < (i + 1) * R1 := by
  have h := @pE_le sP sC d i
  have hm : max sP sC ≤ 31000 := Nat.max_le.mpr ⟨hP, hC⟩
  have : i * max sP sC ≤ i * 31000 := Nat.mul_le_mul_left _ hm
  simp only [R1] at *; omega

/-- Stop-and-wait with the measured cycle puts the producer's busy share `sP / R` inside the
measured 0.45–0.5 for any `sP` in rescost's 29 300–31 000. -/
theorem sw_cores (sP : Nat) (h1 : 29300 ≤ sP) (h2 : sP ≤ 31000) : 45 * R1 ≤ 100 * sP ∧ 100 * sP ≤ 50 * R1 := by
  simp only [R1]; omega

/-- What is left of the cycle for `d + b` with rescost's 1-part CPU (producer 29 292,
consumer 26 405 ns per timeslice): 7 594 ns. -/
theorem sw_slack : R1 - (29292 + 26405) = 7594 := by decide

/-- 10 parts: the measured period grows by 12 467 ns; stop-and-wait predicts the growth of both
CPUs, 6 023 + 8 453 = 14 476 (16 % over); the free pipeline the growth of the larger, the
consumer's, 8 453 (32 % under). -/
theorem parts_fit :
    R10 - R1 = 12467 ∧ (35315 - 29292) + (34858 - 26405) = 14476 ∧ 34858 - 26405 = 8453 ∧
      14476 - 12467 < 12467 - 8453 := by decide

end Sanity

/-! ## Measured (ns of wall time per timeslice, run `shm-p1-b`, 1 part, pool 0) -/

namespace Measured

/-- The consumer's wall time per timeslice, by pass: `passes` loop iterations, each with one
`uv_run(UV_RUN_NOWAIT)` (`tK`: the instrumented `uv` timer, 27 311 / 2), one `ZMQ_EVENTS`
(`tE`: `prepare` − `recv` − `handle`, (31 819 − 2 603 − 2 368) / 2; the profile puts 1 551 of
doPrepare's 1 571 own samples in `getsockopt(ZMQ_EVENTS)` → `signaler_t::wait` → `poll`), the
completion (`tC`, 1 562 / 2) and the rest of the loop (`tL`: flush + pre + preLoop, 777 / 2);
per message `tM` (recv + handle, 4 971 / 2); once the dispatch `tD` (`runcb`, 5 449). -/
structure Cons where
  passes : Nat
  msgs : Nat
  tK : Nat
  tE : Nat
  tC : Nat
  tL : Nat
  tM : Nat
  tD : Nat

def Cons.wall (c : Cons) : Nat := c.passes * (c.tK + c.tE + c.tC + c.tL) + c.msgs * c.tM + c.tD

def tip : Cons := { passes := 2, msgs := 2, tK := 13656, tE := 13424, tC := 781, tL := 389, tM := 2486, tD := 5449 }

/-- The model's consumer total, 1.2 % under the measured `iter` timer of 67 756 ns per timeslice
(the rest is not attributed to a stage). -/
theorem tip_wall : tip.wall = 66921 := by decide

/-- The producer's wall time per timeslice when not blocked in a send: its `uv_run` (13 757) and
the rest of its loop, which the profile puts at 37 % of its 74 µs period minus the `kevent`
(an estimate: the send blocking cannot be timed apart from the send). -/
def prodUnblocked : Nat := 27600
def prodKevent : Nat := 13757

/-- **The consumer binds**: its wall time per timeslice is above the producer's, so in the free
pipeline the period is the consumer's, 66.9 µs, i.e. 14.9 kHz (measured 14.7–15.4 kHz). -/
theorem consumer_binds : prodUnblocked < tip.wall ∧ max prodUnblocked tip.wall = tip.wall ∧
    tip.wall * 14900 ≤ 1000000000 ∧ 1000000000 < tip.wall * 15000 := by decide

/-- The candidate fixes, as changes of the consumer's parameters. -/
def drain (c : Cons) : Cons := { c with passes := 1 }
def noAnnounce (c : Cons) : Cons := { c with passes := 1, msgs := 1 }
def noKevent (c : Cons) : Cons := { c with tK := 0 }
def noEvents (c : Cons) : Cons := { c with tE := 0 }

/-- Expected consumer wall per timeslice and rate after each fix, in order:
* one pass per timeslice (drain / no separate announcement message): 38.7 / 36.2 µs → 25.9 / 27.6 kHz;
* plus no `kevent` on a pass which follows work: 25.0 / 22.5 µs → 40.0 / 44.4 kHz;
* plus no `ZMQ_EVENTS` after each receive: 11.6 / 9.1 µs (then the producer binds). -/
theorem fixes_wall :
    (drain tip).wall = 38671 ∧ (noAnnounce tip).wall = 36185 ∧
    (noKevent (drain tip)).wall = 25015 ∧ (noKevent (noAnnounce tip)).wall = 22529 ∧
    (noEvents (noKevent (drain tip))).wall = 11591 ∧ (noEvents (noKevent (noAnnounce tip))).wall = 9105 := by
  decide

/-- With all three on the consumer, the producer binds: its unblocked wall per timeslice
(27.6 µs, of which 13.8 µs is its own `kevent`) is then above the consumer's. Without its own
`kevent` it is 13.8 µs, i.e. about 72 kHz, the first configuration above 50 kHz. -/
theorem producer_then_binds :
    (noEvents (noKevent (drain tip))).wall < prodUnblocked ∧
      (noEvents (noKevent (drain tip))).wall < prodUnblocked - prodKevent ∧
      (prodUnblocked - prodKevent) * 50000 < 1000000000 ∧
      max (prodUnblocked - prodKevent) (noEvents (noKevent (drain tip))).wall * 72000 ≤ 1000000000 := by
  decide

/-! ### After the fix: O2 7bce4ab4fa34 "DPL: send a source's oldest possible timeslice with its data"

Measured as 7bce4ab4fa34 on the local drafts. The same patch is now 6e65a4e0e074, proposed, on
top of #16376 (not yet a pull request).

The source's oldest-possible announcement now travels in the multipart of its data, so the
consumer does one pass per timeslice (stage timers: `iter`=1.000, `recv`=1.000 per timeslice,
run `after-p1-pool0-r3`, `stages2.txt`). `noAnnounce tip` was the prediction. The measured
parameters are `after`: `tK` the `uv` timer 12 986; `tE` = `prepare` − `recv` − `handle` =
15 822 − 1 121 − 1 928; `tC` 806; `tL` 466; `tM` 3 049; `tD` 4 567. The measured `iter` is
35 042 ns per timeslice. -/

def after : Cons := { passes := 1, msgs := 1, tK := 12986, tE := 12773, tC := 806, tL := 466, tM := 3049, tD := 4567 }

/-- The measured consumer: 34.6 µs in the model against 35.0 µs measured. -/
theorem after_wall : after.wall = 34647 := by decide

/-- **The prediction held.** The fix was predicted at 36 185 ns per timeslice (27.6 kHz). The
model on the measured parameters gives 34 647 ns, within 5 % of the prediction (it came in
faster). The measured rate at 1 part is 28.2 kHz at pool unset (27.7–28.5 over 3 runs) and
31.4 kHz at pool 4, against 15.7 / 16.8 kHz before. -/
theorem prediction_held : (noAnnounce tip).wall = 36185 ∧ after.wall ≤ (noAnnounce tip).wall ∧
    ((noAnnounce tip).wall - after.wall) * 20 ≤ (noAnnounce tip).wall ∧
    after.wall * 28000 ≤ 1000000000 ∧ 1000000000 < after.wall * 29000 := by decide

/-- **The consumer still binds.** About 62 timeslices are still in flight after the fix
(latency 2.2 ms), so the producer still waits for the consumer. The consumer's two non-blocking
system calls per timeslice (`kevent` and `ZMQ_EVENTS`, 25.8 µs) are now 74 % of its wall time,
and they are what fixes 2 and 3 would remove. -/
theorem after_syscalls : after.tK + after.tE = 25759 ∧ 100 * (after.tK + after.tE) ≥ 74 * after.wall := by decide

end Measured

end DPL.CostRate
