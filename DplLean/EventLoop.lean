/-!
# The device event loop with a libuv thread pool: lost timer fires (liveness)

**Where this is.** `Code.dev` is O2 remote/dev 73f2b83c8f62 (the same up to 19515049bf52;
historical since #16376 was merged: dev at 97ae25d428d9 is `Code.fix` with `Cfg.guard`, see
below). `Cfg.guard` is ktf's
dbc84df08a89 "hand the dispatch to the pool only when there is something to dispatch", on
the MT stack after PR 2 (rebased: 0bee99571bbb; `DataRelayer::hasDirtySlots`,
DataRelayer.cxx:757-766 there, and the condition at DataProcessingDevice.cxx:1449). `Code.fix`
is O2 b0c31e2d24a0 "keep a timer fire until its expiration handler sees it" (on 2c04b85249f8,
on dev; local, not a pull request): `timer_fired` erases the fire it finds
(DeviceSpecHelpers.cxx:80-86 there), and `firedTimers` is cleared once when `Run()` starts
(DataProcessingDevice.cxx:1213 there) instead of at the top of every iteration. Both are now
in O2 #16376 (MT PR 3, merged as 828b3dec855a..97ae25d428d9), the same code: the fix is its 2nd commit
c03d6903d7fb (with a test, test_TimerWithDataLoad_pool; the clear at DataProcessingDevice.cxx:1210
there, :1258 at the head 97ae25d428d9; `timer_fired` at DeviceSpecHelpers.cxx:80-86), the guard
its 3rd, 9f222b4cd67e (`hasDirtySlots` at DataRelayer.cxx:757-766 and the condition at
DataProcessingDevice.cxx:1449 there; :758 and :1499 at the head). Both are on dev since
#16376 was merged (97ae25d428d9, the same patches): dev is now `fixCfg true` and
`Code.dev` the code before. Diagnosis and measurements (on the local commits above): the `pooldev` / `poolfix`
agent reports of 2026-12-14.

**The mechanism.** On dev before #16376 (line numbers of 73f2b83c8f62):

* `detail::timer_callback` (DeviceSpecHelpers.cxx:67-76) only records the fire, pushing the
  timer into `state.firedTimers`; `detail::timer_fired` (:78-84) is membership in it; the
  timer's creator `LifetimeHelpers::timeDrivenCreation` (LifetimeHelpers.cxx:118-) asks it
  (:135) and without a fire returns `INVALID` (:151-155);
* `DataProcessingDevice::Run()` (DataProcessingDevice.cxx:1208-) clears `firedTimers`
  (:1284) at the top of every iteration, then calls `uv_run(UV_RUN_ONCE)` (:1314), then
  `doPrepare` (:1349), picks a free stream (:1353-1361) and, with resources (`selectOffer`,
  :1390), dispatches: with `DPL_THREADPOOL_SIZE > 0` through `uv_queue_work` (:1448-1450),
  else inline, `run_callback` + `run_completion` (:1452-1453);
* the expiration handlers run only in `doHousekeeping` (:1715-; `processDanglingInputs`
  :1733, then `tryDispatchComputation` :1738), reached only from `run_completion`
  (:234-278, the call at :276);
* libuv 1.52/1.53 `uv_run` (src/unix/core.c:445-483 of v1.53.0): `uv__io_poll` (where the
  `wq_async` callback `uv__work_done` runs pool completions) comes before `uv__run_timers`;
  the timers before the poll are only for `UV_RUN_DEFAULT` (:440-443).

So with a pool, every completion runs in `uv__io_poll`, after the clear and before the timer
of the same `uv_run`; the next iteration clears the fire before the next completion. The
handler never sees a fire, the producer never runs, and each iteration's empty dispatch is
the next iteration's wake-up: the loop never sleeps. Without a pool the housekeeping runs
inline after `uv_run`, after the timer and before the clear, and sees every fire.

**The model.** One device, one timer (`St.fired` is `firedTimers` ∋ the timer), a dirty
flag, the number of busy streams = pool works in flight. An iteration (`iter`) runs the
phases in libuv's order: `top` (dev's clear), `poll` (the completions of the works finished
before it, `Env.fin`; each runs `doHousekeeping` = `handler`), `timers`, then the body:
`prepare` (data makes a slot dirty), `act` (free stream and resources: queue, or inline
with no pool or, with the guard, when nothing is dirty). The environment of one `uv_run`
(`Env`) says whether the timer is due, data arrives, how many works finished and whether
resources are offered. With nothing ready the iteration is `blocked` (the loop sleeps in
`kevent`); `idle` if no work is in flight either. A run is `st` / `obs` over `e : Nat → Env`.
Fairness (`Fair`): infinitely often the timer fires in an iteration with resources, and
infinitely often a pool work completes.

**Results.**

1. dev, pool > 0: `dev_iter_unseen`: in every iteration of every run (any streams, any
   environment) no handler call sees a fire. `dev_starves`: under `Fair`, the timer fires
   and the handler runs infinitely often, and sees nothing (lldb: 76 fires, 950 handler runs,
   0 seen). `dev_lasso`: the two-state lasso {A, B} of the measured run, closed under timer
   and quiet iterations; `dev_measured`: 24 iterations in the measured ratio, 2 fires,
   24 runs, 0 seen (pool 0, same input: 2 seen, `dev_measured_pool0`). `never_idle`: once
   an iteration has run, no iteration is idle (with resources); the spin.
2. The guard alone: `guard_loses` / `guard_starves`: with data in every iteration (a slot
   dirty at every dispatch decision) every dispatch goes to the pool and no handler sees a
   fire, though the timer fires infinitely often; `guard_trace`: 17 iterations, 4 fires,
   0 seen (the fix + guard: 4). What it does fix: the idle case (`guard_idle_ok`: fires
   seen inline, the loop sleeps between them).
3. The fix, any pool size, any streams, with or without the guard: `fix_live`: under `Fair`
   a recorded fire is eventually seen; `fix_every_fire`: every iteration where
   `timer_callback` runs is followed by a handler seeing it (inline in that iteration, or
   later, the flag staying set until then). `fix_at_most_once`: at most one observation
   per fire (`seenUpTo ≤ firesUpTo` from `Run()`'s start, any run, no fairness). Not a fix
   of the spin: `fix_spins_without_guard`; with the guard it sleeps (`fixGuard_sleeps`).
4. Pool 0: `pool0_same`: dev and the fix show the same observations in every run where
   resources are always offered, with or without the guard. The only difference
   (`pool0_late_delivery`): a fire in an iteration without resources (no housekeeping) is
   dropped by dev at the next clear and delivered by the fix at the next housekeeping.
5. b30c2125d579 "DPL: send metrics to the driver at most every 10 ms, also when waiting" (a
   local commit on dev 6d5fac0a9646; `DataProcessingDevice::Run`, :1253-1592 there) adds a
   one-shot uv timer (:1265-1271), armed before a waiting `uv_run` when the metrics gate is
   closed and stopped when it opens (:1369-1381; again on exit, :1581-1584). It is outside
   `firedTimers`: its callback only sets `METRICS_MUST_FLUSH` (:1380), not `OOB_ACTIVITY`
   (no rescan, :1394-1397), and the gate's `preLoopCallbacks` (`flushMetrics`) and
   `flushPending` touch neither `firedTimers` nor the slots. Modelled as `Env.flush`, a
   wake-up: `iter_fired_src` (only the device's timer sets the flag, so a flush fire never
   counts for a timer-driven producer), `iter_flush_same` (in an iteration that runs anyway it
   changes nothing), `iter_flush_wake` (alone, with the guard: one inline housekeeping, which
   sees a pending fire, nothing queued or left in flight). Every theorem of 1-4 holds for any
   flush pattern (they quantify over all `Env`s; `Fair` ignores `flush`): fires are still seen,
   at most once, dev with a pool still spins and never sees one, pool 0 is the same.
   `fixGuard_flush`: the flush wake-up can only bring a fire stranded by missing resources to
   its housekeeping earlier. It cannot spin the loop: one fire per arming, armed only by a
   closed gate at least 1 ms ahead (MetricsGate's `rate_bound`, `early_fire`). Its
   `uv_update_time` (:1379) before a waiting `uv_run` only makes the device timer's poll
   timeout exact; with several timers due, `uv__run_timers` runs them all in the same
   `uv_run`, so the flush timer coming first does not hide a device-timer fire.

**Left out.** FairMQ (channels, `socket.Events`, the input proxy's blocking `Receive`), data
relaying details (slots, completion policies, timeslices: one dirty flag; a timer-created
slot is dispatched by the same housekeeping's `tryDispatchComputation`), several timers or
several data processors (one timer, one handler per housekeeping; with several the fix's
erase is per timer), the timer's period and its randomisation (when it fires is the
environment's choice), `UV_RUN_NOWAIT` (`shouldNotWait`: first loop, last active, end of
stream; such an iteration does not arm the flush timer), the metrics gate itself (MetricsGate),
state transitions (`transitionHandling == Expired` skips dispatch like missing
resources), `Idle` streaming state (`doHousekeeping` returns early), the async queue,
signals and region callbacks, and when inside a pool work `getReadyToProcess` runs relative
to later data (the model clears the dirty flag at the completion). Ordering within
`uv__io_poll` between socket callbacks and completions does not matter here: the socket
callbacks only flag readiness, relaying is in `doPrepare`.
-/

namespace DPL.Loop

/-! ## The model -/

/-- Which `timer_fired` / `firedTimers` code: `dev` (73f2b83c8f62 up to 19515049bf52, before
#16376: the vector is cleared at
the top of every iteration, `timer_fired` only looks) or `fix` (b0c31e2d24a0, in #16376
c03d6903d7fb: cleared once when `Run()` starts, `timer_fired` erases what it finds). -/
inductive Code | dev | fix
  deriving DecidableEq, Repr

/-- A device configuration. `guard`: dbc84df08a89's `hasDirtySlots()` condition on the
`uv_queue_work` (0bee99571bbb rebased; in #16376 9f222b4cd67e). `pool`: `DPL_THREADPOOL_SIZE > 0`
(`dplEnableMultithreding`). `streams`: `mStreams.size()`. -/
structure Cfg where
  code : Code
  guard : Bool
  pool : Bool
  streams : Nat
  deriving DecidableEq, Repr

/-- The loop's state between two iterations of `Run()`.
* `fired`: the device's one timer is in `state.firedTimers` (`timer_callback` deduplicates,
  so it is a flag);
* `dirty`: some relayer slot is dirty (`TimesliceIndex::isDirty`, what `hasDirtySlots` and
  `getReadyToProcess` look at);
* `inflight`: streams with `running = true`, i.e. pool work queued whose `run_completion` has
  not run yet (inline dispatches set and reset `running` within the iteration). -/
structure St where
  fired : Bool
  dirty : Bool
  inflight : Nat
  deriving DecidableEq, Repr

/-- What the outside world does during one `uv_run`.
* `timer`: the uv timer is due by the end of this `uv_run` (`uv__run_timers`);
* `data`: a socket is readable, `doPrepare` relays a message (a slot gets dirty);
* `fin`: how many queued pool works have finished their `run_callback` before
  `uv__io_poll` looks (their `wq_async` is pending);
* `enough`: `ComputingQuotaEvaluator::selectOffer` succeeds;
* `flush`: b30c2125d579's metrics flush timer is due by the end of this `uv_run` (a wake-up
  only: its callback sets `METRICS_MUST_FLUSH`, DataProcessingDevice.cxx:1380 there). -/
structure Env where
  timer : Bool
  data : Bool
  fin : Nat
  enough : Bool
  flush : Bool := false
  deriving DecidableEq, Repr

/-- What one iteration shows.
* `blocked`: nothing was ready, `uv_run(UV_RUN_ONCE)` sleeps in `kevent` through this `Env`;
* `idle`: blocked with no pool work in flight: only an outside event (or, since
  b30c2125d579, an armed flush timer) can wake the loop;
* `fired`: `timer_callback` ran;
* `runs`: expiration-handler calls (`timeDrivenCreation`, one per `doHousekeeping`);
* `seenPoll` / `seenBody`: of those, the calls where `timer_fired()` returned true, from a
  completion inside `uv__io_poll` / inline after `uv_run`;
* `queued`: `uv_queue_work` was called. -/
structure Obs where
  blocked : Bool
  idle : Bool
  fired : Bool
  runs : Nat
  seenPoll : Nat
  seenBody : Nat
  queued : Bool
  deriving DecidableEq, Repr

def Obs.seen (o : Obs) : Nat := o.seenPoll + o.seenBody

/-- Top of a `Run()` iteration: dev clears `firedTimers` (DataProcessingDevice.cxx:1284);
the fix does not. -/
def top : Code → St → St
  | .dev, s => { s with fired := false }
  | .fix, s => s

/-- What `timer_fired()` leaves in `firedTimers`: dev keeps the timer, the fix erases it. -/
def keep : Code → Bool → Bool
  | .dev, b => b
  | .fix, _ => false

@[simp] theorem keep_false (c : Code) : keep c false = false := by cases c <;> rfl

/-- One `doHousekeeping`: `processDanglingInputs` calls the timer's creator
`timeDrivenCreation`, which asks `timer_fired()` (LifetimeHelpers.cxx:135). On a fire it
creates a slot; otherwise it returns `INVALID` (:151-155). Then `tryDispatchComputation`
(DataProcessingDevice.cxx:1738) runs `getReadyToProcess`, which looks at every dirty slot,
the new one included: no slot is dirty afterwards. dev's `timer_fired` only looks
(`std::find`); the fix's erases (`std::erase`). Returns 1 if it saw the fire. -/
def handler (c : Code) (s : St) : St × Nat :=
  ({ s with fired := keep c s.fired, dirty := false }, s.fired.toNat)

/-- `k` housekeepings in a row. -/
def handlers (c : Code) : Nat → St → St × Nat
  | 0, s => (s, 0)
  | k + 1, s =>
    let r := handler c s
    let r' := handlers c k r.1
    (r'.1, r.2 + r'.2)

/-- `uv__io_poll`: the `wq_async` callback `uv__work_done` runs the `run_completion` of the
`k` finished works (each `doHousekeeping`, then `running = false`). Their `run_callback`
(`doRun` → `getReadyToProcess`) ran on the pool before, so the slots dirty when they were
queued have been looked at. -/
def poll (c : Code) (k : Nat) (s : St) : St × Nat :=
  if k = 0 then (s, 0)
  else handlers c k { s with dirty := false, inflight := s.inflight - k }

/-- `uv__run_timers`, after `uv__io_poll`: `timer_callback` pushes the timer
(DeviceSpecHelpers.cxx:67-76). -/
def timers (t : Bool) (s : St) : St := if t then { s with fired := true } else s

/-- `doPrepare` (DataProcessingDevice.cxx:1349): relays what arrived. -/
def prepare (d : Bool) (s : St) : St := if d then { s with dirty := true } else s

inductive Act | none | queue | inline
  deriving DecidableEq, Repr

/-- Stream selection and dispatch (DataProcessingDevice.cxx:1353-1454): a free stream and
enough resources dispatch, to the pool (`uv_queue_work`, l.1448-1450; with the guard only
when `hasDirtySlots()`), or inline (`run_callback` + `run_completion`, l.1452-1453). -/
def act (c : Cfg) (e : Env) (s : St) : Act :=
  if s.inflight < c.streams ∧ e.enough = true then
    if c.pool = true ∧ (c.guard = false ∨ s.dirty = true) then .queue else .inline
  else .none

def body (c : Cfg) (e : Env) (s : St) : St × Nat :=
  match act c e s with
  | .none => (s, 0)
  | .queue => ({ s with inflight := s.inflight + 1 }, 0)
  | .inline => handlers c.code 1 { s with dirty := false }

/-- Something wakes `uv__io_poll`: a finished pool work, the timer, data, or the flush timer. -/
def ready (e : Env) (k : Nat) : Bool := k != 0 || e.timer || e.data || e.flush

/-- An iteration in which `uv_run(UV_RUN_ONCE)` sleeps: nothing runs. -/
def blockedObs (idle : Bool) : Obs :=
  { blocked := true, idle, fired := false, runs := 0, seenPoll := 0, seenBody := 0, queued := false }

/-- One iteration of `Run()`'s loop, in libuv 1.52/1.53's order: top (clear?), `uv__io_poll`
(completions), `uv__run_timers`, then the body (`doPrepare`, dispatch). -/
def iter (c : Cfg) (s : St) (e : Env) : St × Obs :=
  let s0 := top c.code s
  let k := min e.fin s0.inflight
  if ready e k then
    let p := poll c.code k s0
    let s3 := prepare e.data (timers e.timer p.1)
    let b := body c e s3
    (b.1, { blocked := false, idle := false, fired := e.timer,
            runs := k + (if act c e s3 = .inline then 1 else 0),
            seenPoll := p.2, seenBody := b.2, queued := act c e s3 == .queue })
  else (s0, blockedObs (s0.inflight == 0))

/-- A run: the state before iteration `n` under the environment `e`. -/
def st (c : Cfg) (s₀ : St) (e : Nat → Env) : Nat → St
  | 0 => s₀
  | n + 1 => (iter c (st c s₀ e n) (e n)).1

def obs (c : Cfg) (s₀ : St) (e : Nat → Env) (n : Nat) : Obs := (iter c (st c s₀ e n) (e n)).2

/-- A finite run, for traces. -/
def runL (c : Cfg) : St → List Env → St × List Obs
  | s, [] => (s, [])
  | s, e :: es => let r := iter c s e; let t := runL c r.1 es; (t.1, r.2 :: t.2)

def sumBy (f : Obs → Nat) (os : List Obs) : Nat := os.foldl (fun a o => a + f o) 0

/-- Weak fairness: timers keep firing with resources available, and pool work completes. -/
def Fair (e : Nat → Env) : Prop :=
  (∀ n, ∃ m, n ≤ m ∧ (e m).timer = true ∧ (e m).enough = true) ∧
  (∀ n, ∃ m, n ≤ m ∧ 1 ≤ (e m).fin)

def s₀ : St := { fired := false, dirty := false, inflight := 0 }

def devCfg (guard pool : Bool) (n : Nat) : Cfg := { code := .dev, guard, pool, streams := n }
def fixCfg (guard pool : Bool) (n : Nat) : Cfg := { code := .fix, guard, pool, streams := n }

/-! ## Basic lemmas -/

theorem handlers_unfired (c : Code) (k : Nat) (s : St) (h : s.fired = false) :
    (handlers c k s).2 = 0 ∧ (handlers c k s).1.fired = false := by
  induction k generalizing s with
  | zero => exact ⟨rfl, h⟩
  | succ k ih =>
    have := ih { s with fired := false, dirty := false } rfl
    simp only [handlers, handler, h, Bool.toNat_false, keep_false]
    exact ⟨by omega, this.2⟩

theorem handlers_quiet (c : Code) (k : Nat) (s : St) (h : s.fired = false) (hd : s.dirty = false) :
    handlers c k s = (s, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : ({ fired := false, dirty := false, inflight := s.inflight } : St) = s := by
      obtain ⟨f, d, i⟩ := s; simp_all
    simp only [handlers, handler, h, Bool.toNat_false, keep_false]
    rw [e, ih]
    rfl

theorem handlers_fix (k : Nat) (s : St) :
    handlers .fix (k + 1) s = ({ s with fired := false, dirty := false }, s.fired.toNat) := by
  simp only [handlers, handler, keep]
  rw [handlers_quiet _ _ _ rfl rfl]
  simp

theorem handlers_inflight (c : Code) (k : Nat) (s : St) :
    (handlers c k s).1.inflight = s.inflight := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [handlers, ih]; rfl

theorem act_ne_inline (c : Cfg) (e : Env) (s : St) (hp : c.pool = true)
    (hg : c.guard = false ∨ s.dirty = true) : act c e s ≠ .inline := by
  unfold act; split
  · simp [hp, hg]
  · simp

theorem top_inflight (c : Code) (s : St) : (top c s).inflight = s.inflight := by
  cases c <;> rfl


theorem poll_unfired (c : Code) (k : Nat) (s : St) (h : s.fired = false) :
    (poll c k s).2 = 0 ∧ (poll c k s).1.fired = false := by
  unfold poll; split
  · exact ⟨rfl, h⟩
  · exact handlers_unfired _ _ _ h

theorem poll_inflight (c : Code) (k : Nat) (s : St) :
    (poll c k s).1.inflight = s.inflight - k := by
  unfold poll; split
  · simp_all
  · rw [handlers_inflight]

theorem body_noinline (c : Cfg) (e : Env) (s : St) (h : act c e s ≠ .inline) :
    (body c e s).2 = 0 := by
  unfold body; split <;> simp_all

theorem iter_blocked (c : Cfg) (s : St) (e : Env) (h : ready e (min e.fin (top c.code s).inflight) = false) :
    iter c s e = (top c.code s, blockedObs ((top c.code s).inflight == 0)) := by
  simp [iter, h]

theorem iter_ready (c : Cfg) (s : St) (e : Env) (h : ready e (min e.fin (top c.code s).inflight) = true) :
    iter c s e =
      let s0 := top c.code s
      let k := min e.fin s0.inflight
      let p := poll c.code k s0
      let s3 := prepare e.data (timers e.timer p.1)
      let b := body c e s3
      (b.1, { blocked := false, idle := false, fired := e.timer,
              runs := k + (if act c e s3 = .inline then 1 else 0),
              seenPoll := p.2, seenBody := b.2, queued := act c e s3 == .queue }) := by
  simp only [iter, h, ite_true]

/-! ## 1. dev with a pool: the handler never sees a fire -/

/-- dev, pool > 0, any number of streams, any environment: no expiration-handler call ever
sees the timer as fired. `firedTimers` is empty at every completion (it was cleared at the
top, and the timer only runs after `uv__io_poll`), and nothing runs the housekeeping inline.
With the guard the same holds in every iteration where data arrives. -/
theorem dev_iter_unseen (c : Cfg) (s : St) (e : Env) (hc : c.code = .dev) (hp : c.pool = true)
    (hg : c.guard = false ∨ e.data = true) : (iter c s e).2.seen = 0 := by
  have ht : (top c.code s).fired = false := by rw [hc]; rfl
  cases hr : ready e (min e.fin (top c.code s).inflight)
  · rw [iter_blocked _ _ _ hr]; rfl
  · rw [iter_ready _ _ _ hr]
    simp only [Obs.seen]
    obtain ⟨h1, h2⟩ := poll_unfired c.code (min e.fin (top c.code s).inflight) _ ht
    rw [h1, body_noinline]
    apply act_ne_inline _ _ _ hp
    rcases hg with hg | hg
    · exact Or.inl hg
    · right; simp [prepare, hg]

/-- `poll` with the fix, closed form. -/
theorem poll_fix (k : Nat) (s : St) :
    poll .fix k s =
      if k = 0 then (s, 0)
      else ({ fired := false, dirty := false, inflight := s.inflight - k }, s.fired.toNat) := by
  unfold poll
  by_cases hk : k = 0
  · simp [hk]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [hk, ite_false, handlers_fix]

/-- One iteration with the fix, every case. -/
theorem iter_fix_cases (c : Cfg) (s : St) (e : Env) (hc : c.code = .fix) :
    let r := iter c s e
    -- the flag only goes away by being seen, the timer always leaves it set or seen
    ((r.1.fired = false → (s.fired = true ∨ e.timer = true) → 1 ≤ r.2.seen)) ∧
    -- seen at most once per fire
    r.2.seen + r.1.fired.toNat ≤ s.fired.toNat + r.2.fired.toNat ∧
    -- a finished completion with the flag set sees it
    (s.fired = true → 1 ≤ min e.fin s.inflight → 1 ≤ r.2.seen) ∧
    -- busy streams stay busy until a completion runs
    (1 ≤ s.inflight → min e.fin s.inflight = 0 → 1 ≤ r.1.inflight) ∧
    -- with the timer and resources, a free stream dispatches: seen inline or queued
    (e.timer = true → e.enough = true → 1 ≤ c.streams → 1 ≤ r.2.seenBody ∨ 1 ≤ r.1.inflight) ∧
    -- a fire which is gone at the end of the iteration was seen after the timer ran
    (e.timer = true → r.1.fired = false → 1 ≤ r.2.seenBody) ∧
    r.2.fired = (e.timer && !r.2.blocked) := by
  obtain ⟨code, guard, pool, n⟩ := c
  cases hc
  obtain ⟨f, d, i⟩ := s
  obtain ⟨t, da, fi, en, fl⟩ := e
  simp only [iter, top, ready, poll_fix, timers, prepare, body, act, Obs.seen, blockedObs]
  cases f <;> cases d <;> cases t <;> cases da <;> cases en <;> cases fl <;> cases guard <;> cases pool <;>
    by_cases hk : min fi i = 0 <;> simp [hk, handlers_fix] <;>
    by_cases h1 : i < n <;> by_cases h2 : i - min fi i < n <;> simp [h1, h2] <;> omega

theorem le_ind {n : Nat} {P : Nat → Prop} (h0 : P n) (hs : ∀ m, n ≤ m → P m → P (m + 1)) :
    ∀ m, n ≤ m → P m := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simpa using h0
  | succ k ih => exact hs (n + k) (Nat.le_add_right _ _) ih

theorem st_succ (c : Cfg) (s₀ : St) (e : Nat → Env) (n : Nat) :
    st c s₀ e (n + 1) = (iter c (st c s₀ e n) (e n)).1 := rfl

/-! ## 3. The fix: every fire is seen, once -/

/-- **Liveness of the fix.** For any pool size (`pool` true or false), any number of streams,
with or without the guard: under `Fair`, a timer fire recorded in `firedTimers` is
eventually seen by its expiration handler. -/
theorem fix_live (c : Cfg) (hc : c.code = .fix) (hn : 1 ≤ c.streams) (s₀ : St)
    (e : Nat → Env) (hf : Fair e) (n : Nat) (h : (st c s₀ e n).fired = true) :
    ∃ m, n ≤ m ∧ 1 ≤ (obs c s₀ e m).seen := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ m, n ≤ m → (obs c s₀ e m).seen = 0 := fun m hm => by
    have := not_exists.mp hno m
    have : ¬ 1 ≤ (obs c s₀ e m).seen := fun h' => this ⟨hm, h'⟩
    omega
  have hfired : ∀ m, n ≤ m → (st c s₀ e m).fired = true := by
    refine le_ind h ?_
    · intro m hm ih
      have hc1 := (iter_fix_cases c (st c s₀ e m) (e m) hc).1
      have h0 := hno' m hm
      rw [st_succ]
      cases hx : (iter c (st c s₀ e m) (e m)).1.fired
      · have := hc1 hx (Or.inl ih)
        simp only [obs] at h0
        omega
      · rfl
  obtain ⟨m1, hm1, ht, he⟩ := hf.1 n
  have hb1 : 1 ≤ (st c s₀ e (m1 + 1)).inflight := by
    rcases (iter_fix_cases c (st c s₀ e m1) (e m1) hc).2.2.2.2.1 ht he hn with h' | h'
    · have h0 := hno' m1 hm1
      simp only [obs, Obs.seen] at h0
      omega
    · exact h'
  have hbusy : ∀ m, m1 + 1 ≤ m → 1 ≤ (st c s₀ e m).inflight := by
    refine le_ind hb1 ?_
    · intro m hm ih
      rw [st_succ]
      have hcs := iter_fix_cases c (st c s₀ e m) (e m) hc
      by_cases hk : min (e m).fin (st c s₀ e m).inflight = 0
      · exact hcs.2.2.2.1 ih hk
      · have := hcs.2.2.1 (hfired m (by omega)) (by omega)
        have h0 := hno' m (by omega)
        simp only [obs] at h0
        omega
  obtain ⟨m2, hm2, hfin⟩ := hf.2 (m1 + 1)
  have := (iter_fix_cases c (st c s₀ e m2) (e m2) hc).2.2.1 (hfired m2 (by omega))
    (by have := hbusy m2 hm2; omega)
  have h0 := hno' m2 (by omega)
  simp only [obs] at h0
  omega

/-- **Every fire is seen** (the fix, any pool size, with or without the guard, under
`Fair`): in the iteration where `timer_callback` runs, the handler sees the fire inline after
`uv_run`, or a later iteration's handler sees it (the flag stays set until then, as
`fix_live`'s proof shows). -/
theorem fix_every_fire (c : Cfg) (hc : c.code = .fix) (hn : 1 ≤ c.streams) (s₀ : St)
    (e : Nat → Env) (hf : Fair e) (n : Nat) (hfire : (obs c s₀ e n).fired = true) :
    1 ≤ (obs c s₀ e n).seenBody ∨ ∃ m, n < m ∧ 1 ≤ (obs c s₀ e m).seen := by
  have hcs := iter_fix_cases c (st c s₀ e n) (e n) hc
  have ht : (e n).timer = true := by
    have := hcs.2.2.2.2.2.2
    simp only [obs] at hfire
    rw [this] at hfire
    simp only [Bool.and_eq_true] at hfire
    exact hfire.1
  cases hx : (st c s₀ e (n + 1)).fired
  · exact Or.inl (hcs.2.2.2.2.2.1 ht (by rw [← st_succ]; exact hx))
  · obtain ⟨m, hm, h⟩ := fix_live c hc hn s₀ e hf (n + 1) hx
    exact Or.inr ⟨m, by omega, h⟩

def seenUpTo (c : Cfg) (s₀ : St) (e : Nat → Env) : Nat → Nat
  | 0 => 0
  | n + 1 => seenUpTo c s₀ e n + (obs c s₀ e n).seen

def firesUpTo (c : Cfg) (s₀ : St) (e : Nat → Env) : Nat → Nat
  | 0 => 0
  | n + 1 => firesUpTo c s₀ e n + (obs c s₀ e n).fired.toNat

/-- **No duplicate ticks** (the fix, any configuration, any environment, no fairness needed):
the handler sees the timer at most as often as `timer_callback` ran (fires while the flag is
already set coalesce, as `timer_callback`'s deduplication makes them, on dev too), and the
pending flag counts as one of them. From `Run()`'s start (`firedTimers.clear()`,
b0c31e2d24a0 DataProcessingDevice.cxx:1213, c03d6903d7fb :1210): `s₀.fired = false`. -/
theorem fix_at_most_once (c : Cfg) (hc : c.code = .fix) (s₀ : St) (e : Nat → Env) (n : Nat) :
    seenUpTo c s₀ e n + (st c s₀ e n).fired.toNat ≤ firesUpTo c s₀ e n + s₀.fired.toNat := by
  induction n with
  | zero => simp only [seenUpTo, firesUpTo, st]; omega
  | succ n ih =>
    have := (iter_fix_cases c (st c s₀ e n) (e n) hc).2.1
    simp only [seenUpTo, firesUpTo, st_succ, obs] at *
    omega

theorem fix_at_most_once₀ (c : Cfg) (hc : c.code = .fix) (e : Nat → Env) (n : Nat) :
    seenUpTo c s₀ e n ≤ firesUpTo c s₀ e n := by
  have := fix_at_most_once c hc s₀ e n
  have h0 : s₀.fired.toNat = 0 := rfl
  omega

/-! ## 1 (cont.). dev with a pool: the loop never sleeps, and the fair run -/

theorem timers_inflight (b : Bool) (s : St) : (timers b s).inflight = s.inflight := by
  unfold timers; split <;> rfl

theorem prepare_inflight (b : Bool) (s : St) : (prepare b s).inflight = s.inflight := by
  unfold prepare; split <;> rfl

theorem body_busy (c : Cfg) (e : Env) (s : St) (hp : c.pool = true) (hg : c.guard = false)
    (hn : 1 ≤ c.streams) (he : e.enough = true) : 1 ≤ (body c e s).1.inflight := by
  unfold body act
  by_cases h : s.inflight < c.streams
  · simp [h, he, hp, hg]
  · simp only [h, false_and, ite_false]
    omega

/-- Without the guard, with a pool: every unblocked iteration leaves work in flight, and work
in flight stays in flight or is replaced, so once the loop has run, it never sleeps with
nothing of its own pending: each iteration queues the next wake-up (an empty dispatch whose
completion is a `wq_async` event). Holds for dev and for the fix alike: the fix does not stop
the spin. -/
theorem iter_spin (c : Cfg) (s : St) (e : Env) (hp : c.pool = true) (hg : c.guard = false)
    (hn : 1 ≤ c.streams) (he : e.enough = true) :
    (1 ≤ s.inflight → 1 ≤ (iter c s e).1.inflight ∧ (iter c s e).2.idle = false) ∧
    ((iter c s e).2.blocked = false → 1 ≤ (iter c s e).1.inflight) := by
  cases hr : ready e (min e.fin (top c.code s).inflight)
  · rw [iter_blocked _ _ _ hr]
    refine ⟨fun h => ?_, fun h => by simp [blockedObs] at h⟩
    rw [top_inflight]
    refine ⟨h, ?_⟩
    simp only [blockedObs]
    cases hs : s.inflight with
    | zero => omega
    | succ j => rfl
  · rw [iter_ready _ _ _ hr]
    exact ⟨fun _ => ⟨body_busy _ _ _ hp hg hn he, rfl⟩, fun _ => body_busy _ _ _ hp hg hn he⟩

theorem iter_ready_runs (c : Cfg) (s : St) (e : Env) (h : ready e (min e.fin (top c.code s).inflight) = true) :
    min e.fin s.inflight ≤ (iter c s e).2.runs ∧ (iter c s e).2.fired = e.timer ∧
      (iter c s e).2.blocked = false := by
  rw [iter_ready _ _ _ h]
  simp only [top_inflight]
  exact ⟨Nat.le_add_right _ _, by simp, by simp⟩

theorem ready_of_timer (e : Env) (k : Nat) (h : e.timer = true) : ready e k = true := by
  simp [ready, h]

theorem ready_of_data (e : Env) (k : Nat) (h : e.data = true) : ready e k = true := by
  simp [ready, h]

/-- **The loop never sleeps** (no guard, pool > 0, resources always there): from the first
iteration that runs, there is always pool work in flight, so no iteration is idle. -/
theorem never_idle (c : Cfg) (hp : c.pool = true) (hg : c.guard = false) (hn : 1 ≤ c.streams)
    (s₀ : St) (e : Nat → Env) (he : ∀ n, (e n).enough = true) (n : Nat)
    (h : (obs c s₀ e n).blocked = false) :
    ∀ m, n < m → 1 ≤ (st c s₀ e m).inflight ∧ (obs c s₀ e m).idle = false := by
  have h1 : 1 ≤ (st c s₀ e (n + 1)).inflight :=
    (iter_spin c (st c s₀ e n) (e n) hp hg hn (he n)).2 h
  have hb : ∀ m, n + 1 ≤ m → 1 ≤ (st c s₀ e m).inflight := by
    refine le_ind h1 ?_
    intro m _ ih
    exact ((iter_spin c (st c s₀ e m) (e m) hp hg hn (he m)).1 ih).1
  intro m hm
  exact ⟨hb m hm, ((iter_spin c (st c s₀ e m) (e m) hp hg hn (he m)).1 (hb m hm)).2⟩

/-- **dev, pool > 0: the fair run of the measurement.** Under `Fair` (timers keep firing,
pool work completes) and with resources: the timer fires infinitely often, the expiration
handler runs infinitely often, and it never sees a fire. This is lldb's 76 / 950 / 0. -/
theorem dev_starves (n₀ : Nat) (hn : 1 ≤ n₀) (s₀ : St) (e : Nat → Env) (hf : Fair e)
    (he : ∀ n, (e n).enough = true) :
    let c := devCfg false true n₀
    (∀ n, ∃ m, n ≤ m ∧ (obs c s₀ e m).fired = true) ∧
    (∀ n, ∃ m, n ≤ m ∧ 1 ≤ (obs c s₀ e m).runs) ∧
    (∀ n, (obs c s₀ e n).seen = 0) := by
  intro c
  have hfired : ∀ m, (e m).timer = true → (obs c s₀ e m).fired = true ∧ (obs c s₀ e m).blocked = false := by
    intro m ht
    have := iter_ready_runs c (st c s₀ e m) (e m) (ready_of_timer _ _ ht)
    exact ⟨this.2.1.trans ht, this.2.2⟩
  refine ⟨fun n => ?_, fun n => ?_, fun n => dev_iter_unseen c _ _ rfl rfl (Or.inl rfl)⟩
  · obtain ⟨m, hm, ht, _⟩ := hf.1 n
    exact ⟨m, hm, (hfired m ht).1⟩
  · obtain ⟨m1, hm1, ht, _⟩ := hf.1 n
    obtain ⟨m2, hm2, hfin⟩ := hf.2 (m1 + 1)
    have hbusy := (never_idle c rfl rfl hn s₀ e he m1 (hfired m1 ht).2 m2 (by omega)).1
    have hk : 1 ≤ min (e m2).fin (st c s₀ e m2).inflight := by
      simp only [Nat.le_min]; exact ⟨hfin, hbusy⟩
    have hr : ready (e m2) (min (e m2).fin (top c.code (st c s₀ e m2)).inflight) = true := by
      rw [top_inflight]; simp [ready]; omega
    exact ⟨m2, by omega, Nat.le_trans hk (iter_ready_runs c _ _ hr).1⟩

/-- The lasso of the measurement: dev, pool > 0, one stream. `A`: the timer fired in the last
`uv_run`, one empty dispatch in flight; `B`: the same without a fire. Whatever the order of
`tick` (the timer is due, the previous dispatch finished) and `quiet` (only the previous
dispatch finished), the loop stays in {A, B}, runs the handler once per iteration, never
sees a fire, never blocks. Without any outside event (`quiet` for ever) it goes round
for ever: the spin. -/
def A : St := { fired := true, dirty := false, inflight := 1 }
def B : St := { fired := false, dirty := false, inflight := 1 }
def tick : Env := { timer := true, data := false, fin := 1, enough := true }
def quiet : Env := { timer := false, data := false, fin := 1, enough := true }
def oTick : Obs := { blocked := false, idle := false, fired := true, runs := 1, seenPoll := 0, seenBody := 0, queued := true }
def oQuiet : Obs := { blocked := false, idle := false, fired := false, runs := 1, seenPoll := 0, seenBody := 0, queued := true }

theorem dev_lasso :
    let c := devCfg false true 1
    iter c A tick = (A, oTick) ∧ iter c B tick = (A, oTick) ∧
    iter c A quiet = (B, oQuiet) ∧ iter c B quiet = (B, oQuiet) := by decide

/-- A bounded trace in the measured ratio (one fire every 12 iterations, lldb: 76 fires, 950
handler runs in 5 s): 24 iterations, 2 fires, 24 handler runs, 0 seen. -/
def measuredEnv (i : Nat) : Env := if i % 12 = 11 then tick else quiet

theorem dev_measured :
    let r := runL (devCfg false true 1) B ((List.range 24).map measuredEnv)
    sumBy (fun o => o.fired.toNat) r.2 = 2 ∧ sumBy Obs.runs r.2 = 24 ∧ sumBy Obs.seen r.2 = 0 ∧
      sumBy (fun o => o.blocked.toNat) r.2 = 0 := by decide

/-- Pool 0, same environment: every fire seen. -/
theorem dev_measured_pool0 :
    let r := runL (devCfg false false 1) B ((List.range 24).map measuredEnv)
    sumBy (fun o => o.fired.toNat) r.2 = 2 ∧ sumBy Obs.seen r.2 = 2 := by decide

/-! ## 2. The guard alone: fires still lost under steady data -/

/-- **dev + guard, pool > 0, a message every iteration**: a slot is dirty at every dispatch
decision, so every dispatch goes to the pool, and no handler ever sees a fire: for any
number of streams and any environment where data arrives in every iteration. With `Fair`,
the timer still fires infinitely often (`guard_starves`). -/
theorem guard_loses (n₀ : Nat) (s₀ : St) (e : Nat → Env) (hd : ∀ n, (e n).data = true) (n : Nat) :
    (obs (devCfg true true n₀) s₀ e n).seen = 0 :=
  dev_iter_unseen _ _ _ rfl rfl (Or.inr (hd n))

theorem guard_starves (n₀ : Nat) (s₀ : St) (e : Nat → Env) (hf : Fair e)
    (hd : ∀ n, (e n).data = true) :
    (∀ n, ∃ m, n ≤ m ∧ (obs (devCfg true true n₀) s₀ e m).fired = true) ∧
    (∀ n, (obs (devCfg true true n₀) s₀ e n).seen = 0) := by
  refine ⟨fun n => ?_, guard_loses n₀ s₀ e hd⟩
  obtain ⟨m, hm, ht, _⟩ := hf.1 n
  exact ⟨m, hm, (iter_ready_runs _ _ _ (ready_of_timer _ _ ht)).2.1.trans ht⟩

def busyTick : Env := { timer := true, data := true, fin := 1, enough := true }
def busy : Env := { timer := false, data := true, fin := 1, enough := true }
def loadEnv (i : Nat) : Env := if i % 4 = 3 then busyTick else busy

/-- The counterexample as a trace (one stream, from rest): 17 iterations of steady data,
4 fires, 0 seen. The fix with the guard on the same input sees all 4 (the last one in the
iteration after its fire, from the completion). -/
theorem guard_trace :
    let es := (List.range 17).map loadEnv
    let r := runL (devCfg true true 1) s₀ es
    let rf := runL (fixCfg true true 1) s₀ es
    sumBy (fun o => o.fired.toNat) r.2 = 4 ∧ sumBy Obs.seen r.2 = 0 ∧
      sumBy Obs.seen rf.2 = 4 := by decide

def idleE : Env := { timer := false, data := false, fin := 0, enough := true }
def timerOnly : Env := { timer := true, data := false, fin := 0, enough := true }

/-- What the guard does fix, the idle case: with no data the housekeeping runs inline after
`uv_run`, sees the fire, and the loop sleeps (idle) between fires. Without the guard the
same input spins (no idle iteration) and sees nothing. -/
theorem guard_idle_ok :
    let es := [idleE, timerOnly, idleE, idleE, timerOnly]
    let r := runL (devCfg true true 1) s₀ es
    let r0 := runL (devCfg false true 1) s₀ (es.map fun x => { x with fin := 1 })
    sumBy Obs.seen r.2 = 2 ∧ sumBy (fun o => o.idle.toNat) r.2 = 3 ∧
      sumBy Obs.seen r0.2 = 0 ∧ sumBy (fun o => o.idle.toNat) r0.2 = 1 := by decide

/-- The fix without the guard still spins (`iter_spin` holds for any `code`); with the guard
it sleeps when nothing is dirty. -/
theorem fix_spins_without_guard (n₀ : Nat) (hn : 1 ≤ n₀) (s₀ : St) (e : Nat → Env)
    (he : ∀ n, (e n).enough = true) (n : Nat) (h : (obs (fixCfg false true n₀) s₀ e n).blocked = false) :
    ∀ m, n < m → (obs (fixCfg false true n₀) s₀ e m).idle = false :=
  fun m hm => (never_idle _ rfl rfl hn s₀ e he n h m hm).2

theorem fixGuard_sleeps :
    let r := runL (fixCfg true true 1) s₀ [idleE, timerOnly, idleE, idleE, timerOnly, idleE]
    sumBy Obs.seen r.2 = 2 ∧ sumBy (fun o => o.idle.toNat) r.2 = 4 := by decide

/-! ## 4. Pool 0: the fix changes nothing observable -/

/-- dev and fix side by side without a pool: nothing in flight, same slots, and the fix's
flag is down between iterations (its inline housekeeping consumed it). -/
def R0 (d f : St) : Prop := d.inflight = 0 ∧ f.inflight = 0 ∧ d.dirty = f.dirty ∧ f.fired = false

theorem pool0_step (g : Bool) (n₀ : Nat) (hn : 1 ≤ n₀) (d f : St) (e : Env) (he : e.enough = true)
    (h : R0 d f) :
    (iter (devCfg g false n₀) d e).2 = (iter (fixCfg g false n₀) f e).2 ∧
      R0 (iter (devCfg g false n₀) d e).1 (iter (fixCfg g false n₀) f e).1 := by
  obtain ⟨fd, dd, id⟩ := d
  obtain ⟨ff, df, i_f⟩ := f
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  obtain ⟨t, da, fi, en, fl⟩ := e
  simp only at he
  subst he
  have hn' : 0 < n₀ := hn
  cases fd <;> cases dd <;> cases t <;> cases da <;> cases fl <;> cases g <;>
    simp [iter, top, ready, poll, timers, prepare, body, act, devCfg, fixCfg, handlers, handler,
      keep, blockedObs, R0, hn']

/-- **Pool 0: same observations.** Without a pool, for any number of streams, with or without
the guard, and whenever resources are there: dev and the fix show the same iterations
(blocked or not, timer fires, handler runs, fires seen, dispatches), from `Run()`'s start. -/
theorem pool0_same (g : Bool) (n₀ : Nat) (hn : 1 ≤ n₀) (e : Nat → Env) (he : ∀ n, (e n).enough = true)
    (n : Nat) : obs (devCfg g false n₀) s₀ e n = obs (fixCfg g false n₀) s₀ e n := by
  have hR : ∀ n, R0 (st (devCfg g false n₀) s₀ e n) (st (fixCfg g false n₀) s₀ e n) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ n ih => exact (pool0_step g n₀ hn _ _ (e n) (he n) ih).2
  exact (pool0_step g n₀ hn _ _ (e n) (he n) (hR n)).1

def tickPoor : Env := { timer := true, data := false, fin := 0, enough := false }
def dataE : Env := { timer := false, data := true, fin := 0, enough := true }

/-- Where pool 0 differs (the only difference): the timer fires in an iteration with no
resources for a dispatch (no housekeeping). dev drops the fire at the next clear; the fix
hands it to the next housekeeping. -/
theorem pool0_late_delivery :
    sumBy Obs.seen (runL (devCfg false false 1) s₀ [tickPoor, dataE]).2 = 0 ∧
      sumBy Obs.seen (runL (fixCfg false false 1) s₀ [tickPoor, dataE]).2 = 1 := by decide

/-! ## 5. b30c2125d579's metrics flush timer: a wake-up, never a fire

The flush timer's callback only sets `METRICS_MUST_FLUSH` (DataProcessingDevice.cxx:1380 at
b30c2125d579), which is not `OOB_ACTIVITY` (DeviceState.h:38, :50; the rescan at
DataProcessingDevice.cxx:1394-1397): it pushes nothing into `firedTimers` and dirties no slot.
Its one effect here is `Env.flush`, waking a `uv_run` that would otherwise sleep. Every
theorem above quantifies over `e : Nat → Env`, so it holds for every pattern of flush-timer
fires; `Fair` does not count them. -/

theorem handlers_fired (c : Code) (k : Nat) (s : St) (h : (handlers c k s).1.fired = true) :
    s.fired = true := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    have := ih _ h
    cases c <;> simp_all [handler, keep]

theorem poll_fired (c : Code) (k : Nat) (s : St) (h : (poll c k s).1.fired = true) :
    s.fired = true := by
  unfold poll at h; split at h
  · exact h
  · exact handlers_fired _ _ { s with dirty := false, inflight := s.inflight - k } h

theorem body_fired (c : Cfg) (e : Env) (s : St) (h : (body c e s).1.fired = true) :
    s.fired = true := by
  unfold body at h; split at h
  · exact h
  · exact h
  · exact handlers_fired _ _ { s with dirty := false } h

/-- **Only the device's timer records a fire** (any code, any configuration): the flag is up
after an iteration only if it was up before or `timer_callback` ran in it; the flush timer
(`e.flush`) never sets it. -/
theorem iter_fired_src (c : Cfg) (s : St) (e : Env) (h : (iter c s e).1.fired = true) :
    s.fired = true ∨ e.timer = true := by
  have htop : (top c.code s).fired = true → s.fired = true := by cases c.code <;> simp [top]
  cases hr : ready e (min e.fin (top c.code s).inflight)
  · rw [iter_blocked _ _ _ hr] at h; exact Or.inl (htop h)
  · rw [iter_ready _ _ _ hr] at h
    have h1 := body_fired _ _ _ h
    simp only [prepare, timers] at h1
    cases ht : e.timer
    · cases hd : e.data <;> simp only [ht, hd, Bool.false_eq_true, ite_false, ite_true] at h1 <;>
        exact Or.inl (htop (poll_fired _ _ _ h1))
    · exact Or.inr rfl

/-- **The flush timer adds nothing to an iteration that runs anyway**: if a completion, the
timer or data already wakes `uv__io_poll`, the flush timer due in the same `uv_run` changes no
state and no observation (in particular it is not counted in `Obs.fired`). -/
theorem iter_flush_same (c : Cfg) (s : St) (e : Env)
    (h : ready { e with flush := false } (min e.fin (top c.code s).inflight) = true) :
    iter c s { e with flush := true } = iter c s { e with flush := false } := by
  have h' : ready { e with flush := true } (min e.fin (top c.code s).inflight) = true := by
    simp [ready]
  simp only [iter] at h h' ⊢
  simp only [h, h', ite_true]
  rfl

/-- **A flush-timer wake-up** (`#16376`'s code, the fix with the guard, any pool, nothing dirty,
nothing else ready, a free stream with resources): the housekeeping runs inline and sees a
pending fire, nothing is queued, nothing is left dirty or in flight: the next `uv_run` sleeps
unless something else wakes it. The flush timer is one-shot and re-armed only by a gated
iteration, at least 1 ms ahead (MetricsGate), so it cannot make the loop spin. -/
theorem iter_flush_wake (c : Cfg) (s : St) (e : Env) (hc : c.code = .fix) (hg : c.guard = true)
    (hd : s.dirty = false) (ht : e.timer = false) (hda : e.data = false) (hf : e.flush = true)
    (hk : min e.fin s.inflight = 0) (hs : s.inflight < c.streams) (he : e.enough = true) :
    iter c s e = ({ s with fired := false },
      { blocked := false, idle := false, fired := false, runs := 1, seenPoll := 0,
        seenBody := s.fired.toNat, queued := false }) := by
  obtain ⟨code, guard, pool, n⟩ := c
  obtain ⟨f, d, i⟩ := s
  obtain ⟨t, da, fi, en, fl⟩ := e
  simp only at hc hg hd ht hda hf hk hs he
  subst hc hg hd ht hda hf he
  simp [iter, top, ready, poll, timers, prepare, body, act, hk, hs, handlers_fix]

def flushE : Env := { timer := false, data := false, fin := 0, enough := true, flush := true }

/-- The fix with the guard, one stream: a fire seen inline, a flush-timer wake-up with nothing
to see, a fire in an iteration without resources, and the next flush-timer wake-up delivering
it. 2 fires, 2 seen, nothing queued; the loop sleeps between (3 idle iterations). The flush
timer can only bring a stranded fire's housekeeping forward. -/
theorem fixGuard_flush :
    let r := runL (fixCfg true true 1) s₀ [idleE, timerOnly, flushE, idleE, tickPoor, flushE, idleE]
    sumBy (fun o => o.fired.toNat) r.2 = 2 ∧ sumBy Obs.seen r.2 = 2 ∧
      sumBy (fun o => o.queued.toNat) r.2 = 0 ∧ sumBy (fun o => o.idle.toNat) r.2 = 3 := by decide

end DPL.Loop
