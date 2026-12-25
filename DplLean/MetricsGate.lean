import DplLean.Basic

/-!
# One time gate for the metrics a device sends to the driver (O2 b30c2125d579)

O2 b30c2125d579, "DPL: send metrics to the driver at most every 10 ms, also when waiting"
(ktf's local commit on dev 6d5fac0a9646, not on `dev`; cited at b30c2125d579), changes
`DataProcessingDevice::Run` only. All device → driver traffic is written by
`WSDriverClient::flushPending` (WSDriverClient.cxx:309-358); `tell` only queues a frame in
the backlog and, with `flush = true` (the default, DriverClient.h:40), wakes the loop with
`uv_async_send` (WSDriverClient.cxx:293-307, `on_awake_main_thread` 237-241). The
`DataProcessingStats` reach the `Monitoring` buffer in the `preLoop` callback (`flushMetrics`,
CommonServices.cxx:909-955, 1321-1323), and that buffer the backlog through
`DPLMonitoringBackend::send` → `tell`.

Before the commit the loop ran `preLoop` on every waiting iteration and every 100 ms while
busy, and `flushPending` on every iteration. With it (DataProcessingDevice.cxx at
b30c2125d579):

* 1261-1271: `lastStreaming`, the interval `DPL_METRICS_FLUSH_INTERVAL_MS` (default 10 ms),
  a one-shot `uv_timer_t flushTimer`;
* 1369-1381: the gate, just before `uv_run` (1383): if `uv_hrtime() - lastPreLoop ≥ interval`
  or the streaming state changed, `lastPreLoop` is set to now, the timer stopped, `preLoop`
  and `flushPending` run; otherwise, on a waiting iteration (`shouldNotWait == false`,
  1312-1318) with no timer active, `uv_update_time` and the timer is armed for
  `(interval - sincePreLoop) / 1 ms + 1` ms; its callback only sets `METRICS_MUST_FLUSH`
  (DeviceState.h:38), so it is a wake-up;
* 1581-1584: after the loop, the timer stopped and an unconditional `preLoop` + `flushPending`.

Ungated, and left so: `ControlService::notifyDeviceState` (ControlService.cxx:85-90, FairMQ
state changes) and the handshake (`onHandshake`, WSDriverClient.cxx:89-91).

## The model

Time is a number of ticks (`uv_hrtime`, ns in the C++); the interval is `I` ticks; libuv's
loop time is `now / M` (`uv__update_time`: `uv__hrtime(UV_CLOCK_FAST) / 1000000`, so `M`
ticks per ms); a timer of due time `d` (ms) fires when the loop time reaches `d`, i.e. at
`now ≥ M·d` (`uv__run_timers`: `handle->timeout > loop->time` breaks). `B` bounds the ticks
from a return of `uv_run` to the next gate (the rest of the body: `doPrepare`, `doRun` on the
main thread, the next iteration's top). The phases are

* `run a`: the body runs since tick `a`; ticks are allowed while `now < a + B`; the
  environment then takes the gate (`gate busy`, `busy` = `shouldNotWait`, any value);
* `blocked`: in `uv_run(UV_RUN_ONCE)`. Ticks are allowed only while no `uv_async` is pending
  and the timer, if any, is not due; `wake` (a socket, an offer, the websocket, a pool
  completion, `uv_async`, the flush timer) may happen at any time;
* `done`: the loop has ended (Stop / quit), after the final flush.

`queue w` queues a value (a `tell`, a `Monitoring::send`, a stats command processed by
`processCommandQueue`): in `run` at any time (main thread, or a pool thread whose completion
wakes the loop afterwards); in `blocked` only with a wake-up (`w`: `tell`'s `uv_async_send`, a
callback inside `uv_run`), unless the variant `silent` lets other threads queue without one.
`oldest` is the tick of the oldest queued value not yet sent; a gate flush and the final flush
send everything (`preLoop` moves stats → buffer → backlog, `flushPending` writes the backlog in
one `write`). `stream s'` changes `state.streaming`. `rare` is an ungated `flushPending`
(logged, and conservatively not counted as sending stats). The `log` records every write to
the driver with its kind.

## Results

1. **Rate** (`rate_bound`, any variant, any interleaving of wake-ups, queues, timers and
   offers): in any window `[a, b]` at most `(b - a) / I + 1` timed flushes; change flushes at
   most the number of streaming changes; at most one final flush; wake-ups and `tell` never
   write (only `gate`, `exit`, `rare` add to the log).
2. **No lost values** (`live_bound`, `silent = false`): a value queued at `t` is never pending at
   a tick later than `t + I + M + B`: interval + 1 ms + one body. Time can always advance
   (`time_progress`), so it is sent by then. Edges covered: a busy iteration skips with no
   timer and the device then goes idle (the next waiting gate arms it); the timer fires while
   busy (`fire` in the NOWAIT `uv_run`, re-armed by the next waiting gate); a value queued
   between a skipped flush and blocking (the timer is armed or already pending); a pending timer
   is kept, and its due time is still within `last + I + M` (`LInv.tmr`).
   `early_fire`: the `+1 ms` of the timeout is computed from `sincePreLoop` while the due time is
   counted from the truncated loop time, so the timer can fire up to 1 ms before `last + I`;
   the loop wakes, re-arms for 1 ms, and flushes then: one wasted wake-up, still within the bound.
   `silent_stuck`: a value queued by another thread without a wake-up after a flush waits for
   the next wake-up, unboundedly; the same before the commit (no timer then either). A property
   of the abstraction only: no DPL path queues off-thread without a wake-up. The process
   monitoring thread (Monitoring v3.19 `pushLoop`, src/Monitoring.cxx:153-164; off unless
   `--resources-monitoring` > 0, runDataProcessing.cxx:3000) calls the vector overload of
   `transmit` (:166-171), which bypasses the 100-entry buffer and calls the backend at once;
   DPLMonitoringBackend.cxx:80 calls `DriverClient::tell` with `flush` defaulting to true
   (DriverClient.h:40), and `WSDriverClient::tell` wakes the loop with `uv_async_send`
   (WSDriverClient.cxx:293-307).
3. **Final values**: a gate with a changed streaming state flushes everything (`change_flushes`),
   and is reached within `B` of the change in `run` (`LInv.run`); `exit` flushes everything
   (`exit_flushes`); nothing is pending once `done` (`LInv.dn`).
4. **Reader quota** (`quota_no_deadlock`, `quota_held_back`): with every consumption visible to
   the driver within `D = I + M + B` (part 2 for the consumers' `consumed-timeframes`,
   `arrow-bytes-destroyed`, queued by `processCommandQueue` in `postDispatching`,
   ArrowSupport.cxx:557-559, and the dummy sink, CommonDataProcessors.cxx:215-217;
   `minPublishInterval` 0 for these outside OnlineECS), the driver's view of what is in flight
   exceeds the truth by at most what was consumed in the last `D` ticks, and once the consumers
   are idle the true slack is seen within `D`: no deadlock. The memory bound itself holds for
   any staleness (`RateShm.shm_bound`: its `deliver` lags arbitrarily).

## Not modelled

* Clocks: `uv_hrtime` and the loop time are one clock here. On Linux `UV_CLOCK_FAST` may be
  `CLOCK_MONOTONIC_COARSE` (a few ms behind): the timer can fire earlier still; the loop then
  re-arms for at least 1 ms each time (more wasted wake-ups, the same flush condition).
* `B` is an assumption: a computation on the main thread holds every flush, before and after
  the commit. With `DPL_THREADPOOL_SIZE` the computation runs on a pool thread and the loop
  waits, so the timer applies.
* Stats held by their own `minPublishInterval` (5 s for the GUI metrics,
  `DataProcessingStats::flushChangedMetrics`, DataProcessingStats.cxx:215-274) are not "queued"
  until it elapses, and nothing wakes the loop then (as before the commit).
* The driver side (when `offerResources` runs, ArrowSupport.cxx:273-518) and its own loop; the
  connection (`flushPending` keeps the backlog until the handshake, which flushes it).
* Values queued after `Run` returns (the `.stop` callbacks, e.g. `finalizeProcessMonitoring`)
  go out with `notifyDeviceState`'s flush.
-/

namespace DPL.MetricsGate

/-- `I`: the flush interval in ticks; `M`: ticks per ms (libuv's loop time); `B`: the longest
body, from a return of `uv_run` to the next gate. -/
structure Par where
  I : Nat
  M : Nat
  B : Nat
deriving DecidableEq, Repr

inductive Kind
  | timed   -- the gate, `sincePreLoop ≥ interval`
  | change  -- the gate, `state.streaming != lastStreaming` only
  | final   -- after the loop, DataProcessingDevice.cxx:1581-1584
  | rare    -- notifyDeviceState, the handshake
deriving DecidableEq, Repr

inductive Ph
  | run (start : Nat)
  | blocked
  | done
deriving DecidableEq, Repr

structure St where
  now : Nat
  ph : Ph
  last : Nat              -- lastPreLoop
  s : Nat                 -- state.streaming
  lastS : Nat             -- lastStreaming
  timer : Option Nat      -- flushTimer active, with its due time (ms of loop time)
  async : Bool            -- a uv_async wake-up is pending
  oldest : Option Nat     -- tick of the oldest value not yet sent
  changes : Nat           -- streaming changes so far
  log : List (Nat × Kind) -- writes to the driver, newest first
deriving DecidableEq, Repr

inductive Ev
  | tick
  | gate (busy : Bool)
  | wake
  | queue (wakes : Bool)
  | stream (s' : Nat)
  | exit
  | rare
deriving DecidableEq, Repr

/-- `Run`'s first iteration: `lastPreLoop = 0`, `lastStreaming = state.streaming`. -/
def init (n0 s0 : Nat) : St :=
  { now := n0, ph := .run n0, last := 0, s := s0, lastS := s0, timer := none, async := false,
    oldest := none, changes := 0, log := [] }

/-- The due time `uv_timer_start` gives: loop time (`uv_update_time`, truncated to ms) plus
`(interval - sincePreLoop) / 1 ms + 1`. -/
def armDue (p : Par) (now last : Nat) : Nat := now / p.M + (p.I - (now - last)) / p.M + 1

/-- `uv_run` runs the timers which are due: the one-shot timer becomes inactive. -/
def fire (p : Par) (st : St) : Option Nat :=
  match st.timer with
  | some d => if p.M * d ≤ st.now then none else some d
  | none => none

def tickOk (p : Par) (st : St) : Bool :=
  match st.ph with
  | .run a => decide (st.now < a + p.B)
  | .blocked => !st.async && (match st.timer with
      | some d => decide (st.now < p.M * d)
      | none => true)
  | .done => true

def flushNow (p : Par) (st : St) : Bool := decide (p.I ≤ st.now - st.last) || decide (st.s ≠ st.lastS)

def step (p : Par) (silent : Bool) (st : St) : Ev → Option St
  | .tick => if tickOk p st then some { st with now := st.now + 1 } else none
  | .gate busy =>
    match st.ph with
    | .run _ =>
      if flushNow p st then
        some { st with ph := if busy then .run st.now else .blocked, last := st.now,
                       lastS := st.s, timer := none, oldest := none,
                       log := (st.now, if p.I ≤ st.now - st.last then .timed else .change) :: st.log }
      else if busy then some { st with ph := .run st.now, timer := fire p st }
      else some { st with ph := .blocked, timer := some (st.timer.getD (armDue p st.now st.last)) }
    | _ => none
  | .wake =>
    match st.ph with
    | .blocked => some { st with ph := .run st.now, async := false, timer := fire p st }
    | _ => none
  | .queue w =>
    match st.ph with
    | .run _ => some { st with oldest := some (st.oldest.getD st.now) }
    | .blocked =>
      if w || silent then
        some { st with oldest := some (st.oldest.getD st.now), async := st.async || w }
      else none
    | .done => none
  | .stream s' =>
    if st.ph ≠ .done ∧ s' ≠ st.s then some { st with s := s', changes := st.changes + 1 } else none
  | .exit =>
    match st.ph with
    | .run _ => some { st with ph := .done, timer := none, oldest := none,
                               log := (st.now, .final) :: st.log }
    | _ => none
  | .rare => some { st with log := (st.now, .rare) :: st.log }

def run (p : Par) (silent : Bool) (st : St) : List Ev → Option St
  | [] => some st
  | e :: es => (step p silent st e).bind fun st' => run p silent st' es

inductive Reach (p : Par) (silent : Bool) : St → Prop
  | init (n0 s0 : Nat) : Reach p silent (init n0 s0)
  | step {st st'} (e : Ev) : Reach p silent st → step p silent st e = some st' → Reach p silent st'

theorem reach_run {p : Par} {silent : Bool} {st st' : St} :
    ∀ {es : List Ev}, Reach p silent st → run p silent st es = some st' → Reach p silent st'
  | [], h, hr => by simp [run] at hr; subst hr; exact h
  | e :: es, h, hr => by
    simp only [run, Option.bind_eq_some_iff] at hr
    obtain ⟨st1, h1, h2⟩ := hr
    exact reach_run (Reach.step e h h1) h2

/-! ## Arithmetic of the timer -/

theorem arm_bound (p : Par) {now last : Nat} (hl : last ≤ now) (hs : ¬ p.I ≤ now - last) :
    p.M * armDue p now last ≤ last + p.I + p.M := by
  have h1 : now / p.M * p.M ≤ now := Nat.div_mul_le_self now p.M
  have h2 : (p.I - (now - last)) / p.M * p.M ≤ p.I - (now - last) := Nat.div_mul_le_self _ p.M
  simp only [armDue, Nat.mul_add, Nat.mul_one, Nat.mul_comm p.M (now / p.M),
    Nat.mul_comm p.M ((p.I - (now - last)) / p.M)]
  omega

theorem fire_sub {p : Par} {st : St} {d : Nat} (h : fire p st = some d) : st.timer = some d := by
  unfold fire at h
  split at h
  · split at h
    · cases h
    · cases h; assumption
  · cases h

/-! ## Part 2: no lost values -/

structure LInv (p : Par) (st : St) : Prop where
  lastle : st.last ≤ st.now
  tmr : ∀ d, st.timer = some d → p.M * d ≤ st.last + p.I + p.M
  old : ∀ t, st.oldest = some t → st.last ≤ t ∧ t ≤ st.now
  run : ∀ a, st.ph = .run a →
    a ≤ st.now ∧ st.now ≤ a + p.B ∧ ∀ t, st.oldest = some t → a ≤ t + p.I + p.M
  blk : st.ph = .blocked → ∀ t, st.oldest = some t →
    (st.async = true ∨ st.timer ≠ none) ∧ st.now ≤ t + p.I + p.M
  dn : st.ph = .done → st.oldest = none

theorem linv_init (p : Par) (n0 s0 : Nat) : LInv p (init n0 s0) where
  lastle := Nat.zero_le _
  tmr := by simp [init]
  old := by simp [init]
  run := by intro a h; simp [init] at h ⊢; omega
  blk := by simp [init]
  dn := by simp [init]

theorem linv_step {p : Par} {st st' : St} {e : Ev} (i : LInv p st)
    (h : step p false st e = some st') : LInv p st' := by
  cases e with
  | tick =>
    simp only [step] at h
    split at h
    · rename_i hok
      cases h
      obtain ⟨hl, ht, ho, hr, hb, hd⟩ := i
      cases hph : st.ph with
      | run a =>
        simp [tickOk, hph] at hok
        refine ⟨by simp; omega, ht, fun t h => ?_, fun a' h' => ?_, fun h' => ?_, fun h' => ?_⟩
        · have := ho t h; simp; omega
        · simp at h'; subst h'
          have := hr a hph; refine ⟨by simp; omega, by simp; omega, fun t h => this.2.2 t h⟩
        · simp at h'
        · simp at h'
      | blocked =>
        simp [tickOk, hph] at hok
        obtain ⟨ha, hto⟩ := hok
        refine ⟨by simp; omega, ht, fun t h => ?_, fun a' h' => ?_, fun _ t h => ?_, fun h' => ?_⟩
        · have := ho t h; simp; omega
        · simp at h'
        · have hb' := hb hph t h
          simp [ha] at hb'
          obtain ⟨d, hd'⟩ := Option.ne_none_iff_exists'.mp hb'.1
          have h1 := ht d hd'
          have h2 := ho t h
          simp [hd'] at hto
          refine ⟨by simp [hd'], by simp; omega⟩
        · simp at h'
      | done =>
        refine ⟨by simp; omega, ht, fun t h => ?_, fun a' h' => ?_, fun h' => ?_, fun _ => hd hph⟩
        · simp [hd hph] at h
        · simp at h'
        · simp at h'
    · cases h
  | gate busy =>
    simp only [step] at h
    obtain ⟨hl, ht, ho, hr, hb, hd⟩ := i
    cases hph : st.ph with
    | run a =>
      simp only [hph] at h
      split at h
      · cases h
        refine ⟨by simp, by simp, by simp, fun a' h' => ?_, fun _ => by simp, fun h' => ?_⟩
        · cases busy <;> simp at h' ⊢; omega
        · cases busy <;> simp at h'
      · rename_i hf
        simp [flushNow] at hf
        have hr' := hr a hph
        split at h
        · cases h
          refine ⟨hl, fun d hd' => ht d (fire_sub hd'), ho, fun a' h' => ?_, fun h' => ?_,
            fun h' => ?_⟩
          · simp at h'; subst h'
            refine ⟨Nat.le_refl _, by dsimp only; omega, fun t h => ?_⟩
            have := ho t h; omega
          · simp at h'
          · simp at h'
        · cases h
          refine ⟨hl, fun d hd' => ?_, ho, fun a' h' => ?_, fun _ t h => ?_, fun h' => ?_⟩
          · simp at hd'
            cases htm : st.timer with
            | some d0 => simp [htm] at hd'; subst hd'; exact ht d0 htm
            | none => simp [htm] at hd'; subst hd'; exact arm_bound p hl (by omega)
          · simp at h'
          · have := ho t h
            refine ⟨by simp, by simp; omega⟩
          · simp at h'
    | blocked => simp [hph] at h
    | done => simp [hph] at h
  | wake =>
    simp only [step] at h
    obtain ⟨hl, ht, ho, hr, hb, hd⟩ := i
    cases hph : st.ph with
    | blocked =>
      simp only [hph] at h
      cases h
      refine ⟨hl, fun d hd' => ht d (fire_sub hd'), ho, fun a' h' => ?_, fun h' => ?_,
        fun h' => ?_⟩
      · simp at h'; subst h'
        refine ⟨Nat.le_refl _, by dsimp only; omega, fun t h => (hb hph t h).2⟩
      · simp at h'
      · simp at h'
    | run a => simp [hph] at h
    | done => simp [hph] at h
  | queue w =>
    simp only [step] at h
    obtain ⟨hl, ht, ho, hr, hb, hd⟩ := i
    cases hph : st.ph with
    | run a =>
      simp only [hph] at h
      cases h
      have hr' := hr a hph
      refine ⟨hl, ht, fun t h => ?_, fun a' h' => ?_, fun h' => ?_, fun h' => ?_⟩
      · cases ho' : st.oldest with
        | some t0 => simp [ho'] at h; subst h; exact ho t0 ho'
        | none => simp [ho'] at h; subst h; dsimp only; omega
      · simp at h'; subst h'
        refine ⟨hr'.1, hr'.2.1, fun t h => ?_⟩
        cases ho' : st.oldest with
        | some t0 => simp [ho'] at h; subst h; exact hr'.2.2 t0 ho'
        | none => simp [ho'] at h; subst h; omega
      · simp at h'
      · simp at h'
    | blocked =>
      simp only [hph] at h
      split at h
      · rename_i hw
        simp at hw; subst hw
        cases h
        refine ⟨hl, ht, fun t h => ?_, fun a' h' => ?_, fun _ t h => ?_, fun h' => ?_⟩
        · cases ho' : st.oldest with
          | some t0 => simp [ho'] at h; subst h; exact ho t0 ho'
          | none => simp [ho'] at h; subst h; dsimp only; omega
        · simp at h'
        · refine ⟨by simp, ?_⟩
          cases ho' : st.oldest with
          | some t0 => simp [ho'] at h; subst h; exact (hb hph t0 ho').2
          | none => simp [ho'] at h; subst h; simp; omega
        · simp at h'
      · cases h
    | done => simp [hph] at h
  | stream s' =>
    simp only [step] at h
    split at h
    · cases h
      obtain ⟨hl, ht, ho, hr, hb, hd⟩ := i
      exact ⟨hl, ht, ho, hr, hb, hd⟩
    · cases h
  | exit =>
    simp only [step] at h
    obtain ⟨hl, ht, ho, hr, hb, hd⟩ := i
    cases hph : st.ph with
    | run a =>
      simp only [hph] at h
      cases h
      exact ⟨hl, by simp, by simp, fun a' h' => by simp at h', fun h' => by simp at h',
        fun _ => rfl⟩
    | blocked => simp [hph] at h
    | done => simp [hph] at h
  | rare =>
    simp only [step] at h
    cases h
    obtain ⟨hl, ht, ho, hr, hb, hd⟩ := i
    exact ⟨hl, ht, ho, hr, hb, hd⟩

theorem reach_linv {p : Par} {st : St} (h : Reach p false st) : LInv p st := by
  induction h with
  | init n0 s0 => exact linv_init p n0 s0
  | step e _ hs ih => exact linv_step ih hs

/-- **Part 2.** A value queued at `t` is still pending at no tick past `t + I + M + B`:
interval, plus 1 ms (the timeout's rounding), plus one body. -/
theorem live_bound {p : Par} {st : St} {t : Nat} (h : Reach p false st)
    (ht : st.oldest = some t) : st.now ≤ t + p.I + p.M + p.B := by
  have i := reach_linv h
  cases hph : st.ph with
  | run a => have := i.run a hph; have := this.2.2 t ht; omega
  | blocked => have := i.blk hph t ht; omega
  | done => simp [i.dn hph] at ht

/-- Time can always advance: before the loop ends, a tick is enabled now or after one step
(the gate in `run`, a wake-up in `blocked`). With `live_bound`: a value queued at `t` is sent
at the latest when time reaches `t + I + M + B + 1`, in every run where time diverges. -/
theorem time_progress {p : Par} {silent : Bool} (hB : 0 < p.B) (st : St) (hnd : st.ph ≠ .done) :
    ∃ st1 st2, (st1 = st ∨ ∃ e, step p silent st e = some st1) ∧
      step p silent st1 .tick = some st2 := by
  cases hok : tickOk p st
  · cases hph : st.ph with
    | run a =>
      have : ∃ st1, step p silent st (.gate true) = some st1 ∧ st1.ph = .run st1.now := by
        simp only [step, hph]; split
        · exact ⟨_, rfl, rfl⟩
        · exact ⟨_, rfl, rfl⟩
      obtain ⟨st1, h1, h2⟩ := this
      exact ⟨st1, { st1 with now := st1.now + 1 }, Or.inr ⟨_, h1⟩, by simp [step, tickOk, h2, hB]⟩
    | blocked =>
      exact ⟨{ st with ph := .run st.now, async := false, timer := fire p st },
        { st with ph := .run st.now, async := false, timer := fire p st, now := st.now + 1 },
        Or.inr ⟨.wake, by simp [step, hph]⟩, by simp [step, tickOk, hB]⟩
    | done => exact absurd hph hnd
  · exact ⟨st, { st with now := st.now + 1 }, Or.inl rfl, by simp [step, hok]⟩

/-! ## Part 1: the rate -/

def isGate : Kind → Bool
  | .timed => true
  | .change => true
  | _ => false

def TimedGap (I : Nat) : List (Nat × Kind) → Prop
  | [] => True
  | x :: r => (x.2 = .timed → ∀ y ∈ r, isGate y.2 = true → y.1 + I ≤ x.1) ∧ TimedGap I r

def cnt (k : Kind) : List (Nat × Kind) → Nat
  | [] => 0
  | x :: r => (if x.2 = k then 1 else 0) + cnt k r

structure RInv (p : Par) (st : St) : Prop where
  lastle : st.last ≤ st.now
  logle : ∀ x ∈ st.log, x.1 ≤ st.now
  gatele : ∀ x ∈ st.log, isGate x.2 = true → x.1 ≤ st.last
  gap : TimedGap p.I st.log
  chg : cnt .change st.log + (if st.s = st.lastS then 0 else 1) ≤ st.changes
  fin : cnt .final st.log ≤ (if st.ph = .done then 1 else 0)

theorem rinv_init (p : Par) (n0 s0 : Nat) : RInv p (init n0 s0) where
  lastle := Nat.zero_le _
  logle := by simp [init]
  gatele := by simp [init]
  gap := by simp [init, TimedGap]
  chg := by simp [init, cnt]
  fin := by simp [init, cnt]

theorem rinv_step {p : Par} {silent : Bool} {st st' : St} {e : Ev} (i : RInv p st)
    (h : step p silent st e = some st') : RInv p st' := by
  obtain ⟨hl, hlog, hg, hgap, hc, hf⟩ := i
  cases e with
  | tick =>
    simp only [step] at h
    split at h
    · cases h
      refine ⟨by simp; omega, fun x hx => by have := hlog x hx; simp; omega, hg, hgap, hc, ?_⟩
      simpa using hf
    · cases h
  | gate busy =>
    simp only [step] at h
    cases hph : st.ph with
    | run a =>
      simp only [hph] at h
      split at h
      · rename_i hfl
        cases h
        simp [flushNow] at hfl
        have hf0 : cnt .final st.log = 0 := by simpa [hph] using hf
        refine ⟨by simp, fun x hx => ?_, fun x hx hx' => ?_, ⟨fun hk y hy hy' => ?_, hgap⟩, ?_, ?_⟩
        · simp at hx; rcases hx with hx | hx
          · simp [hx]
          · simpa using hlog x hx
        · simp at hx; rcases hx with hx | hx
          · simp [hx]
          · have := hg x hx hx'; have := hlog x hx; simp; omega
        · have := hg y hy hy'
          simp at hk
          simp; omega
        · simp only [cnt]
          by_cases hI : p.I ≤ st.now - st.last
          · simp [hI]; split at hc <;> omega
          · have : st.s ≠ st.lastS := hfl.resolve_left hI
            simp [hI, this] at hc ⊢; omega
        · by_cases hI : p.I ≤ st.now - st.last <;> cases busy <;> simp [cnt, hf0, hI]
      · split at h
        · cases h
          exact ⟨hl, hlog, hg, hgap, hc, by simpa [hph] using hf⟩
        · cases h
          exact ⟨hl, hlog, hg, hgap, hc, by simpa [hph] using hf⟩
    | blocked => simp [hph] at h
    | done => simp [hph] at h
  | wake =>
    simp only [step] at h
    cases hph : st.ph with
    | blocked =>
      simp only [hph] at h; cases h
      exact ⟨hl, hlog, hg, hgap, hc, by simpa [hph] using hf⟩
    | run a => simp [hph] at h
    | done => simp [hph] at h
  | queue w =>
    simp only [step] at h
    cases hph : st.ph with
    | run a =>
      simp only [hph] at h; cases h
      exact ⟨hl, hlog, hg, hgap, hc, by simpa [hph] using hf⟩
    | blocked =>
      simp only [hph] at h
      split at h
      · cases h; exact ⟨hl, hlog, hg, hgap, hc, by simpa [hph] using hf⟩
      · cases h
    | done => simp [hph] at h
  | stream s' =>
    simp only [step] at h
    split at h
    · rename_i hs
      cases h
      refine ⟨hl, hlog, hg, hgap, ?_, hf⟩
      simp only
      split at hc <;> split <;> omega
    · cases h
  | exit =>
    simp only [step] at h
    cases hph : st.ph with
    | run a =>
      simp only [hph] at h; cases h
      have hf0 : cnt .final st.log = 0 := by simpa [hph] using hf
      refine ⟨hl, fun x hx => ?_, fun x hx hx' => ?_, ⟨(fun hk => by simp at hk), hgap⟩, ?_, ?_⟩
      · simp at hx; rcases hx with hx | hx
        · simp [hx]
        · exact hlog x hx
      · simp at hx; rcases hx with hx | hx
        · simp [hx, isGate] at hx'
        · exact hg x hx hx'
      · simpa [cnt] using hc
      · simp [cnt, hf0]
    | blocked => simp [hph] at h
    | done => simp [hph] at h
  | rare =>
    simp only [step] at h
    cases h
    refine ⟨hl, fun x hx => ?_, fun x hx hx' => ?_, ⟨(fun hk => by simp at hk), hgap⟩, ?_, ?_⟩
    · simp at hx; rcases hx with hx | hx
      · simp [hx]
      · exact hlog x hx
    · simp at hx; rcases hx with hx | hx
      · simp [hx, isGate] at hx'
      · exact hg x hx hx'
    · simpa [cnt] using hc
    · simpa [cnt] using hf

theorem reach_rinv {p : Par} {silent : Bool} {st : St} (h : Reach p silent st) : RInv p st := by
  induction h with
  | init n0 s0 => exact rinv_init p n0 s0
  | step e _ hs ih => exact rinv_step ih hs

/-- Times, newest first, each at least `I` after every later one in the list. -/
def Spread (I : Nat) : List Nat → Prop
  | [] => True
  | x :: r => (∀ y ∈ r, y + I ≤ x) ∧ Spread I r

theorem spread_head {I a : Nat} : ∀ {x : Nat} {r : List Nat}, Spread I (x :: r) →
    (∀ y ∈ x :: r, a ≤ y) → a + r.length * I ≤ x
  | x, [], _, ha => by simpa using ha x (by simp)
  | x, y :: r, ⟨hx, hs⟩, ha => by
    have ih := spread_head (x := y) (r := r) hs (fun z hz => ha z (by simp [hz]))
    have := hx y (by simp)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem spread_len {I a b : Nat} (hI : 0 < I) {l : List Nat} (hs : Spread I l)
    (hab : ∀ y ∈ l, a ≤ y ∧ y ≤ b) : l.length ≤ (b - a) / I + 1 := by
  cases l with
  | nil => simp
  | cons x r =>
    have h1 := spread_head hs (fun y hy => (hab y hy).1)
    have h2 := (hab x (by simp)).2
    have h3 : r.length * I ≤ b - a := by omega
    have h4 : r.length ≤ (b - a) / I := (Nat.le_div_iff_mul_le hI).mpr h3
    simp; omega

def inWin (a b : Nat) (x : Nat × Kind) : Bool := x.2 == .timed && decide (a ≤ x.1) && decide (x.1 ≤ b)

theorem gap_spread {I a b : Nat} : ∀ {l : List (Nat × Kind)}, TimedGap I l →
    Spread I ((l.filter (inWin a b)).map (·.1))
  | [], _ => by simp [Spread]
  | x :: r, ⟨hx, hr⟩ => by
    have ih := gap_spread (a := a) (b := b) hr
    simp only [List.filter_cons]
    split
    · rename_i hw
      simp only [List.map_cons, Spread]
      refine ⟨fun y hy => ?_, ih⟩
      simp only [List.mem_map, List.mem_filter] at hy
      obtain ⟨z, ⟨hz, hzw⟩, rfl⟩ := hy
      simp [inWin] at hw hzw
      exact hx hw.1.1 z hz (by simp [isGate, hzw.1.1])
    · exact ih

theorem cnt_eq_filter (k : Kind) : ∀ l : List (Nat × Kind), cnt k l = (l.filter (·.2 == k)).length
  | [] => rfl
  | x :: r => by
    simp only [cnt, List.filter_cons, cnt_eq_filter k r]
    by_cases hk : x.2 = k <;> simp [hk]; omega

/-- **Part 1.** In any reachable state, whatever the wake-ups (timers, sockets, offers,
`uv_async` from `tell`), and in any window `[a, b]`: at most `(b - a) / I + 1` timed flushes,
change flushes at most the streaming changes, at most one final flush. Only `gate`, `exit` and
`rare` (notifyDeviceState, the handshake) write. -/
theorem rate_bound {p : Par} {silent : Bool} {st : St} (hI : 0 < p.I) (h : Reach p silent st)
    (a b : Nat) :
    (st.log.filter (inWin a b)).length ≤ (b - a) / p.I + 1 ∧
    (st.log.filter (·.2 == .change)).length ≤ st.changes ∧
    (st.log.filter (·.2 == .final)).length ≤ 1 := by
  have i := reach_rinv h
  refine ⟨?_, ?_, ?_⟩
  · have hs := gap_spread (a := a) (b := b) i.gap
    have := spread_len hI hs (fun y hy => by
      simp only [List.mem_map, List.mem_filter] at hy
      obtain ⟨z, ⟨_, hz⟩, rfl⟩ := hy
      simp [inWin] at hz; exact ⟨hz.1.2, hz.2⟩)
    simpa using this
  · have := i.chg; rw [← cnt_eq_filter]; split at this <;> omega
  · have := i.fin; rw [← cnt_eq_filter]; split at this <;> omega

/-! ## Part 3: final values -/

/-- A gate with a changed streaming state (end of stream: Streaming → EndOfStreaming → Idle)
writes, whatever `sincePreLoop`, and leaves nothing pending. -/
theorem change_flushes {p : Par} {silent : Bool} {st : St} {a : Nat} (busy : Bool)
    (hph : st.ph = .run a) (hs : st.s ≠ st.lastS) :
    ∃ st', step p silent st (.gate busy) = some st' ∧ st'.oldest = none ∧
      st'.log.head? = some (st.now, if p.I ≤ st.now - st.last then .timed else .change) := by
  simp [step, hph, flushNow, hs]

/-- Leaving the loop (Stop, quit) writes everything. -/
theorem exit_flushes {p : Par} {silent : Bool} {st : St} {a : Nat} (hph : st.ph = .run a) :
    ∃ st', step p silent st .exit = some st' ∧ st'.oldest = none ∧ st'.timer = none ∧
      st'.log.head? = some (st.now, .final) := by
  simp [step, hph]

/-! ## Scenarios -/

/-- 3 ms interval, 10 ticks per ms, bodies of up to 5 ticks. -/
def p0 : Par := { I := 30, M := 10, B := 5 }

def ticks (n : Nat) : List Ev := List.replicate n .tick

/-- Flush at 35, a value queued at 35 (with `uv_async`), the body ends at 39: the gate skips
(`sincePreLoop` = 4 < 30) and arms the timer for `floor(3.9) + 26/10 + 1 = 6` ms. It fires at
tick 60, before `last + I = 65`: the gate skips again and re-arms for ms 7; the value goes out
at 70 = 35 + I + 5 ≤ 35 + I + M + B. -/
def earlyEvs : List Ev :=
  [.gate false, .queue true, .wake] ++ ticks 4 ++ [.gate false] ++ ticks 21 ++
  [.wake, .gate false] ++ ticks 10 ++ [.wake, .gate false]

theorem early_armed :
    ((run p0 false (init 35 0) ([.gate false, .queue true, .wake] ++ ticks 4 ++ [.gate false])).map
      (fun st => (st.now, st.timer, st.oldest))) = some (39, some 6, some 35) := by decide

theorem early_fire_skips :
    ((run p0 false (init 35 0) ([.gate false, .queue true, .wake] ++ ticks 4 ++ [.gate false] ++
      ticks 21 ++ [.wake, .gate false])).map (fun st => (st.now, st.timer, st.oldest, st.log))) =
      some (60, some 7, some 35, [(35, .timed)]) := by decide

/-- While blocked, time cannot pass the due timer: the loop must wake at tick 60. -/
theorem early_due_forces_wake :
    ((run p0 false (init 35 0) ([.gate false, .queue true, .wake] ++ ticks 4 ++ [.gate false] ++
      ticks 21 ++ [.tick]))) = none := by decide

theorem early_fire :
    ((run p0 false (init 35 0) earlyEvs).map (fun st => (st.now, st.oldest, st.log))) =
      some (70, none, [(70, .timed), (35, .timed)]) := by decide

/-- A busy iteration skips with no timer; the device then goes idle: the next (waiting) gate
arms the timer. -/
theorem busy_then_idle :
    ((run p0 false (init 35 0) ([.gate true, .queue false, .tick, .gate true, .tick, .gate false]))
      |>.map (fun st => (st.ph, st.timer, st.oldest))) =
      some (.blocked, some (3 + 2 + 1), some 35) := by decide

theorem run_ticks {p : Par} {silent : Bool} :
    ∀ (n : Nat) (st : St),
      run p silent { st with ph := .blocked, async := false, timer := none } (ticks n) =
        some { st with ph := .blocked, async := false, timer := none, now := st.now + n }
  | 0, st => by simp [ticks, run]
  | n + 1, st => by
    have ih := run_ticks (p := p) (silent := silent) n { st with now := st.now + 1 }
    simp only [ticks] at ih ⊢
    simp only [List.replicate_succ, run, step, tickOk, Bool.not_false, Bool.true_and, ite_true,
      Option.bind_some]
    rw [ih]; simp; omega

/-- Pre-existing, not from b30c2125d579: with `silent` (another thread queues into the
`Monitoring` buffer without a wake-up), a value queued just after a flush stays pending for any
number of ticks. -/
theorem silent_stuck (p : Par) (K : Nat) (hI : p.I ≤ 1) :
    ∃ st, Reach p true st ∧ st.oldest = some 1 ∧ st.now = 1 + K := by
  let st0 : St := { init 1 0 with last := 1, oldest := some 1, log := [(1, .timed)] }
  have h1 : run p true (init 1 0) [.gate false, .queue false] =
      some { st0 with ph := .blocked, async := false, timer := none } := by
    simp [st0, run, step, init, flushNow, hI]
  have h2 := run_ticks (p := p) (silent := true) K st0
  exact ⟨_, reach_run (reach_run (Reach.init 1 0) h1) h2, rfl, rfl⟩

/-! ## Part 4: the reader's quota -/

/-- `cons n`: consumptions done by tick `n` (monotone); `seen n`: those the driver has seen.
With every consumption seen within `D` (`live_bound`, `D = I + M + B`), the driver's view of
what is in flight exceeds the truth by at most the consumptions of the last `D` ticks. -/
theorem quota_held_back (cons seen : Nat → Nat) (D n offered : Nat)
    (hseen : cons (n - D) ≤ seen n) (hle : seen n ≤ cons n) :
    offered - seen n ≤ (offered - cons n) + (cons n - cons (n - D)) := by
  omega

/-- No deadlock: once the consumers are idle (from `t0`) and the true slack is positive
(`offered - cons t0 < Q`), the driver sees the slack from `t0 + D` on, so it offers again. -/
theorem quota_no_deadlock (cons seen : Nat → Nat) (Q offered D t0 : Nat)
    (hidle : ∀ n, t0 ≤ n → cons n = cons t0) (hseen : ∀ n, cons (n - D) ≤ seen n)
    (hslack : offered - cons t0 < Q) : ∀ n, t0 + D ≤ n → offered - seen n < Q := by
  intro n hn
  have h1 := hidle (n - D) (by omega)
  have h2 := hseen n
  omega

end DPL.MetricsGate
