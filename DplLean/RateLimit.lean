/-!
# Rate limiting of the AOD reader: the driver's resource offers

Source of truth: O2 remote/dev 11fe3eaa3744 ("before") and the same with
AliceO2Group/AliceO2 #16324 (13e8aa994042, "after"). Read-only copies of the C++ are in
~/src/data/dplrate-20261211/.

**Current (remote/dev 6d11296827de, 2026-12-12).** #16324 is merged as 8d804ce4c732; its
diff is byte-identical to the analysed 13e8aa994042 (the recompute at the top of
`offerResources`, ArrowSupport.cxx:148-151; `offerResources` is :130-243, the end-of-call
recompute :238, the two calls :509-513 (timeslices) and :515-519 (shared memory)). So the
current driver is `Version.current = .after`. #16335 (merged as 6d11296827de) changed the
timeslice call's offerConsumed to Σ `timeslices-started` (:510): in `TS` that is
`fix = true` (`RS.pr_is_fix`), so **current = `.after` with `fix = true`**; the
description of the snapshot below (offerConsumed = Σ `consumed-timeframes`) and
`fix = false` are historical. `Version.before` and `fix = false` are kept: they document
the stall of #16324 and F2/F3 (`RateFindings`). Named theorems for the current code:
`DplLean.Current`.

## What the C++ does

Driver side, Framework/Core/src/ArrowSupport.cxx, `ArrowSupport::arrowBackendSpec()`
`.metricHandling`:

* runs from `ControlWebSocketHandler::endChunk` (src/ControlWebSocketHandler.cxx), i.e.
  once for every chunk of websocket frames from one device that contained a metric. No
  metric, no callback: there is no timer.
* sums, over all devices, the latest value of `df-sent`, `consumed-timeframes`,
  `expired-timeframes`, `timeslices-started`, `-expired`, `-done`, `arrow-bytes-created/
  -destroyed`, `-expired` and `shm-offer-bytes-consumed`;
* calls `offerResources` twice:
  - timeslices: `ResourceSpec{maxAvailable = --timeframes-rate-limit (default readers *
    pipelineLength), maxQuantum = 1, minQuantum = 1, metricOfferScaleFactor = 1,
    api = "/timeslice-offer {}"}`, with
    offerConsumed = Σ `consumed-timeframes` (historical; Σ `timeslices-started` since
    #16335, 6d11296827de), offerExpired = Σ `timeslices-expired`,
    acquired = Σ `timeslices-started`, disposed = Σ `timeslices-done`;
  - shared memory: `ResourceSpec{maxAvailable = aod-memory-rate-limit / 1e6 (default
    readers * 2000) MB, maxQuantum = 100, minQuantum = 50, metricOfferScaleFactor =
    1000000, api = "/shm-offer {}"}`, with offerConsumed = Σ `shm-offer-bytes-consumed`,
    offerExpired = Σ `arrow-bytes-expired`, acquired = Σ `arrow-bytes-created`,
    disposed = Σ `arrow-bytes-destroyed`.

Who reports what (device side):

* `timeslices-started`: the reader, `Add 1` per timeframe read
  (AnalysisSupport/src/AODJAlienReaderHelpers.cxx, after `finishTimeFrame`).
* `consumed-timeframes` *and* `timeslices-done`: only the injected dummy sink
  (src/CommonDataProcessors.cxx `getDummySink` / `getScheduledDummySink`), both `Set` to
  its oldest possible output timeslice, i.e. the number of timeframes done (in order).
  The reader sets `consumed-timeframes` to 0 at start. So for the timeslice resource
  **offerConsumed = disposed = timeframes done**. The reader's real count of consumed
  timeslice offers, `timeslice-offer-number-consumed` (`reportConsumedOffer` in
  src/DataProcessingDevice.cxx `run_completion`), is published but not read by the driver.
* `timeslices-expired` / `arrow-bytes-expired`: what is left in an offer that expires
  (`ComputingQuotaEvaluator::handleExpired`, offers live `runtime = 10000` ms).
* `shm-offer-bytes-consumed`: `min(bytesSent, offer.sharedMemory)` taken from the
  reader's offers when it sends (src/DataProcessor.cxx `disposeResources`).
* `arrow-bytes-destroyed`: every non-forwarding consumer of an Arrow message
  (ArrowSupport.cxx `.postDispatching`).
* Metrics are published by `flushMetrics` in the `preLoop` of each device loop
  iteration (src/CommonServices.cxx), so they reach the driver some time after the event,
  independently per device, and an idle device sends nothing.

Reader side: the driver's `/timeslice-offer N` and `/shm-offer N` (MB) messages are
queued by `DevicesManager::queueMessage`, parsed in src/WSDriverClient.cxx into
`DeviceState::pendingOffers`, moved into `ComputingQuotaEvaluator` by `updateOffers` in
the run loop, and a computation of internal-dpl-aod-reader is only scheduled when
`selectOffer` with `rateLimitedSharedMemoryBoundTask(.., 100000000, 1)`
(src/ResourcePolicy.cxx) finds ≥ 100 MB and ≥ 1 timeslice
(src/DataProcessingDevice.cxx: `if (enough)`). After the reader ran, one timeslice is
taken from its offers (`wrapWithTimesliceConsumption`) and the offer is disposed.

## What is modelled here

* `offerResources` exactly (loop, break, skip of inactive / non-reader devices,
  `possibleOffer`, `lastDeviceOffered` round robin, the end-of-call recompute, truncating
  `/` as `Int.tdiv`), for both versions (`Version.before` / `.after`). Signpost logging
  and `ResourceStats` are left out (they only steer logging).
* A small system for the timeslice resource (`TS`): one reader, the dummy sink, and one
  other device; offers in transit to the reader, offers held by it, timeframes read and
  done, offer expiry, and the per-device metric messages as FIFO queues which the driver
  processes one at a time, in any interleaving between devices (so the driver acts on
  stale values). `fix = true` was a candidate variant which uses the reader's
  consumed-offer count instead of `consumed-timeframes`; in `TS` it coincides with
  #16335 (Σ `timeslices-started`), which is now the C++ (6d11296827de).
-/

namespace DPL.RL

/-- `ResourceSpec` (ArrowSupport.cxx); `scale` is `metricOfferScaleFactor`. -/
structure ResourceSpec where
  maxAvailable : Int
  maxQuantum : Int
  minQuantum : Int
  scale : Int
deriving DecidableEq, Repr

/-- `ResourceState` (ArrowSupport.cxx). -/
structure ResourceState where
  available : Int
  offered : Int
  lastDeviceOffered : Nat
deriving DecidableEq, Repr

/-- The four metric sums passed to `offerResources`. -/
structure Snap where
  consumed : Int  -- offerConsumedCurrentValue
  expired : Int   -- offerExpiredCurrentValue
  acquired : Int  -- acquiredResourceCurrentValue
  disposed : Int  -- disposedResourceCurrentValue
deriving DecidableEq, Repr

/-- What `offerResources` looks at in `DeviceInfo` / `DeviceSpec`. -/
structure DevInfo where
  active : Bool
  readyToQuit : Bool
  reader : Bool  -- specs[candidate].name == "internal-dpl-aod-reader"
deriving DecidableEq, Repr

def DevInfo.eligible (d : DevInfo) : Bool := d.active && !d.readyToQuit && d.reader

/-- The end-of-function recompute of `offerResources` (and, after #16324, also its first
statement): `maxAvailable + (disposed - acquired) / scale - (offered - (expired +
consumed) / scale)`, with C++ truncating division. -/
def budget (sp : ResourceSpec) (offered : Int) (m : Snap) : Int :=
  sp.maxAvailable + Int.tdiv (m.disposed - m.acquired) sp.scale
    - (offered - Int.tdiv (m.expired + m.consumed) sp.scale)

/-- `before`: remote/dev 11fe3eaa3744, **historical** (the loop starts from the previous
call's availability). `after`: #16324, merged as 8d804ce4c732, the current code. -/
inductive Version | before | after
deriving DecidableEq, Repr

/-- `offerResources` on remote/dev 6d11296827de. -/
abbrev Version.current : Version := .after

/-- The timeslice snapshot on remote/dev 6d11296827de (#16335): `fix = true`. -/
abbrev currentFix : Bool := true

/-- Local state of the `for (di ...)` loop. -/
structure Loop where
  available : Int
  offered : Int
  possibleOffer : Int
  lastCandidate : Option Nat
  offers : List (Nat × Int)  -- (device, quantity), in the order queueMessage is called
  stopped : Bool             -- `break` was taken
deriving DecidableEq, Repr

/-- One iteration of the loop of `offerResources`. -/
def loopBody (sp : ResourceSpec) (devs : List DevInfo) (ldo : Nat) (acc : Loop) (di : Nat) : Loop :=
  if acc.stopped then acc
  else if acc.available < acc.possibleOffer then { acc with stopped := true }
  else
    match devs[(ldo + di) % devs.length]? with
    | none => acc
    | some d =>
      if d.eligible then
        { acc with possibleOffer := min sp.maxQuantum acc.available,
                   available := acc.available - min sp.maxQuantum acc.available,
                   offered := acc.offered + min sp.maxQuantum acc.available,
                   lastCandidate := some ((ldo + di) % devs.length),
                   offers := acc.offers ++ [((ldo + di) % devs.length, min sp.maxQuantum acc.available)] }
      else acc

/-- `resourceState.available` when the loop starts. -/
def startAvail (v : Version) (sp : ResourceSpec) (st : ResourceState) (m : Snap) : Int :=
  match v with
  | .before => st.available
  | .after => budget sp st.offered m

def loopInit (v : Version) (sp : ResourceSpec) (st : ResourceState) (m : Snap) : Loop :=
  { available := startAvail v sp st m, offered := st.offered, possibleOffer := sp.minQuantum,
    lastCandidate := none, offers := [], stopped := false }

def runLoop (v : Version) (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap) : Loop :=
  (List.range devs.length).foldl (loopBody sp devs st.lastDeviceOffered) (loopInit v sp st m)

/-- `offerResources`: the new state and the offers sent. -/
def offerResources (v : Version) (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState)
    (m : Snap) : ResourceState × List (Nat × Int) :=
  let acc := runLoop v sp devs st m
  ({ available := budget sp acc.offered m, offered := acc.offered,
     lastDeviceOffered := match acc.lastCandidate with
       | some c => c + 1
       | none => st.lastDeviceOffered },
   acc.offers)

def sumQ : List (Nat × Int) → Int
  | [] => 0
  | x :: t => x.2 + sumQ t

theorem sumQ_append (l l' : List (Nat × Int)) : sumQ (l ++ l') = sumQ l + sumQ l' := by
  induction l with
  | nil => simp [sumQ]
  | cons x t ih => simp [sumQ, ih]; omega

/-! ## The loop -/

/-- The loop invariant. -/
structure LoopInv (sp : ResourceSpec) (devs : List DevInfo) (A0 O0 : Int) (acc : Loop) : Prop where
  conserve : acc.available + acc.offered = A0 + O0
  po : sp.minQuantum ≤ acc.possibleOffer
  nonneg : acc.offers ≠ [] → 0 ≤ acc.available
  sum : sumQ acc.offers = acc.offered - O0
  each : ∀ x ∈ acc.offers, (∃ d, devs[x.1]? = some d ∧ d.eligible = true) ∧
           sp.minQuantum ≤ x.2 ∧ x.2 ≤ sp.maxQuantum
  last : acc.lastCandidate = acc.offers.getLast?.map Prod.fst

theorem foldl_inv {α β : Type} (f : β → α → β) (P : β → Prop) (h : ∀ b a, P b → P (f b a)) :
    ∀ (l : List α) (b : β), P b → P (l.foldl f b)
  | [], _, hb => hb
  | a :: l, b, hb => foldl_inv f P h l (f b a) (h b a hb)

theorem loopBody_inv {sp : ResourceSpec} {devs : List DevInfo} {ldo : Nat} {A0 O0 : Int}
    (hq : sp.minQuantum ≤ sp.maxQuantum) (acc : Loop) (di : Nat)
    (h : LoopInv sp devs A0 O0 acc) : LoopInv sp devs A0 O0 (loopBody sp devs ldo acc di) := by
  unfold loopBody
  split
  · exact h
  split
  · exact { conserve := h.conserve, po := h.po, nonneg := h.nonneg, sum := h.sum,
            each := h.each, last := h.last }
  rename_i _ hlt
  split
  · exact h
  rename_i d hd
  split
  · rename_i he
    have hge : acc.possibleOffer ≤ acc.available := Int.not_lt.mp hlt
    have h1 := h.conserve
    have h2 := h.po
    have h3 := h.sum
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only; omega
    · simp only; omega
    · intro _; simp only; omega
    · simp only [sumQ_append, sumQ]; omega
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.each x hx
      · refine ⟨⟨d, hd, he⟩, ?_, ?_⟩ <;> simp only <;> omega
    · simp
  · exact h

theorem runLoop_inv (v : Version) (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState)
    (m : Snap) (hq : sp.minQuantum ≤ sp.maxQuantum) :
    LoopInv sp devs (startAvail v sp st m) st.offered (runLoop v sp devs st m) := by
  unfold runLoop
  apply foldl_inv _ _ (fun b a hb => loopBody_inv hq b a hb)
  exact ⟨by simp [loopInit], by simp [loopInit], by simp [loopInit], by simp [loopInit, sumQ],
         by simp [loopInit], by simp [loopInit]⟩

/-! ## Theorems about one call of `offerResources` (both versions) -/

section OneCall
variable (v : Version) (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap)

/-- Offers only go to active reader devices, and each is between minQuantum and
maxQuantum (both versions). -/
theorem offers_eligible_quantum (hq : sp.minQuantum ≤ sp.maxQuantum) :
    ∀ x ∈ (offerResources v sp devs st m).2,
      (∃ d, devs[x.1]? = some d ∧ d.eligible = true) ∧
      sp.minQuantum ≤ x.2 ∧ x.2 ≤ sp.maxQuantum :=
  (runLoop_inv v sp devs st m hq).each

/-- `offered` is increased by exactly what was sent (no offer is lost from, or
counted twice in, `resourceState.offered`). -/
theorem offered_accounting (hq : sp.minQuantum ≤ sp.maxQuantum) :
    (offerResources v sp devs st m).1.offered = st.offered + sumQ (offerResources v sp devs st m).2 := by
  have := (runLoop_inv v sp devs st m hq).sum
  simp only [offerResources]; omega

/-- What is sent in one call never exceeds the availability the loop started from
(both versions; `startAvail` is the stale value before #16324). -/
theorem sent_le_start (hq : sp.minQuantum ≤ sp.maxQuantum) :
    (offerResources v sp devs st m).2 ≠ [] →
      sumQ (offerResources v sp devs st m).2 ≤ startAvail v sp st m := by
  intro hne
  have h := runLoop_inv v sp devs st m hq
  simp only [offerResources] at hne ⊢
  have := h.nonneg hne
  have := h.conserve
  have := h.sum
  omega

theorem sent_nonneg (hq : sp.minQuantum ≤ sp.maxQuantum) (h0 : 0 ≤ sp.minQuantum) :
    0 ≤ sumQ (offerResources v sp devs st m).2 := by
  have h := (runLoop_inv v sp devs st m hq).each
  simp only [offerResources] at h ⊢
  generalize (runLoop v sp devs st m).offers = l at h
  induction l with
  | nil => simp [sumQ]
  | cons x t ih =>
    have hx := (h x (by simp)).2.1
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [sumQ]; omega

/-- The end-of-function recompute. -/
theorem end_available :
    (offerResources v sp devs st m).1.available = budget sp (offerResources v sp devs st m).1.offered m := rfl

/-- Round robin: the next call starts after the last device that got an offer. -/
theorem lastDeviceOffered_next (hq : sp.minQuantum ≤ sp.maxQuantum) :
    (offerResources v sp devs st m).1.lastDeviceOffered =
      match (offerResources v sp devs st m).2.getLast? with
      | some x => x.1 + 1
      | none => st.lastDeviceOffered := by
  have h := (runLoop_inv v sp devs st m hq).last
  simp only [offerResources]
  rw [h]
  cases (runLoop v sp devs st m).offers.getLast? <;> rfl

end OneCall

theorem budget_sub (sp : ResourceSpec) (o k : Int) (m : Snap) :
    budget sp (o + k) m = budget sp o m - k := by
  unfold budget; omega

/-- **Review point (#16324).** After the patch, the end-of-function recompute equals the
value the loop left in `resourceState.available`: the snapshot does not change during
the call, so the recompute only re-subtracts what the loop subtracted. The final
recompute (and `unusedOfferedResource`) is therefore redundant in the patched code. -/
theorem after_end_eq_loop (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap)
    (hq : sp.minQuantum ≤ sp.maxQuantum) :
    (offerResources .after sp devs st m).1.available = (runLoop .after sp devs st m).available := by
  have h := (runLoop_inv .after sp devs st m hq).conserve
  simp only [offerResources, startAvail] at h ⊢
  have e : (runLoop .after sp devs st m).offered =
      st.offered + ((runLoop .after sp devs st m).offered - st.offered) := by omega
  rw [e, budget_sub]; omega

/-- A state is consistent with a snapshot when `available` is the budget of that
snapshot. Every call leaves the state consistent with the snapshot it was given. -/
def Consistent (sp : ResourceSpec) (st : ResourceState) (m : Snap) : Prop :=
  st.available = budget sp st.offered m

theorem consistent_after_call (v : Version) (sp : ResourceSpec) (devs : List DevInfo)
    (st : ResourceState) (m : Snap) : Consistent sp (offerResources v sp devs st m).1 m := rfl

/-- The patch only changes behaviour when the snapshot changed since the previous call:
on a consistent state both versions do exactly the same. -/
theorem versions_agree_on_consistent (sp : ResourceSpec) (devs : List DevInfo)
    (st : ResourceState) (m : Snap) (h : Consistent sp st m) :
    offerResources .before sp devs st m = offerResources .after sp devs st m := by
  have : startAvail .before sp st m = startAvail .after sp st m := by
    simp [startAvail]; exact h
  simp only [offerResources, runLoop, loopInit, this]

/-- Before the patch the loop starts from the budget of the *previous* snapshot: for a
state left by a call with snapshot `m₀`, the next call with snapshot `m₁` starts from
`budget m₀`, whatever `m₁` says. -/
theorem before_uses_previous (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState)
    (m₀ m₁ : Snap) :
    startAvail .before sp (offerResources .before sp devs st m₀).1 m₁ =
      budget sp (offerResources .before sp devs st m₀).1.offered m₀ := rfl

/-- Repeated calls with the same snapshot (metrics which did not change). -/
def repeatCalls (v : Version) (sp : ResourceSpec) (devs : List DevInfo) (m : Snap) :
    Nat → ResourceState → ResourceState
  | 0, st => st
  | n + 1, st => repeatCalls v sp devs m n (offerResources v sp devs st m).1

/-- **No double offer.** However many calls see the same snapshot, the total offered
in them is at most what that snapshot made available (both versions, starting from a
state consistent with the snapshot, e.g. any state after one call with it). -/
theorem no_double_offer (v : Version) (sp : ResourceSpec) (devs : List DevInfo) (m : Snap)
    (hq : sp.minQuantum ≤ sp.maxQuantum) (h0 : 0 ≤ sp.minQuantum) :
    ∀ n st, Consistent sp st m →
      (repeatCalls v sp devs m n st).offered - st.offered ≤ max 0 st.available ∧
      Consistent sp (repeatCalls v sp devs m n st) m ∧
      (repeatCalls v sp devs m n st).available =
        st.available - ((repeatCalls v sp devs m n st).offered - st.offered) := by
  intro n
  induction n with
  | zero => intro st h; simp only [repeatCalls]; exact ⟨by omega, h, by omega⟩
  | succ n ih =>
    intro st h
    simp only [repeatCalls]
    have hc := consistent_after_call v sp devs st m
    obtain ⟨i1, i2, i3⟩ := ih _ hc
    refine ⟨?_, i2, ?_⟩
    · have hs := sent_le_start v sp devs st m hq
      have hn := sent_nonneg v sp devs st m hq h0
      have ha := offered_accounting v sp devs st m hq
      have hst : startAvail v sp st m = st.available := by
        cases v <;> simp [startAvail]; exact h.symm
      rw [hst] at hs
      have hb : (offerResources v sp devs st m).1.available = st.available -
          sumQ (offerResources v sp devs st m).2 := by
        rw [hc, ha, budget_sub, ← h]
      by_cases he : (offerResources v sp devs st m).2 = []
      · rw [he] at ha hb; simp [sumQ] at ha hb; omega
      · have := hs he; omega
    · have ha := offered_accounting v sp devs st m hq
      have hb : (offerResources v sp devs st m).1.available = st.available -
          sumQ (offerResources v sp devs st m).2 := by
        rw [hc, ha, budget_sub, ← h]
      omega

/-! ## The exact invariant with the integer division (shared memory)

`budget ≥ 0` after a call that sent an offer reads, in MB,
`offered - (expired + consumed) / 1e6 ≤ maxAvailable - (created - destroyed) / 1e6`
with truncating division. In bytes (`s = metricOfferScaleFactor`), whenever
`expired + consumed ≥ 0` (whatever the sign of `created - destroyed` the driver sees):
`s * offered - (expired + consumed) + (created - destroyed) < s * (maxAvailable + 1)`,
i.e. the snapshot's unused offers plus memory in use stay below the limit plus one unit
(the truncation drops up to `s - 1` bytes of in-use memory and rounds the unused offer
up, never the other way round). -/

theorem mul_tdiv_le_of_nonneg {x k : Int} (hx : 0 ≤ x) (hk : 0 < k) : k * Int.tdiv x k ≤ x := by
  rw [Int.tdiv_eq_ediv]
  simp only [hx, true_or, ite_true, Int.add_zero]
  exact Int.mul_ediv_self_le (Int.ne_of_gt hk)

theorem gate_bytes (sp : ResourceSpec) (o : Int) (m : Snap) (hs : 0 < sp.scale)
    (hb : 0 ≤ m.expired + m.consumed)
    (hg : 0 ≤ budget sp o m) :
    sp.scale * o - (m.expired + m.consumed) + (m.acquired - m.disposed) <
      sp.scale * (sp.maxAvailable + 1) := by
  unfold budget at hg
  have hneg : m.disposed - m.acquired = -(m.acquired - m.disposed) := by omega
  rw [hneg, Int.neg_tdiv] at hg
  have h1 := mul_tdiv_le_of_nonneg hb hs
  have h2 := @Int.lt_mul_tdiv_self_add (m.acquired - m.disposed) sp.scale hs
  have h3 : 0 ≤ sp.scale * (sp.maxAvailable - Int.tdiv (m.acquired - m.disposed) sp.scale - o +
      Int.tdiv (m.expired + m.consumed) sp.scale) :=
    Int.mul_nonneg (Int.le_of_lt hs) (by omega)
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one] at h3 ⊢
  omega

/-- After the patch, a call that sent an offer leaves the gate satisfied for its own
snapshot (before the patch this holds for the previous snapshot only, see
`before_uses_previous`). -/
theorem after_gate (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap)
    (hq : sp.minQuantum ≤ sp.maxQuantum) (hne : (offerResources .after sp devs st m).2 ≠ []) :
    0 ≤ budget sp (offerResources .after sp devs st m).1.offered m := by
  have h := runLoop_inv .after sp devs st m hq
  rw [← end_available, after_end_eq_loop sp devs st m hq]
  exact h.nonneg hne

/-! ## The timeslice system -/

/-- The timeslice `ResourceSpec` for `--timeframes-rate-limit L`. -/
def tsSpec (L : Int) : ResourceSpec := { maxAvailable := L, maxQuantum := 1, minQuantum := 1, scale := 1 }

/-- Device 0 is the reader, 1 the dummy sink, 2 any other task. -/
def tsDevs : List DevInfo :=
  [⟨true, false, true⟩, ⟨true, false, false⟩, ⟨true, false, false⟩]

structure TS where
  rs : ResourceState
  -- truth
  started : Int        -- reader's timeslices-started (timeframes read)
  done : Int           -- sink's oldest possible output (= timeframes done, in order)
  expired : Int        -- reader's totalExpiredTimeslices
  held : Int           -- timeslices in the reader's valid offers (ComputingQuotaEvaluator)
  transit : List Int   -- "/timeslice-offer N" queued by the driver, not yet in the evaluator
  -- metric messages not yet processed by the driver (FIFO per device)
  rq : List (Int × Int)  -- reader: (timeslices-started, timeslices-expired)
  sq : List Int          -- sink: consumed-timeframes = timeslices-done
  oq : Nat               -- other devices: metrics which change nothing here
  -- latest values the driver has processed
  seenStarted : Int
  seenExpired : Int
  seenDone : Int
deriving DecidableEq, Repr

def TS.init (L : Int) : TS :=
  { rs := { available := L, offered := 0, lastDeviceOffered := 0 },
    started := 0, done := 0, expired := 0, held := 0, transit := [],
    rq := [], sq := [], oq := 0, seenStarted := 0, seenExpired := 0, seenDone := 0 }

/-- The snapshot passed for the timeslice resource. `fix = false` is the C++ before
#16335 (**historical**): offerConsumed = Σ consumed-timeframes = what the sink reports as
done. `fix = true` uses the reader's started count (in `TS` = its consumed-offer count):
that is #16335, merged as 6d11296827de, the current code (`RS.pr_is_fix`). -/
def TS.snap (fix : Bool) (s : TS) : Snap :=
  { consumed := if fix then s.seenStarted else s.seenDone, expired := s.seenExpired,
    acquired := s.seenStarted, disposed := s.seenDone }

/-- The driver's callback for the timeslice resource. -/
def TS.callback (v : Version) (fix : Bool) (L : Int) (s : TS) : TS :=
  let r := offerResources v (tsSpec L) tsDevs s.rs (s.snap fix)
  { s with rs := r.1, transit := s.transit ++ r.2.map Prod.snd }

inductive Ev
  | deliverReader  -- the driver processes the oldest pending reader metric chunk
  | deliverSink    -- ... the oldest pending sink metric chunk
  | deliverOther   -- ... a metric chunk from another device
  | recv           -- the reader moves the oldest offer into its evaluator
  | read           -- the reader reads a timeframe, consuming one offered timeslice
  | finish         -- the oldest timeframe in flight is done at the sink
  | expire         -- the reader's unused offers expire
  | tick           -- another device sends a metric (e.g. --resources-monitoring)
deriving DecidableEq, Repr

def allEv : List Ev := [.deliverReader, .deliverSink, .deliverOther, .recv, .read, .finish, .expire, .tick]

/-- The transition function. With `ord = true` the driver processes the sink's done
metric for a timeframe only after the reader's started metric for it. -/
def TS.step (v : Version) (fix ord : Bool) (L : Int) (s : TS) : Ev → Option TS
  | .deliverReader => match s.rq with
    | [] => none
    | (a, e) :: t => some (({ s with rq := t, seenStarted := a, seenExpired := e } : TS).callback v fix L)
  | .deliverSink => match s.sq with
    | [] => none
    | d :: t => if ord && s.seenStarted < d then none
      else some (({ s with sq := t, seenDone := d } : TS).callback v fix L)
  | .deliverOther => match s.oq with
    | 0 => none
    | n + 1 => some (({ s with oq := n } : TS).callback v fix L)
  | .recv => match s.transit with
    | [] => none
    | q :: t => some { s with transit := t, held := s.held + q }
  | .read => if 1 ≤ s.held then
      some { s with held := s.held - 1, started := s.started + 1,
                    rq := s.rq ++ [(s.started + 1, s.expired)] }
    else none
  | .finish => if s.done < s.started then
      some { s with done := s.done + 1, sq := s.sq ++ [s.done + 1] }
    else none
  | .expire => if 0 < s.held then
      some { s with held := 0, expired := s.expired + s.held,
                    rq := s.rq ++ [(s.started, s.expired + s.held)] }
    else none
  | .tick => some { s with oq := s.oq + 1 }

def TS.run (v : Version) (fix ord : Bool) (L : Int) (s : TS) : List Ev → Option TS
  | [] => some s
  | e :: es => (s.step v fix ord L e).bind fun s' => s'.run v fix ord L es

inductive Reach (v : Version) (fix ord : Bool) (L : Int) : TS → Prop
  | init : Reach v fix ord L (TS.init L)
  | step {s s'} (e : Ev) : Reach v fix ord L s → s.step v fix ord L e = some s' → Reach v fix ord L s'

/-! ### Invariant -/

def sumL : List Int → Int
  | [] => 0
  | x :: t => x + sumL t

theorem sumL_append (l l' : List Int) : sumL (l ++ l') = sumL l + sumL l' := by
  induction l with
  | nil => simp [sumL]
  | cons x t ih => simp [sumL, ih]; omega

theorem sumL_map (l : List (Nat × Int)) : sumL (l.map Prod.snd) = sumQ l := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [sumL, sumQ, ih]

/-- A FIFO of monotone metric values: from what the driver has seen, through the
pending messages, to the device's current value. -/
def RChain : Int × Int → List (Int × Int) → Int × Int → Prop
  | a, [], b => a = b
  | a, x :: t, b => a.1 ≤ x.1 ∧ a.2 ≤ x.2 ∧ RChain x t b

def SChain : Int → List Int → Int → Prop
  | a, [], b => a = b
  | a, x :: t, b => a ≤ x ∧ SChain x t b

theorem RChain.le : ∀ {a b : Int × Int} {l}, RChain a l b → a.1 ≤ b.1 ∧ a.2 ≤ b.2
  | a, b, [], h => by simp [RChain] at h; subst h; omega
  | a, b, x :: t, h => by
    have := RChain.le h.2.2; have := h.1; have := h.2.1; omega

theorem RChain.push : ∀ {a b c : Int × Int} {l}, RChain a l b → b.1 ≤ c.1 → b.2 ≤ c.2 →
    RChain a (l ++ [c]) c
  | a, b, c, [], h, h1, h2 => by
    simp [RChain] at h; subst h; exact ⟨h1, h2, rfl⟩
  | a, b, c, x :: t, h, h1, h2 => ⟨h.1, h.2.1, RChain.push h.2.2 h1 h2⟩

theorem SChain.le : ∀ {a b : Int} {l}, SChain a l b → a ≤ b
  | a, b, [], h => by simp [SChain] at h; omega
  | a, b, x :: t, h => by have := SChain.le h.2; have := h.1; omega

theorem SChain.push : ∀ {a b c : Int} {l}, SChain a l b → b ≤ c → SChain a (l ++ [c]) c
  | a, b, c, [], h, h1 => by simp [SChain] at h; subst h; exact ⟨h1, rfl⟩
  | a, b, c, x :: t, h, h1 => ⟨h.1, SChain.push h.2 h1⟩

structure Inv (v : Version) (fix ord : Bool) (L : Int) (s : TS) : Prop where
  acct : s.rs.offered = s.started + s.expired + s.held + sumL s.transit
  done_le : s.done ≤ s.started
  held_nn : 0 ≤ s.held
  transit_nn : 0 ≤ sumL s.transit
  transit_pos : ∀ q ∈ s.transit, 0 ≤ q
  rchain : RChain (s.seenStarted, s.seenExpired) s.rq (s.started, s.expired)
  schain : SChain s.seenDone s.sq s.done
  avail : Consistent (tsSpec L) s.rs (s.snap fix)
  ordered : ord = true → s.seenDone ≤ s.seenStarted
  safe : (fix = true ∨ ord = true) → s.started - s.done + s.held + sumL s.transit ≤ L

/-- The budget of any snapshot that is not ahead of the truth, under the hypothesis of
the variant, leaves room for at most `L - inFlight - held - transit` (and, for the C++
with `ord`, counts in-flight timeframes twice). -/
theorem budget_bound (L : Int) (fix : Bool) (o S X H T D ss se sd : Int)
    (hacct : o = S + X + H + T) (_hss : ss ≤ S) (hse : se ≤ X) (hsd : sd ≤ D)
    (hord : fix = false → sd ≤ ss) :
    budget (tsSpec L) o (Snap.mk (if fix then ss else sd) se ss sd) ≤ L - (S - D) - H - T := by
  unfold budget tsSpec
  simp only [Int.tdiv_one]
  cases fix <;> simp at hord ⊢ <;> omega

theorem tdiv_one' (x : Int) : Int.tdiv x 1 = x := Int.tdiv_one x

/-- The callback preserves the invariant, given the start availability is bounded. -/
theorem callback_inv (v : Version) (fix ord : Bool) (L : Int) (s : TS)
    (hacct : s.rs.offered = s.started + s.expired + s.held + sumL s.transit)
    (htn : 0 ≤ sumL s.transit) (htp : ∀ q ∈ s.transit, 0 ≤ q)
    (hsafe0 : (fix = true ∨ ord = true) → s.started - s.done + s.held + sumL s.transit ≤ L)
    (hstart : (fix = true ∨ ord = true) →
      startAvail v (tsSpec L) s.rs (s.snap fix) ≤ L - (s.started - s.done) - s.held - sumL s.transit) :
    let s' := s.callback v fix L
    s'.rs.offered = s'.started + s'.expired + s'.held + sumL s'.transit ∧
    0 ≤ sumL s'.transit ∧ (∀ q ∈ s'.transit, 0 ≤ q) ∧
    Consistent (tsSpec L) s'.rs (s'.snap fix) ∧
    ((fix = true ∨ ord = true) → s'.started - s'.done + s'.held + sumL s'.transit ≤ L) := by
  have hq : (tsSpec L).minQuantum ≤ (tsSpec L).maxQuantum := by simp [tsSpec]
  have h0 : 0 ≤ (tsSpec L).minQuantum := by simp [tsSpec]
  have ha := offered_accounting v (tsSpec L) tsDevs s.rs (s.snap fix) hq
  have hn := sent_nonneg v (tsSpec L) tsDevs s.rs (s.snap fix) hq h0
  have hs := sent_le_start v (tsSpec L) tsDevs s.rs (s.snap fix) hq
  have he := offers_eligible_quantum v (tsSpec L) tsDevs s.rs (s.snap fix) hq
  simp only [TS.callback, sumL_append, sumL_map]
  refine ⟨by omega, by omega, ?_, consistent_after_call _ _ _ _ _, ?_⟩
  · intro q hq'
    simp only [List.mem_append, List.mem_map] at hq'
    rcases hq' with hq' | ⟨x, hx, rfl⟩
    · exact htp q hq'
    · have := (he x hx).2.1; simp [tsSpec] at this; omega
  · intro hfo
    by_cases hne : (offerResources v (tsSpec L) tsDevs s.rs (s.snap fix)).2 = []
    · rw [hne]; simp [sumQ]; exact hsafe0 hfo
    · have := hs hne; have := hstart hfo; omega

theorem inv_init (v : Version) (fix ord : Bool) (L : Int) (hL : 0 ≤ L) : Inv v fix ord L (TS.init L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [TS.init, sumL, RChain, SChain, Consistent, budget, TS.snap, tsSpec] <;> omega

theorem inv_step (v : Version) (fix ord : Bool) (L : Int) (s s' : TS) (e : Ev)
    (h : Inv v fix ord L s) (hs : s.step v fix ord L e = some s') : Inv v fix ord L s' := by
  have bound := fun (ss se sd : Int) (h1 : ss ≤ s.started) (h2 : se ≤ s.expired) (h3 : sd ≤ s.done)
      (h4 : fix = false → sd ≤ ss) =>
    budget_bound L fix s.rs.offered s.started s.expired s.held (sumL s.transit) s.done ss se sd
      h.acct h1 h2 h3 h4
  have hR := RChain.le h.rchain
  have hS := SChain.le h.schain
  simp only at hR
  cases e with
  | deliverReader =>
    simp only [TS.step] at hs
    split at hs
    · simp at hs
    rename_i a ex t hrq
    simp only [Option.some.injEq] at hs; subst hs
    have hc := h.rchain; rw [hrq] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    have hR' := RChain.le c3; simp only at hR' c1 c2
    have hord' : ord = true → s.seenDone ≤ a := fun ho => by have := h.ordered ho; omega
    obtain ⟨i1, i2, i3, i4, i5⟩ := callback_inv v fix ord L
      { s with rq := t, seenStarted := a, seenExpired := ex } h.acct h.transit_nn h.transit_pos h.safe
      (by
        intro hfo
        cases v with
        | after =>
          simp only [startAvail, TS.snap]
          exact bound _ _ _ hR'.1 hR'.2 hS (fun hf => by
            rcases hfo with hfo | hfo
            · simp [hfo] at hf
            · exact hord' hfo)
        | before =>
          simp only [startAvail]
          rw [h.avail]; simp only [TS.snap]
          exact bound _ _ _ hR.1 hR.2 hS (fun hf => by
            rcases hfo with hfo | hfo
            · simp [hfo] at hf
            · exact h.ordered hfo))
    exact ⟨i1, h.done_le, h.held_nn, i2, i3, c3, h.schain, i4, hord', i5⟩
  | deliverSink =>
    simp only [TS.step] at hs
    split at hs
    · simp at hs
    rename_i d t hsq
    split at hs
    · simp at hs
    rename_i hg
    simp only [Option.some.injEq] at hs; subst hs
    have hc := h.schain; rw [hsq] at hc
    obtain ⟨c1, c2⟩ := hc
    have hS' := SChain.le c2
    have hord' : ord = true → d ≤ s.seenStarted := fun ho => by
      simp [ho] at hg; omega
    obtain ⟨i1, i2, i3, i4, i5⟩ := callback_inv v fix ord L
      { s with sq := t, seenDone := d } h.acct h.transit_nn h.transit_pos h.safe
      (by
        intro hfo
        cases v with
        | after =>
          simp only [startAvail, TS.snap]
          exact bound _ _ _ hR.1 hR.2 hS' (fun hf => by
            rcases hfo with hfo | hfo
            · simp [hfo] at hf
            · exact hord' hfo)
        | before =>
          simp only [startAvail]
          rw [h.avail]; simp only [TS.snap]
          exact bound _ _ _ hR.1 hR.2 hS (fun hf => by
            rcases hfo with hfo | hfo
            · simp [hfo] at hf
            · exact h.ordered hfo))
    exact ⟨i1, h.done_le, h.held_nn, i2, i3, h.rchain, c2, i4, hord', i5⟩
  | deliverOther =>
    simp only [TS.step] at hs
    split at hs
    · simp at hs
    rename_i n hoq
    simp only [Option.some.injEq] at hs; subst hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := callback_inv v fix ord L
      { s with oq := n } h.acct h.transit_nn h.transit_pos h.safe
      (by
        intro hfo
        have hb := bound _ _ _ hR.1 hR.2 hS (fun hf => by
            rcases hfo with hfo | hfo
            · simp [hfo] at hf
            · exact h.ordered hfo)
        cases v with
        | after => simp only [startAvail, TS.snap]; exact hb
        | before => simp only [startAvail]; rw [h.avail]; exact hb)
    exact ⟨i1, h.done_le, h.held_nn, i2, i3, h.rchain, h.schain, i4, h.ordered, i5⟩
  | recv =>
    simp only [TS.step] at hs
    split at hs
    · simp at hs
    rename_i q t htr
    simp only [Option.some.injEq] at hs; subst hs
    have hhn := h.held_nn; have hacct := h.acct; have hsafe := h.safe; have htn := h.transit_nn
    have hq := h.transit_pos q (by simp [htr])
    have htp := h.transit_pos
    rw [htr] at hacct hsafe htn htp
    simp only [sumL] at hacct hsafe htn
    have htn' : 0 ≤ sumL t := by
      clear hacct hsafe htn hq
      have hall : ∀ x ∈ t, 0 ≤ x := fun x hx => htp x (by simp [hx])
      clear htp htr
      induction t with
      | nil => simp [sumL]
      | cons y ys ih =>
        simp only [sumL]
        have h1 := hall y (by simp)
        have h2 := ih (fun x hx => hall x (by simp [hx]))
        omega
    refine ⟨by (try simp only); omega, h.done_le, by (try simp only); omega, htn',
      fun x hx => htp x (by simp [hx]), h.rchain, h.schain, h.avail, h.ordered,
      fun hfo => by have := hsafe hfo; (try simp only); omega⟩
  | read =>
    simp only [TS.step] at hs
    split at hs
    · rename_i hh
      simp only [Option.some.injEq] at hs; subst hs
      have := h.acct; have := h.done_le
      refine ⟨by (try simp only); omega, by (try simp only); omega, by (try simp only); omega, h.transit_nn,
        h.transit_pos, RChain.push h.rchain (by (try simp only); omega) (by (try simp only); omega), h.schain, h.avail, h.ordered,
        fun hfo => by have := h.safe hfo; (try simp only); omega⟩
    · simp at hs
  | finish =>
    simp only [TS.step] at hs
    split at hs
    · rename_i hd
      simp only [Option.some.injEq] at hs; subst hs
      refine ⟨h.acct, by (try simp only); omega, h.held_nn, h.transit_nn, h.transit_pos, h.rchain,
        SChain.push h.schain (by (try simp only); omega), h.avail, h.ordered,
        fun hfo => by have := h.safe hfo; (try simp only); omega⟩
    · simp at hs
  | expire =>
    simp only [TS.step] at hs
    split at hs
    · rename_i hh
      simp only [Option.some.injEq] at hs; subst hs
      have := h.acct
      refine ⟨by (try simp only); omega, h.done_le, by simp, h.transit_nn, h.transit_pos,
        RChain.push h.rchain (by (try simp only); omega) (by (try simp only); omega), h.schain, h.avail, h.ordered,
        fun hfo => by have := h.safe hfo; (try simp only); omega⟩
    · simp at hs
  | tick =>
    simp only [TS.step, Option.some.injEq] at hs; subst hs
    exact ⟨h.acct, h.done_le, h.held_nn, h.transit_nn, h.transit_pos, h.rchain, h.schain,
      h.avail, h.ordered, h.safe⟩

theorem reach_inv {v : Version} {fix ord : Bool} {L : Int} (hL : 0 ≤ L) {s : TS}
    (h : Reach v fix ord L s) : Inv v fix ord L s := by
  induction h with
  | init => exact inv_init v fix ord L hL
  | step e _ hs ih => exact inv_step v fix ord L _ _ e ih hs

/-- **Safety (timeslices), both versions.** If the driver processes the reader's
`timeslices-started` for a timeframe no later than the sink's `timeslices-done` for it
(`ord`), the timeframes in flight never exceed `--timeframes-rate-limit`; more
precisely in flight + offered-but-unused (held by the reader or in transit) ≤ L. The
`fix` variant (= #16335, current) needs no ordering assumption (`Current.current_ts_safe_TS`).
Without either (the C++ before #16335, historical), see `RateFindings.F2`. -/
theorem ts_safe {v : Version} {fix ord : Bool} {L : Int} (hL : 0 ≤ L) {s : TS}
    (h : Reach v fix ord L s) (hfo : fix = true ∨ ord = true) :
    s.started - s.done ≤ L ∧ s.started - s.done + s.held + sumL s.transit ≤ L := by
  have i := reach_inv hL h
  have h1 := i.safe hfo; have h2 := i.held_nn; have h3 := i.transit_nn
  exact ⟨by omega, h1⟩

/-- With every metric processed (`rq = sq = []`), the C++ budget before #16335
(`fix = false`, historical) counts the timeframes in flight twice; the `fix` variant
(= #16335, current) counts them once. -/
theorem fresh_budget {v : Version} {fix ord : Bool} {L : Int} (hL : 0 ≤ L) {s : TS}
    (h : Reach v fix ord L s) (hr : s.rq = []) (hsq : s.sq = []) :
    budget (tsSpec L) s.rs.offered (s.snap fix) =
      L - (if fix then 1 else 2) * (s.started - s.done) - s.held - sumL s.transit := by
  have i := reach_inv hL h
  have hc := i.rchain; rw [hr] at hc; simp [RChain] at hc
  have hd := i.schain; rw [hsq] at hd; simp [SChain] at hd
  have := i.acct
  unfold budget tsSpec TS.snap
  simp only [Int.tdiv_one]
  cases fix <;> simp <;> omega

/-! ### The PR's claim, after the patch -/

set_option linter.unusedSimpArgs false in
/-- With the 3 devices of `tsDevs`, a call that starts with at least 1 available offers
exactly one timeslice, to the reader, whatever `lastDeviceOffered` is. -/
theorem tsLoop_offers (L : Int) (st : ResourceState) (m : Snap) (v : Version)
    (h : 1 ≤ startAvail v (tsSpec L) st m) :
    (offerResources v (tsSpec L) tsDevs st m).2 = [(0, 1)] := by
  simp only [offerResources, runLoop, loopInit]
  generalize startAvail v (tsSpec L) st m = A at h
  have hlen : tsDevs.length = 3 := rfl
  rw [hlen]
  have hr : st.lastDeviceOffered % 3 = 0 ∨ st.lastDeviceOffered % 3 = 1 ∨
      st.lastDeviceOffered % 3 = 2 := by omega
  have hA : ¬ A < 1 := by omega
  have hm : min 1 A = 1 := by omega
  have h3 : List.range 3 = [0, 1, 2] := rfl
  rw [h3]
  rcases (by omega : A = 1 ∨ 2 ≤ A) with hA1 | hA2
  · subst hA1
    rcases hr with hr | hr | hr
    · have e1 : (st.lastDeviceOffered + 1) % 3 = 1 := by omega
      have e2 : (st.lastDeviceOffered + 2) % 3 = 2 := by omega
      simp [List.foldl, loopBody, hr, e1, e2, tsDevs, DevInfo.eligible, tsSpec]
    · have e1 : (st.lastDeviceOffered + 1) % 3 = 2 := by omega
      have e2 : (st.lastDeviceOffered + 2) % 3 = 0 := by omega
      simp [List.foldl, loopBody, hr, e1, e2, tsDevs, DevInfo.eligible, tsSpec]
    · have e1 : (st.lastDeviceOffered + 1) % 3 = 0 := by omega
      have e2 : (st.lastDeviceOffered + 2) % 3 = 1 := by omega
      simp [List.foldl, loopBody, hr, e1, e2, tsDevs, DevInfo.eligible, tsSpec]
  · have hA' : ¬ A - 1 < 1 := by omega
    rcases hr with hr | hr | hr
    · have e1 : (st.lastDeviceOffered + 1) % 3 = 1 := by omega
      have e2 : (st.lastDeviceOffered + 2) % 3 = 2 := by omega
      simp [List.foldl, loopBody, hr, e1, e2, tsDevs, DevInfo.eligible, tsSpec, hA, hA', hm]
    · have e1 : (st.lastDeviceOffered + 1) % 3 = 2 := by omega
      have e2 : (st.lastDeviceOffered + 2) % 3 = 0 := by omega
      simp [List.foldl, loopBody, hr, e1, e2, tsDevs, DevInfo.eligible, tsSpec, hA, hA', hm]
    · have e1 : (st.lastDeviceOffered + 1) % 3 = 0 := by omega
      have e2 : (st.lastDeviceOffered + 2) % 3 = 1 := by omega
      simp [List.foldl, loopBody, hr, e1, e2, tsDevs, DevInfo.eligible, tsSpec, hA, hA', hm]

/-- **#16324, after the patch.** When the driver processes a metric chunk and, with it,
all pending metrics are processed (devices idle, nothing more will arrive), the callback
offers the reader a timeslice in that same call as soon as the budget of the fresh
metrics allows one: `L - 2·inFlight - held - transit ≥ 1` for the C++ before #16335
(in-flight counted twice, see `fresh_budget`), `L - inFlight - held - transit ≥ 1` with
`fix` (= #16335, current).
No fairness assumption is needed for this step; for the reader to then read it, it
must eventually process its offer (`recv`), which is the reader's own run loop. -/
theorem after_offers_freed {fix ord : Bool} {L : Int} (hL : 0 ≤ L) {s s' : TS} {e : Ev}
    (h : Reach .after fix ord L s) (he : e = .deliverReader ∨ e = .deliverSink ∨ e = .deliverOther)
    (hs : s.step .after fix ord L e = some s') (hr : s'.rq = []) (hsq : s'.sq = [])
    (hroom : 1 ≤ L - (if fix then 1 else 2) * (s'.started - s'.done) - s'.held - sumL s.transit) :
    s'.transit = s.transit ++ [1] := by
  -- s' = callback of the popped state p; the callback starts from budget p.snap
  rcases he with rfl | rfl | rfl
  · simp only [TS.step] at hs
    split at hs
    · simp at hs
    rename_i a ex t hrq
    simp only [Option.some.injEq] at hs; subst hs
    let p : TS := { s with rq := t, seenStarted := a, seenExpired := ex }
    have i := reach_inv hL h
    have hc := i.rchain; rw [hrq] at hc
    simp only [TS.callback] at hr hsq ⊢
    rw [hr] at hc; simp [RChain] at hc
    have := i.schain; rw [hsq] at this; simp [SChain] at this
    have hb : 1 ≤ startAvail .after (tsSpec L) s.rs (p.snap fix) := by
      simp only [startAvail, budget, tsSpec, TS.snap, Int.tdiv_one, p]
      have := i.acct
      simp only [TS.callback] at hroom
      cases fix <;> simp at hroom ⊢ <;> omega
    rw [tsLoop_offers L s.rs (p.snap fix) .after hb]; rfl
  · simp only [TS.step] at hs
    split at hs
    · simp at hs
    rename_i d t hsq'
    split at hs
    · simp at hs
    simp only [Option.some.injEq] at hs; subst hs
    let p : TS := { s with sq := t, seenDone := d }
    have i := reach_inv hL h
    have hc := i.schain; rw [hsq'] at hc
    simp only [TS.callback] at hr hsq ⊢
    rw [hsq] at hc; simp [SChain] at hc
    have := i.rchain; rw [hr] at this; simp [RChain] at this
    have hb : 1 ≤ startAvail .after (tsSpec L) s.rs (p.snap fix) := by
      simp only [startAvail, budget, tsSpec, TS.snap, Int.tdiv_one, p]
      have := i.acct
      simp only [TS.callback] at hroom
      cases fix <;> simp at hroom ⊢ <;> omega
    rw [tsLoop_offers L s.rs (p.snap fix) .after hb]; rfl
  · simp only [TS.step] at hs
    split at hs
    · simp at hs
    rename_i n hoq
    simp only [Option.some.injEq] at hs; subst hs
    have i := reach_inv hL h
    simp only [TS.callback] at hr hsq ⊢
    have := i.rchain; rw [hr] at this; simp [RChain] at this
    have := i.schain; rw [hsq] at this; simp [SChain] at this
    have hb : 1 ≤ startAvail .after (tsSpec L) s.rs (({ s with oq := n } : TS).snap fix) := by
      simp only [startAvail, budget, tsSpec, TS.snap, Int.tdiv_one]
      have := i.acct
      simp only [TS.callback] at hroom
      cases fix <;> simp at hroom ⊢ <;> omega
    rw [tsLoop_offers L s.rs _ .after hb]; rfl

end DPL.RL
