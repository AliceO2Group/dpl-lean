import DplLean.RateLimit

/-!
# #16335: consume the timeslice offer when the reader starts the timeframe

Source: AliceO2Group/AliceO2 #16335, analysed at its head 0abd680db756 on remote/dev
4e7653ba9d3a, **merged as 6d11296827de** (remote/dev tip on 2026-12-12). Read-only copies of
the C++: ~/src/data/pr16335-20261212/src/ (4e7653ba9d3a) and
~/src/data/dpllean-sync-20261212/src/ (6d11296827de). The PR changes one argument of the
timeslice `offerResources` call (ArrowSupport.cxx:509-513 at 6d11296827de): offerConsumed
becomes `totalTimeslicesStarted` instead of `totalTimeframesConsumed` (:510). The merged
diff against its parent 8b3e550f4c93 is exactly that line, the change modelled here
(the PR head itself is not in the local repo; the model never depended on anything else).

**Current (remote/dev 0d267ec5d787)** is `Version.after` × `Var.pr` × `Flags` with
`q16334 = true` (#16334 merged as 8b3e550f4c93) and `gfix = true` (the G follow-up, merged
as 77566675517a: `handleExpired` resets `user`, ComputingQuotaEvaluator.cxx:299-341):
`Var.current`, `Flags.current`, and the theorems in `DplLean.Current`. `Flags.at6d11`
(`gfix = false`, 6d11296827de) is historical. `Var.before` (offerConsumed = done) is historical: it
documents F2/F3 (`before_budget_eq`, `RateStartFindings.f2x`/`f3r`). `Var.fixC` is the
model's candidate, not in O2.

Line numbers below were re-checked at 6d11296827de (unchanged from 4e7653ba9d3a except
ComputingQuotaEvaluator.cxx, where #16334 adds one line before :327).

## Who publishes what (remote/dev)

* All four timeslice metrics are registered on *every* device (CommonServices.cxx
  1181-1211: `Scope::DPL`, `minPublishInterval = 0`, `sendInitialValue = true`), and the
  driver sums the latest value over *all* devices (ArrowSupport.cxx `processTimeslices`,
  245-256, 451-453). A device that never updates a metric publishes its initial 0.
* `timeslices-started`: only the AOD reader (AODJAlienReaderHelpers.cxx 473, `Add 1`
  after `finishTimeFrame`, once per timeframe read). So Σ started = timeframes read; no
  other device adds to it.
* `timeslices-done` (and `consumed-timeframes`): only the dummy sink (CommonDataProcessors.cxx
  215-216, 250-251, 260-261), `Set` to its oldest possible output timeslice.
* `timeslices-expired`: `Set` to the evaluator's cumulative expired timeslices
  (DataProcessingDevice.cxx 266 and 1380; ComputingQuotaEvaluator.cxx 328). Only a
  device holding offers, i.e. the reader (offers only go to `internal-dpl-aod-reader`,
  ArrowSupport.cxx 192), has a non-zero value.
* `timeslice-offer-number-consumed` (the model's `fix`): `+= min(disposed, 1)` per
  computation of the reader (DataProcessingDevice.cxx 248-260), the timeslice being taken
  by `wrapWithTimesliceConsumption` after *every* reader callback (CommonDataProcessors.cxx
  287-312). It differs from started in two ways:
  - the last callback (no files left, AODJAlienReaderHelpers.cxx 436-440, or the run time
    limit, 268-275) consumes an offer without starting a timeframe (`eosCall`);
  - the #16334 residual path G reads a timeframe and reports 0 consumed (`readG`,
    `QuotaFindings.ghost_pr`), or, with ghosts before two real timeslice offers, takes
    two timeslices for one timeframe (`readGx`, `QuotaFindings.g2_pr`): the latter is a
    loss for the started count too (`kS`), so it matters for the current driver.

## What is modelled

Part 1: in `RL.TS` (one reader whose consumed-offer count is its started count), the PR's
snapshot is literally the model's `fix` (`pr_is_fix`), so `ts_safe`, `fresh_budget` and
`after_offers_freed` with `fix = true` are the PR's claims.

Part 2: `RS`, a refinement with the two counts separated, the per-offer losses of the
#16334 reader as events, and the driver's view of the metrics fully adversarial: a
`deliver` sets the four sums to *any* values not ahead of the truth (no monotonicity, no
per-device FIFO, no order between devices). `Var` selects the offerConsumed argument:
`before` = Σ consumed-timeframes (= done), `pr` = Σ timeslices-started, `fixC` = Σ
timeslice-offer-number-consumed. Flags: `q16334` (no B1/B2 loss), `gfix` (the G
follow-up), `eager`/`cap` (timed abstraction of expiry, part 3).

Part 3: expiry. An offer expires when it is held for its runtime (10 s) without being
used. With an eager reader (it starts a timeframe as soon as it holds a timeslice and is
not blocked on shared memory), a held timeslice can only be held that long while the
reader is blocked; `eager` therefore only lets `expire` happen while in flight ≥ `cap`
(the number of timeframes the shared-memory limit lets the reader have in flight) or after
the reader quit. This over-approximates the timed system, so "no expiry" results are
sound for it.
-/

namespace DPL.RS
open DPL.RL

/-! ## Part 1: in `TS` the PR is the model's `fix` -/

/-- The PR's snapshot: offerConsumed = acquired = Σ `timeslices-started`. -/
def prSnap (s : TS) : Snap :=
  { consumed := s.seenStarted, expired := s.seenExpired, acquired := s.seenStarted,
    disposed := s.seenDone }

theorem pr_is_fix (s : TS) : prSnap s = s.snap true := by simp [prSnap, TS.snap]

/-- The PR's budget does not depend on the reader's started count at all. -/
theorem pr_budget_cancels (L o : Int) (m : Snap) (h : m.consumed = m.acquired) :
    budget (tsSpec L) o m = L - o + m.expired + m.disposed := by
  unfold budget tsSpec; simp only [Int.tdiv_one]; omega

/-- (a) in `TS`: safety with no ordering assumption (`ts_safe` with `fix`). -/
theorem ts_pr_safe {v : Version} {ord : Bool} {L : Int} (hL : 0 ≤ L) {s : TS}
    (h : Reach v true ord L s) : s.started - s.done + s.held + sumL s.transit ≤ L :=
  (ts_safe hL h (Or.inl rfl)).2

/-- (b) in `TS`: with every metric processed, the PR's budget counts in flight once. -/
theorem ts_pr_fresh {v : Version} {ord : Bool} {L : Int} (hL : 0 ≤ L) {s : TS}
    (h : Reach v true ord L s) (hr : s.rq = []) (hsq : s.sq = []) :
    budget (tsSpec L) s.rs.offered (prSnap s) =
      L - (s.started - s.done) - s.held - sumL s.transit := by
  rw [pr_is_fix, fresh_budget hL h hr hsq]; simp

/-! ## Part 2: the refined system -/

inductive Var | before | pr | fixC
deriving DecidableEq, Repr

structure RS where
  rs : ResourceState
  transit : List Int
  held : Int      -- timeslices in the reader's valid offers
  started : Int   -- Σ timeslices-started (truth) = timeframes read
  cons : Int      -- Σ timeslice-offer-number-consumed (truth)
  expired : Int   -- Σ timeslices-expired (truth)
  done : Int      -- the sink's timeslices-done (truth)
  quit : Bool     -- the reader made its last call (readyToQuit)
  kS : Int        -- ghost: timeslices gone from `held` without started/expired
  kF : Int        -- ghost: timeslices gone from `held` without consumed/expired
  ss : Int        -- what the driver has: Σ started, consumed, expired, done
  sc : Int
  se : Int
  sd : Int
deriving DecidableEq, Repr

def RS.init (L : Int) : RS :=
  { rs := { available := L, offered := 0, lastDeviceOffered := 0 }, transit := [],
    held := 0, started := 0, cons := 0, expired := 0, done := 0, quit := false,
    kS := 0, kF := 0, ss := 0, sc := 0, se := 0, sd := 0 }

/-- Reader, dummy sink, one other device (as `tsDevs`); the reader stops being eligible
once it asked to quit. -/
def rdevs (quit : Bool) : List DevInfo :=
  [⟨true, quit, true⟩, ⟨true, false, false⟩, ⟨true, false, false⟩]

theorem rdevs_false : rdevs false = tsDevs := rfl

/-- The variant on remote/dev 6d11296827de: offerConsumed = Σ `timeslices-started` (#16335). -/
abbrev Var.current : Var := .pr

def RS.snap : Var → RS → Snap
  | .before, s => ⟨s.sd, s.se, s.ss, s.sd⟩
  | .pr, s => ⟨s.ss, s.se, s.ss, s.sd⟩
  | .fixC, s => ⟨s.sc, s.se, s.ss, s.sd⟩

structure Flags where
  q16334 : Bool   -- #16334 applied: no B1/B2 loss in `dispose`
  gfix : Bool     -- the G follow-up (reset `user` in handleExpired): no `readG`
  eager : Bool    -- part 3: expiry only while the reader is blocked or after it quit
  cap : Int       -- in flight at which the reader is blocked on shared memory
deriving DecidableEq, Repr

/-- remote/dev 0d267ec5d787: #16334 merged (no B1/B2 loss) and the G follow-up merged
(77566675517a: no `readG`/`readGx`, `Current.WithG.withG_started`). `eager`/`cap` describe
the environment (part 3), not the code. -/
def Flags.current (eager : Bool) (cap : Int) : Flags :=
  { q16334 := true, gfix := true, eager := eager, cap := cap }

/-- remote/dev 6d11296827de, **historical**: #16334 merged, the G follow-up not yet. -/
def Flags.at6d11 (eager : Bool) (cap : Int) : Flags :=
  { q16334 := true, gfix := false, eager := eager, cap := cap }

def RS.callback (v : Version) (w : Var) (L : Int) (s : RS) : RS :=
  let r := offerResources v (tsSpec L) (rdevs s.quit) s.rs (s.snap w)
  { s with rs := r.1, transit := s.transit ++ r.2.map Prod.snd }

inductive REv
  | deliver (ss sc se sd : Int) -- the driver gets metric values (any, not ahead of the truth) and calls offerResources
  | recv      -- the reader moves the oldest offer into its evaluator
  | read      -- a reader computation: one timeframe started, one timeslice consumed and reported
  | readG     -- path G (#16334 residual): a timeframe started, the consumer reports 0
  /-- path G in general (added 2026-12-12, `QuotaFindings.g2_pr`): the timeslice consumer
  first meets `g ≥ 1` ghost offers (`timeslices = -1`, `user` kept by `handleExpired`), so
  it takes `m ≤ g + 1` real timeslices for one timeframe and reports `min(m - g, 1) = m - g`.
  `readG` is `g = m = 1`; `m ≥ 2` loses `m - 1` timeslices for the started count too. -/
  | readGx (g m : Nat)
  | eosCall   -- last reader computation: no timeframe, one timeslice consumed and reported
  | loseB     -- B1/B2 (before #16334): `dispose` drops a held timeslice, nothing reported
  | finish    -- the oldest timeframe in flight is done at the sink
  | expire    -- the reader's held offers expire
deriving DecidableEq, Repr

def RS.inFlight (s : RS) : Int := s.started - s.done

def RS.step (v : Version) (w : Var) (f : Flags) (L : Int) (s : RS) : REv → Option RS
  | .deliver a c e d =>
    if a ≤ s.started ∧ c ≤ s.cons ∧ e ≤ s.expired ∧ d ≤ s.done then
      some (({ s with ss := a, sc := c, se := e, sd := d } : RS).callback v w L)
    else none
  | .recv => match s.transit with
    | [] => none
    | q :: t => some { s with transit := t, held := s.held + q }
  | .read => if 1 ≤ s.held ∧ s.quit = false ∧ s.inFlight < f.cap then
      some { s with held := s.held - 1, started := s.started + 1, cons := s.cons + 1 }
    else none
  | .readG => if f.gfix = false ∧ 1 ≤ s.held ∧ s.quit = false ∧ s.inFlight < f.cap then
      some { s with held := s.held - 1, started := s.started + 1, kF := s.kF + 1 }
    else none
  | .readGx g m => if f.gfix = false ∧ 1 ≤ g ∧ 1 ≤ m ∧ m ≤ g + 1 ∧ (m : Int) ≤ s.held ∧
        s.quit = false ∧ s.inFlight < f.cap then
      some { s with held := s.held - m, started := s.started + 1, cons := s.cons + ((m : Int) - g),
                    kS := s.kS + ((m : Int) - 1), kF := s.kF + g }
    else none
  | .eosCall => if 1 ≤ s.held ∧ s.quit = false then
      some { s with held := s.held - 1, cons := s.cons + 1, quit := true, kS := s.kS + 1 }
    else none
  | .loseB => if f.q16334 = false ∧ 1 ≤ s.held then
      some { s with held := s.held - 1, kS := s.kS + 1, kF := s.kF + 1 }
    else none
  | .finish => if s.done < s.started then some { s with done := s.done + 1 } else none
  | .expire => if 0 < s.held ∧ (f.eager = false ∨ s.quit = true ∨ f.cap ≤ s.inFlight) then
      some { s with held := 0, expired := s.expired + s.held }
    else none

def RS.run (v : Version) (w : Var) (f : Flags) (L : Int) (s : RS) : List REv → Option RS
  | [] => some s
  | e :: es => (s.step v w f L e).bind fun s' => s'.run v w f L es

inductive RReach (v : Version) (w : Var) (f : Flags) (L : Int) : RS → Prop
  | init : RReach v w f L (RS.init L)
  | step {s s'} (e : REv) : RReach v w f L s → s.step v w f L e = some s' → RReach v w f L s'

/-! ### The accounting, for every variant -/

/-- What every variant shares: the two accountings with their ghost losses. -/
structure Acct (s : RS) : Prop where
  acctS : s.rs.offered = s.started + s.expired + s.held + sumL s.transit + s.kS
  acctF : s.rs.offered = s.cons + s.expired + s.held + sumL s.transit + s.kF
  kS_nn : 0 ≤ s.kS
  kF_nn : 0 ≤ s.kF
  held_nn : 0 ≤ s.held
  transit_pos : ∀ q ∈ s.transit, 0 ≤ q
  done_le : s.done ≤ s.started

theorem sumL_nn : ∀ l : List Int, (∀ q ∈ l, 0 ≤ q) → 0 ≤ sumL l
  | [], _ => by simp [sumL]
  | x :: t, h => by
    have := h x (by simp); have := sumL_nn t (fun q hq => h q (by simp [hq])); simp [sumL]; omega

theorem hq1 (L : Int) : (tsSpec L).minQuantum ≤ (tsSpec L).maxQuantum := by simp [tsSpec]
theorem h01 (L : Int) : 0 ≤ (tsSpec L).minQuantum := by simp [tsSpec]

/-- One call adds exactly its offers to `offered` and to the transit queue. -/
theorem callback_acct (v : Version) (w : Var) (L : Int) (s : RS) :
    (s.callback v w L).rs.offered = s.rs.offered + sumQ (offerResources v (tsSpec L) (rdevs s.quit) s.rs (s.snap w)).2 ∧
    sumL (s.callback v w L).transit = sumL s.transit + sumQ (offerResources v (tsSpec L) (rdevs s.quit) s.rs (s.snap w)).2 ∧
    (∀ q ∈ (s.callback v w L).transit, q ∈ s.transit ∨ 1 ≤ q) := by
  refine ⟨offered_accounting v _ _ _ _ (hq1 L), by simp [RS.callback, sumL_append, sumL_map], ?_⟩
  intro q hq
  simp only [RS.callback, List.mem_append, List.mem_map] at hq
  rcases hq with hq | ⟨x, hx, rfl⟩
  · exact Or.inl hq
  · right; have := (offers_eligible_quantum v _ _ _ _ (hq1 L) x hx).2.1; simpa [tsSpec] using this

theorem acct_init (L : Int) : Acct (RS.init L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [RS.init, sumL]

theorem acct_step {v : Version} {w : Var} {f : Flags} {L : Int} {s s' : RS} {e : REv}
    (h : Acct s) (hs : s.step v w f L e = some s') : Acct s' := by
  cases e with
  | deliver a c x d =>
    simp only [RS.step] at hs
    split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      obtain ⟨c1, c2, c3⟩ := callback_acct v w L { s with ss := a, sc := c, se := x, sd := d }
      have := sent_nonneg v (tsSpec L) (rdevs s.quit) s.rs
        (RS.snap w { s with ss := a, sc := c, se := x, sd := d }) (hq1 L) (h01 L)
      refine ⟨?_, ?_, h.kS_nn, h.kF_nn, h.held_nn, ?_, h.done_le⟩
      · simp only [RS.callback] at c1 c2 ⊢; have := h.acctS; omega
      · simp only [RS.callback] at c1 c2 ⊢; have := h.acctF; omega
      · intro q hq; rcases c3 q hq with hq | hq
        · exact h.transit_pos q hq
        · omega
    · exact absurd hs (by simp)
  | recv =>
    simp only [RS.step] at hs
    split at hs
    · exact absurd hs (by simp)
    · rename_i q t ht
      simp only [Option.some.injEq] at hs; subst hs
      have hq := h.transit_pos q (by simp [ht])
      have e1 := h.acctS; have e2 := h.acctF; have e3 := h.held_nn
      rw [ht] at e1 e2; simp only [sumL] at e1 e2
      exact ⟨by simp only; omega, by simp only; omega, h.kS_nn, h.kF_nn, by simp only; omega,
        fun x hx => h.transit_pos x (by simp [ht, hx]), h.done_le⟩
  | read =>
    simp only [RS.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨by simp only; have := h.acctS; omega, by simp only; have := h.acctF; omega,
        h.kS_nn, h.kF_nn, by simp only; omega, h.transit_pos, by simp only; have := h.done_le; omega⟩
    · exact absurd hs (by simp)
  | readG =>
    simp only [RS.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨by simp only; have := h.acctS; omega, by simp only; have := h.acctF; omega,
        h.kS_nn, by simp only; have := h.kF_nn; omega, by simp only; omega, h.transit_pos,
        by simp only; have := h.done_le; omega⟩
    · exact absurd hs (by simp)
  | readGx g m =>
    simp only [RS.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨by simp only; have := h.acctS; omega, by simp only; have := h.acctF; omega,
        by simp only; have := h.kS_nn; omega, by simp only; have := h.kF_nn; omega,
        by simp only; omega, h.transit_pos, by simp only; have := h.done_le; omega⟩
    · exact absurd hs (by simp)
  | eosCall =>
    simp only [RS.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨by simp only; have := h.acctS; omega, by simp only; have := h.acctF; omega,
        by simp only; have := h.kS_nn; omega, h.kF_nn, by simp only; omega, h.transit_pos, h.done_le⟩
    · exact absurd hs (by simp)
  | loseB =>
    simp only [RS.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨by simp only; have := h.acctS; omega, by simp only; have := h.acctF; omega,
        by simp only; have := h.kS_nn; omega, by simp only; have := h.kF_nn; omega,
        by simp only; omega, h.transit_pos, h.done_le⟩
    · exact absurd hs (by simp)
  | finish =>
    simp only [RS.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨h.acctS, h.acctF, h.kS_nn, h.kF_nn, h.held_nn, h.transit_pos, by simp only; omega⟩
    · exact absurd hs (by simp)
  | expire =>
    simp only [RS.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨by simp only; have := h.acctS; omega, by simp only; have := h.acctF; omega,
        h.kS_nn, h.kF_nn, by simp only; omega, h.transit_pos, h.done_le⟩
    · exact absurd hs (by simp)

theorem reach_acct {v : Version} {w : Var} {f : Flags} {L : Int} {s : RS}
    (h : RReach v w f L s) : Acct s := by
  induction h with
  | init => exact acct_init L
  | step e _ hs ih => exact acct_step ih hs

/-! ### (a) Safety of the PR, with no ordering assumption -/

/-- The PR's invariant: the driver's `available` never exceeds the budget of the true
expired/done counts, the driver's values are not ahead of the truth, and the limit holds. -/
structure PInv (L : Int) (s : RS) : Prop where
  acct : Acct s
  avail : s.rs.available ≤ L - s.rs.offered + s.expired + s.done
  se_le : s.se ≤ s.expired
  sd_le : s.sd ≤ s.done
  safe : s.started - s.done + s.held + sumL s.transit ≤ L

theorem pr_snap_budget (L o : Int) (s : RS) :
    budget (tsSpec L) o (s.snap .pr) = L - o + s.se + s.sd := by
  unfold budget tsSpec RS.snap; simp only [Int.tdiv_one]; omega

theorem pinv_init (L : Int) (hL : 0 ≤ L) : PInv L (RS.init L) :=
  ⟨acct_init L, by simp [RS.init], by simp [RS.init], by simp [RS.init],
   by simp [RS.init, sumL]; omega⟩

/-- One call of the PR preserves `PInv` (minus the accounting, given separately). -/
theorem pr_callback_inv {v : Version} {L : Int} (p : RS) (ha : Acct (p.callback v .pr L))
    (havail : p.rs.available ≤ L - p.rs.offered + p.expired + p.done)
    (hse : p.se ≤ p.expired) (hsd : p.sd ≤ p.done)
    (hsafe : p.started - p.done + p.held + sumL p.transit ≤ L) :
    PInv L (p.callback v .pr L) := by
  have hst : startAvail v (tsSpec L) p.rs (p.snap .pr) ≤ L - p.rs.offered + p.expired + p.done := by
    cases v
    · simp only [startAvail]; exact havail
    · simp only [startAvail]; rw [pr_snap_budget]; omega
  have hsent := sent_le_start v (tsSpec L) (rdevs p.quit) p.rs (p.snap .pr) (hq1 L)
  have hn := sent_nonneg v (tsSpec L) (rdevs p.quit) p.rs (p.snap .pr) (hq1 L) (h01 L)
  obtain ⟨c1, c2, -⟩ := callback_acct v .pr L p
  have hend : (p.callback v .pr L).rs.available =
      L - (p.callback v .pr L).rs.offered + p.se + p.sd := by
    simp only [RS.callback]; rw [end_available, pr_snap_budget]
  have e1 := ha.acctS
  have hk := ha.kS_nn
  have h1 : (p.callback v .pr L).started = p.started := rfl
  have h2 : (p.callback v .pr L).done = p.done := rfl
  have h3 : (p.callback v .pr L).held = p.held := rfl
  have h4 : (p.callback v .pr L).expired = p.expired := rfl
  have h5 : (p.callback v .pr L).se = p.se := rfl
  have h6 : (p.callback v .pr L).sd = p.sd := rfl
  have h7 : (p.callback v .pr L).kS = p.kS := rfl
  refine ⟨ha, ?_, ?_, ?_, ?_⟩
  · rw [hend, h2, h4]; omega
  · rw [h5, h4]; exact hse
  · rw [h6, h2]; exact hsd
  · rw [h1, h2, h3, c2]
    by_cases hne : (offerResources v (tsSpec L) (rdevs p.quit) p.rs (RS.snap Var.pr p)).2 = []
    · rw [hne]; simp only [sumQ]; omega
    · have := hsent hne
      rw [h1, h3, h4, h7, c1, c2] at e1
      omega

theorem pinv_step {v : Version} {f : Flags} {L : Int} {s s' : RS} {e : REv}
    (h : PInv L s) (hs : s.step v .pr f L e = some s') : PInv L s' := by
  have ha := acct_step h.acct hs
  have hA := h.acct
  cases e with
  | deliver a c x d =>
    simp only [RS.step] at hs
    split at hs
    · rename_i hc
      simp only [Option.some.injEq] at hs; subst hs
      exact pr_callback_inv { s with ss := a, sc := c, se := x, sd := d } ha
        (by simp only; exact h.avail) (by simp only; omega) (by simp only; omega)
        (by simp only; exact h.safe)
    · exact absurd hs (by simp)
  | recv =>
    simp only [RS.step] at hs; split at hs
    · exact absurd hs (by simp)
    · rename_i q t ht; simp only [Option.some.injEq] at hs; subst hs
      have := h.safe; rw [ht] at this; simp only [sumL] at this
      exact ⟨ha, h.avail, h.se_le, h.sd_le, by simp only; omega⟩
  | read =>
    simp only [RS.step] at hs; split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      exact ⟨ha, h.avail, h.se_le, h.sd_le, by simp only; have := h.safe; omega⟩
    · exact absurd hs (by simp)
  | readG =>
    simp only [RS.step] at hs; split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      exact ⟨ha, h.avail, h.se_le, h.sd_le, by simp only; have := h.safe; omega⟩
    · exact absurd hs (by simp)
  | readGx g m =>
    simp only [RS.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨ha, h.avail, h.se_le, h.sd_le, by simp only; have := h.safe; omega⟩
    · exact absurd hs (by simp)
  | eosCall =>
    simp only [RS.step] at hs; split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      exact ⟨ha, h.avail, h.se_le, h.sd_le, by simp only; have := h.safe; omega⟩
    · exact absurd hs (by simp)
  | loseB =>
    simp only [RS.step] at hs; split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      exact ⟨ha, h.avail, h.se_le, h.sd_le, by simp only; have := h.safe; omega⟩
    · exact absurd hs (by simp)
  | finish =>
    simp only [RS.step] at hs; split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      exact ⟨ha, by simp only; have := h.avail; omega, h.se_le, by simp only; have := h.sd_le; omega,
        by simp only; have := h.safe; omega⟩
    · exact absurd hs (by simp)
  | expire =>
    simp only [RS.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨ha, by simp only; have := h.avail; omega, by simp only; have := h.se_le; omega, h.sd_le,
        by simp only; have := h.safe; omega⟩
    · exact absurd hs (by simp)

theorem reach_pinv {v : Version} {f : Flags} {L : Int} (hL : 0 ≤ L) {s : RS}
    (h : RReach v .pr f L s) : PInv L s := by
  induction h with
  | init => exact pinv_init L hL
  | step e _ hs ih => exact pinv_step ih hs

/-- **(a) Safety of #16335.** For both `offerResources` versions, any flags (with or
without #16334, with or without the G follow-up, with the reader's last call), and any
values the driver has for the four sums as long as none is ahead of the truth (stale by
any amount, in any order between and within devices): timeframes in flight + timeslices
held by the reader + timeslices in transit ≤ `--timeframes-rate-limit`. -/
theorem pr_safe {v : Version} {f : Flags} {L : Int} (hL : 0 ≤ L) {s : RS}
    (h : RReach v .pr f L s) :
    s.inFlight ≤ L ∧ s.inFlight + s.held + sumL s.transit ≤ L := by
  have i := reach_pinv hL h
  have := i.acct.held_nn; have := sumL_nn _ i.acct.transit_pos; have := i.safe
  simp only [RS.inFlight]; omega

/-! ### (b) The PR's budget -/

/-- The budget of the PR for the values the driver has, in terms of the truth: in flight
counted once, minus the staleness of expired and done, minus the ghost losses `kS`
(B1/B2 losses and the reader's last call). The started count does not appear. -/
theorem pr_budget_eq {v : Version} {f : Flags} {L : Int} {s : RS}
    (h : RReach v .pr f L s) :
    budget (tsSpec L) s.rs.offered (s.snap .pr) =
      L - s.inFlight - s.held - sumL s.transit - s.kS - (s.expired - s.se) - (s.done - s.sd) := by
  have := (reach_acct h).acctS
  rw [pr_snap_budget]; simp only [RS.inFlight]; omega

/-- **(b)** With fresh expired/done (the started value is irrelevant) the PR's budget is
`L - inFlight - held - transit - kS`; F3 is closed (in flight counted once). -/
theorem pr_fresh_budget {v : Version} {f : Flags} {L : Int} {s : RS}
    (h : RReach v .pr f L s) (he : s.se = s.expired) (hd : s.sd = s.done) :
    budget (tsSpec L) s.rs.offered (s.snap .pr) = L - s.inFlight - s.held - sumL s.transit - s.kS := by
  rw [pr_budget_eq h, he, hd]; omega

/-- The same for the model's `fix` (the reader's consumed-offer count), which needs the
consumed *and* started values fresh, and loses `kF` (B1/B2 and G) instead of `kS`. -/
theorem fix_fresh_budget {v : Version} {w : Var} {f : Flags} {L : Int} {s : RS}
    (h : RReach v w f L s) (hs : s.ss = s.started) (hc : s.sc = s.cons)
    (he : s.se = s.expired) (hd : s.sd = s.done) :
    budget (tsSpec L) s.rs.offered (s.snap .fixC) = L - s.inFlight - s.held - sumL s.transit - s.kF := by
  have := (reach_acct h).acctF
  unfold budget tsSpec RS.snap; simp only [Int.tdiv_one, RS.inFlight]; omega

/-- For comparison: the C++ before the PR, fresh values, counts in flight twice. -/
theorem before_fresh_budget {v : Version} {w : Var} {f : Flags} {L : Int} {s : RS}
    (h : RReach v w f L s) (hs : s.ss = s.started)
    (he : s.se = s.expired) (hd : s.sd = s.done) :
    budget (tsSpec L) s.rs.offered (s.snap .before) = L - 2 * s.inFlight - s.held - sumL s.transit - s.kS := by
  have := (reach_acct h).acctS
  unfold budget tsSpec RS.snap; simp only [Int.tdiv_one, RS.inFlight]; omega

/-- And with stale values: the over-offer of the C++ before the PR is exactly the lag of
the started count (minus twice the lag of done): the budget is
`L - 2·inFlight - held - transit - kS + (started - ss) - (expired - se) - 2(done - sd)`. -/
theorem before_budget_eq {v : Version} {w : Var} {f : Flags} {L : Int} {s : RS}
    (h : RReach v w f L s) :
    budget (tsSpec L) s.rs.offered (s.snap .before) =
      L - 2 * s.inFlight - s.held - sumL s.transit - s.kS + (s.started - s.ss)
        - (s.expired - s.se) - 2 * (s.done - s.sd) := by
  have := (reach_acct h).acctS
  unfold budget tsSpec RS.snap; simp only [Int.tdiv_one, RS.inFlight]; omega

/-- The ghost losses, by cause: `kS` grows only by `loseB`, `eosCall` and `readGx`
(with `m ≥ 2`), `kF` only by `loseB`, `readG` and `readGx`. -/
theorem kS_step {v : Version} {w : Var} {f : Flags} {L : Int} {s s' : RS} {e : REv}
    (hs : s.step v w f L e = some s') (he : e ≠ .loseB ∧ e ≠ .eosCall ∧ ∀ g m, e ≠ .readGx g m) :
    s'.kS = s.kS := by
  cases e with
  | loseB => exact absurd rfl he.1
  | eosCall => exact absurd rfl he.2.1
  | readGx g m => exact absurd rfl (he.2.2 g m)
  | recv =>
    simp only [RS.step] at hs; split at hs
    · exact absurd hs (by simp)
    · simp only [Option.some.injEq] at hs; subst hs; rfl
  | _ =>
    simp only [RS.step] at hs; split at hs
    · simp only [Option.some.injEq] at hs; subst hs; first | rfl | simp [RS.callback]
    · exact absurd hs (by simp)

theorem kF_step {v : Version} {w : Var} {f : Flags} {L : Int} {s s' : RS} {e : REv}
    (hs : s.step v w f L e = some s') (he : e ≠ .loseB ∧ e ≠ .readG ∧ ∀ g m, e ≠ .readGx g m) :
    s'.kF = s.kF := by
  cases e with
  | loseB => exact absurd rfl he.1
  | readG => exact absurd rfl he.2.1
  | readGx g m => exact absurd rfl (he.2.2 g m)
  | recv =>
    simp only [RS.step] at hs; split at hs
    · exact absurd hs (by simp)
    · simp only [Option.some.injEq] at hs; subst hs; rfl
  | _ =>
    simp only [RS.step] at hs; split at hs
    · simp only [Option.some.injEq] at hs; subst hs; first | rfl | simp [RS.callback]
    · exact absurd hs (by simp)

/-- With #16334 **and the G follow-up**, `kS` is 0 as long as the reader has not made its
last call: the PR's budget then loses nothing. (Corrected 2026-12-12: the statement of
2026-12-12 needed only #16334; it overlooked that a G read can take two timeslices,
`readGx`, `QuotaFindings.g2_pr`. With #16334 alone `kS` grows only by `readGx` and
`eosCall`: `current_kS_sources`.) -/
theorem pr_no_loss_with_16334 {v : Version} {w : Var} {f : Flags} {L : Int} {s : RS}
    (h : RReach v w f L s) (hq : f.q16334 = true) (hg : f.gfix = true) : s.quit = false → s.kS = 0 := by
  induction h with
  | init => intro; rfl
  | @step s s' e hr hs ih =>
    intro hquit
    cases e with
    | loseB => simp [RS.step, hq] at hs
    | readGx g m => simp [RS.step, hg] at hs
    | eosCall =>
      simp only [RS.step] at hs; split at hs
      · simp only [Option.some.injEq] at hs; subst hs; simp at hquit
      · exact absurd hs (by simp)
    | _ =>
      have hk := kS_step hs (by simp)
      have hqs : s.quit = false := by
        revert hquit
        simp only [RS.step] at hs
        first
        | (split at hs
           · simp only [Option.some.injEq] at hs; subst hs; intro h; first | exact h | simpa [RS.callback] using h
           · exact absurd hs (by simp))
        | (split at hs
           · exact absurd hs (by simp)
           · simp only [Option.some.injEq] at hs; subst hs; intro h; exact h)
      rw [hk]; exact ih hqs

/-- With #16334 *and* the G follow-up, `kF` is 0 in every state; without the G
follow-up `readG` makes it grow (see `fix_g_stalls`). -/
theorem fix_no_loss_with_both {v : Version} {w : Var} {f : Flags} {L : Int} {s : RS}
    (h : RReach v w f L s) (hq : f.q16334 = true) (hg : f.gfix = true) : s.kF = 0 := by
  induction h with
  | init => rfl
  | @step s s' e hr hs ih =>
    cases e with
    | loseB => simp [RS.step, hq] at hs
    | readG => simp [RS.step, hg] at hs
    | readGx g m => simp [RS.step, hg] at hs
    | _ => rw [kF_step hs (by simp)]; exact ih

/-! ### (c) Liveness after a completion -/

set_option linter.unusedSimpArgs false in
set_option linter.deprecated false in
/-- **(c)** After the patch (#16324) a callback with fresh expired/done values (whatever
started value it has) offers the reader one timeslice as soon as
`L - inFlight - held - transit - kS ≥ 1` (the reader not quit). -/
theorem pr_offers_freed {f : Flags} {L : Int} {s : RS} (h : RReach .after .pr f L s)
    {a c : Int} (hc : a ≤ s.started ∧ c ≤ s.cons) (hq : s.quit = false)
    (hroom : 1 ≤ L - s.inFlight - s.held - sumL s.transit - s.kS) :
    ∃ s', s.step .after .pr f L (.deliver a c s.expired s.done) = some s' ∧
      s'.transit = s.transit ++ [1] := by
  have := (reach_acct h).acctS
  refine ⟨_, by simp only [RS.step]; rw [if_pos ⟨hc.1, hc.2, Int.le_refl _, Int.le_refl _⟩], ?_⟩
  simp only [RS.callback, hq, rdevs_false]
  rw [tsLoop_offers]
  · rfl
  · simp only [startAvail]; rw [pr_snap_budget]; simp only [RS.inFlight] at hroom ⊢; omega

/-- **(c) with #16334 and the G follow-up**: while the reader runs, a callback with
fresh expired/done offers a timeslice whenever fewer than L timeframes are in flight,
held or in transit. (Corrected 2026-12-12: the G follow-up *is* needed, see
`pr_no_loss_with_16334`; without it the room condition is `pr_offers_freed`'s, with `kS`.) -/
theorem pr_live_16334 {f : Flags} {L : Int} {s : RS} (h : RReach .after .pr f L s)
    (hq16 : f.q16334 = true) (hg : f.gfix = true) {a c : Int} (hc : a ≤ s.started ∧ c ≤ s.cons)
    (hq : s.quit = false) (hroom : s.inFlight + s.held + sumL s.transit < L) :
    ∃ s', s.step .after .pr f L (.deliver a c s.expired s.done) = some s' ∧
      s'.transit = s.transit ++ [1] :=
  pr_offers_freed h hc hq (by have := pr_no_loss_with_16334 h hq16 hg hq; omega)

/-! ### Part 3: expiry with an eager reader -/

/-- **(d)** With an eager reader whose shared memory lets it have at least `L`
timeframes in flight (`L ≤ cap`), no timeslice offer ever expires under the PR while the
reader runs: a held timeslice implies in flight < L ≤ cap, so the reader is never blocked
with a timeslice in hand. Any staleness, any flags. -/
theorem pr_no_expiry {v : Version} {f : Flags} {L : Int} (hL : 0 ≤ L) {s : RS}
    (h : RReach v .pr f L s) (he : f.eager = true) (hcap : L ≤ f.cap) :
    s.quit = false → s.expired = 0 := by
  induction h with
  | init => intro; rfl
  | @step s s' e hr hs ih =>
    intro hquit
    have hsafe := pr_safe hL hr
    have hT := sumL_nn _ (reach_acct hr).transit_pos
    cases e with
    | expire =>
      simp only [RS.step, he] at hs; split at hs
      · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
        simp at hc; simp only at hquit
        obtain ⟨_, hq' | hc'⟩ := hc
        · rw [hquit] at hq'; cases hq'
        · simp only [RS.inFlight] at hsafe hc'; omega
      · exact absurd hs (by simp)
    | eosCall =>
      simp only [RS.step] at hs; split at hs
      · simp only [Option.some.injEq] at hs; subst hs; simp at hquit
      · exact absurd hs (by simp)
    | deliver a c x d =>
      simp only [RS.step] at hs; split at hs
      · simp only [Option.some.injEq] at hs; subst hs
        simp only [RS.callback] at hquit ⊢; exact ih hquit
      · exact absurd hs (by simp)
    | recv =>
      simp only [RS.step] at hs; split at hs
      · exact absurd hs (by simp)
      · simp only [Option.some.injEq] at hs; subst hs; exact ih hquit
    | _ =>
      simp only [RS.step] at hs; split at hs
      · simp only [Option.some.injEq] at hs; subst hs; exact ih hquit
      · exact absurd hs (by simp)

/-- **(d), the link.** For every variant: with an eager reader that the shared memory lets
have `cap ≥ L` timeframes in flight, a timeslice can expire while the reader runs only in
a state where the limit is exceeded (in flight + held > L). So timeslice expiries need an
over-offer; the PR never over-offers (`pr_safe`), hence `pr_no_expiry`. -/
theorem expiry_needs_overoffer {v : Version} {w : Var} {f : Flags} {L : Int} {s s' : RS}
    (hs : s.step v w f L .expire = some s') (he : f.eager = true) (hq : s.quit = false)
    (hcap : L ≤ f.cap) : L < s.inFlight + s.held := by
  simp only [RS.step, he] at hs; split at hs
  · rename_i hc; simp at hc
    obtain ⟨h0, hq' | hc'⟩ := hc
    · rw [hq] at hq'; cases hq'
    · omega
  · exact absurd hs (by simp)

end DPL.RS
