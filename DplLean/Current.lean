import DplLean.RateStartFindings
import DplLean.QuotaFindings
import DplLean.ArenaNull
import DplLean.ArenaCurrent

/-!
# The current code: O2 remote/dev 97ae25d428d9 (MT PR 3 merged)

The modules analysed the rate limiting of the AOD reader and the SlotArena as a sequence
of PRs, each with a "before" and an "after" version. All of them are now merged on
remote/dev:

| PR | merged as | analysed as | model of the merged code |
|---|---|---|---|
| #16324 offer on the metrics just received | 8d804ce4c732 | 13e8aa994042 (identical diff) | `RL.Version.current = .after` |
| #16334 keep the timeslices of a disposed offer | 8b3e550f4c93 | 9950b3c61309 (identical diff of ComputingQuotaEvaluator.cxx) | `Quota.Version.current` (`.full`, with #16338) |
| #16335 offerConsumed = Σ timeslices-started | 6d11296827de | 0abd680db756 (the one-line change of ArrowSupport.cxx:510) | `RS.Var.current = .pr`, `RL.currentFix = true` |
| "keep every payload when consuming existing inputs" | d3a409de2754 | 4ba89c85b794 (identical diff) | `Arena.kCurrent = kFix` |
| #16339 only negate a subspec when the `!` belongs to it | 600f9b8b6176 | the model's `parseFixed` (`*cur == '!'`) | `Data.Query.parseFixed` |
| #16338 forget the user of an expired offer (the G follow-up) | 77566675517a | 3a322f7bfbbb (identical diff) | `Quota.Version.current = .full`, `RS.Flags.current` (`gfix = true`) |
| #16330 store relayed messages in a SlotArena | 0d267ec5d787 | d103d53f27f5 (identical diff; folds arenafix1 + arenafix2) | `ArenaCurrent`: `CostFix2.SArena`/`sappend`, the `CostFix1` capacity hint |
| #16342 route every slot completion through one call | e0117406d359 | the root c79879ebe587 of ktf's MT stack; `DataRelayer::completeSlot` as at 296e1c06bedb | `Relayer.completeSlot`, `scompleteSlot`, `OpD.complete` (`CurrentComplete`) |

Since e0117406d359 (2026-12-13/14) the fixes of seven findings of the data-model and
routing modules are merged too, each the commit the model analysed (same diff):

| PR | merged as | analysed as | model of the merged code |
|---|---|---|---|
| #16343 AND the origins of a matcher | 0c22ed2a901e | b893160489b2 | `Data.extractFix` (DataModel, Matching (c) revised); `extractInfo` is the code before |
| #16346 one repetition of an enumeration at a time (L3) | 168289c32bf3 | 51e07ba6a560 (= 1711e585444f) | `Life.enumCallF` (the L3 half of `LifetimeFix`; the timer fix L2 is not merged) |
| #16352 throw on a missing header in the right child (M4) | f28ca846483c | f9949d68ea27 | `Data.evalFix` (MatchFix); `Data.eval` is the code before |
| #16353 route incoming messages with a lookup | 48d52e16c427 | 5866582c71d2 | `RC.fastRoute` (`RC.fast_eq`: what the scan returned), `RO.fastPick` |
| #16354 validate multipart layouts where they enter a device | 22b846f5a206 | a9de7441ee88 | `Multipart.getInputTypesFix` (MultipartFix); the bound checks it adds to the forwarding walk and the proxy are not modelled |
| #16351 sort topology edges deterministically (O1) | 73f2b83c8f62 | fb85e77a02c9 | `RO.sortKD`, `RO.pick_fixed` (RouteOrder, the fix) |
| #16359 route completions through a per-processor queue (MT PR 1) | 9ea9593f8437, f70f73558d58 | aab8d7a006ec, 32df56de4b19 of ktf's MT stack | `Completed.roundTrip`, `getInputSpanDev` (`CompletedSlots`: `getInputSpanDev_eq`, `runDev_eq`) |

remote/dev moved from 73f2b83c8f62 to 57bee18751eb with one commit, the `OutboundQueue`
of ktf's MT stack (796807fa3586), which nothing on dev uses yet: no cited code changed.

remote/dev then moved to ed96b9425bee. Three DPL changes came in, each the commits the model
analysed (same diffs):

| PR | merged as | analysed as | model of the merged code |
|---|---|---|---|
| #16365 the users of the outbound queue (MT PR 2) | 22374fc96173..a1e17dc7cb07 (eight commits) | head 91f193b9116c | `Outbound` with `Flags.pr2` (`OutboundPR2`); `Model`'s `oldestOut` (`mDispatching`) and `emitOutput`; `Completed.CS` with the `SlotPool` of 92b25e499c29 (`CompletedSlots`: `getInputSpanDev_eq`, `runDev_eq` still hold) |
| #16360 honour negation in `includes` (M3), no type match for a subspec matcher (M1) | 8da2545d0085, 3504e7a8dbca | head f8c9b1d10166 (71b64fe6b25b, f8c9b1d10166) | `Data.Inc.includesV true` (`IncludesPR`), `Data.matchITFix` (MatchFix); `Data.includes` and `Data.matchIT` are the code before |
| reject inputs shadowed by an earlier input of the same device | ed96b9425bee | ktf's 07a85e1d0b02 (same code; one more test case) | `RO.Tie.acceptedData`, `RO.Tie.shadowedPairs` (RouteOrder) |

The modules that model the code before these fixes (`Lifetime`, `MultipartDevice`,
`MultipartFindings`, the scan of `RoutingCost`, `extractInfo`, `eval`) keep their
citations of e0117406d359, marked historical in citations.json.

remote/dev then moved to 19515049bf52 (#16340, `consumeExisting` walks the parts once:
`ViewWalk`, `CostFindings.ceCellWalk`; #16350, the header-stack walk bounded by the buffer:
`MultipartStack.getTB`) and to 97ae25d428d9 with MT PR 3:

| PR | merged as | analysed as | model of the merged code |
|---|---|---|---|
| #16376 make `DPL_THREADPOOL_SIZE>0` correct (MT PR 3) | 828b3dec855a..97ae25d428d9 (eleven commits) | head 05f35779161f (the same patches) | `EventLoop`'s `fixCfg true` (c03d6903d7fb, 9f222b4cd67e); `OrderedPR3`'s locked model with `Gate.atInit` (f6936991a5b5, 38ca3b1fb042, 97ae25d428d9; `OrderedLeadGap`); `CostResource` (828b3dec855a); `Model`'s `picked`, `getReady`'s sort and `clear`'s log (9e2b6ce72857, c2799350a645, a6e1048abcd7) |

`EventLoop`'s `Code.dev` and `OutboundPR2`'s `Flags.pr2` are the code before it
(historical); the flags of `Outbound` that dev now has are not stated (`OutboundPR2`).

remote/dev then moved to 10e621402a6d (2026-12-25), the revision pinned now:

| PR | merged as | analysed as | model of the merged code |
|---|---|---|---|
| #16394 claim resource offers only when a select succeeds | 10e621402a6d | cb38f82c6641 (identical diff) | `QuotaClaim.Var.current = Var.pr16394` (the evaluator with streams; `dispose` / `handleExpired` are still `Quota.Version.current`) |
| #16395 bound the header lookups of split parts by the part size | 0b9706ca1c16 | not analysed separately | no model change: `getInputTypesFix` and `hvm` read headers as typed messages; the bounded walk is `MultipartStack.getTB` |
| #16396 close writer output files also on Stop | ba8f20061d4b | not analysed | not modelled (AOD writer) |

`Quota.selLoop` keeps the marks of a failed select: as a model of `selectOffer` it is dev up
to 97ae25d428d9 (`QuotaClaim.Var.dev`), historical since 10e621402a6d. The theorems below
about `Quota.Q` (one task) are unaffected: with one stream the marks of a failed select are
used or released by the same stream's next successful select (`QuotaClaim.agree_*` for the
code before, and with #16394 `QuotaClaim.pr16394_owned`, `claim_conserves`).

#16327 (23012edecbb4, run only the dispatch on a worker thread) and #16328 (c9b1f7c42db4,
the SlotArena data structure as in d02b8fc3be05) are merged too; #16330 rewrote
`SlotArena.cxx`/`.h` on top of #16328 and made the relayer use it (`mArenas`,
DataRelayer.h:214).

Historical selectors, kept for the findings they document: `Quota.Version.at6d11` /
`RS.Flags.at6d11` (6d11296827de: #16334 without the G follow-up, path G loses timeslices),
the d02b8fc3be05 arena (`Arena.append`, `Cost.appendC`: regressions 1 and 2), the f03b
expiration assert (`ArenaFindings.expireF03b`), and the first fix of regression 1 alone
(`CostFix1.appendCostF`).

This module restates the headline guarantees for the current code, proved from the
existing ones:

* the driver: `current_ts_safe`, `current_fresh_budget`, `current_offers_freed`,
  `current_no_stall`, `current_no_expiry`, and since the G follow-up `current_no_loss`
  (no timeslice lost while the reader runs) and `current_g2_none`;
* the evaluator: `current_dispose_keeps`, `WithG.withG_started` (every read consumes
  exactly one timeslice), `WithG.withG_no_loss`, `WithG.withG_drain`;
* the SlotArena (last section): `current_arena_inv`, `current_lookups_total`,
  `current_dangling_never_null`, `current_expire_assert_ok`, `current_moves_le`,
  `current_interleaved_moves`, `current_steady_no_alloc`, `current_timeslice_allocs`;
* slot completion (#16342, in `CurrentComplete`): `completeSlot_eq`, `scompleteSlot_eq`,
  `getInputSpan_eq` (no behaviour change), and the arena theorems for the operations of
  `dev`, where the dispatch hands a slot out through `completeSlot` (`OpD`);
* the `CompletedSlots` round trip of #16359, with the `SlotPool` of #16365 (in `CompletedSlots`): `getInputSpanDev_eq`,
  `runDev_eq` (every call gets the arena it completed, the slot keeps the same; the queue
  is idle between calls, so it never refuses: `runRT_fresh`).
-/

namespace DPL.Current

open DPL.RL DPL.RS

/-! ## The driver in `TS` (one reader, consumed-offer count = started count) -/

/-- **Safety, current driver (TS).** No ordering assumption between the reader's and the
sink's metrics is needed any more (`ts_safe`'s `ord` is discharged by #16335). -/
theorem current_ts_safe_TS {ord : Bool} {L : Int} (hL : 0 ≤ L) {s : TS}
    (h : Reach Version.current currentFix ord L s) :
    s.started - s.done ≤ L ∧ s.started - s.done + s.held + sumL s.transit ≤ L :=
  ts_safe hL h (Or.inl rfl)

/-- **Fresh budget, current driver (TS).** In flight counted once (F3 closed). -/
theorem current_fresh_budget_TS {ord : Bool} {L : Int} (hL : 0 ≤ L) {s : TS}
    (h : Reach Version.current currentFix ord L s) (hr : s.rq = []) (hsq : s.sq = []) :
    budget (tsSpec L) s.rs.offered (s.snap currentFix) =
      L - (s.started - s.done) - s.held - sumL s.transit := by
  rw [fresh_budget hL h hr hsq]; simp [currentFix]

/-- **Offers freed, current driver (TS)** (`after_offers_freed` with `fix = true`). -/
theorem current_offers_freed_TS {ord : Bool} {L : Int} (hL : 0 ≤ L) {s s' : TS} {e : Ev}
    (h : Reach Version.current currentFix ord L s)
    (he : e = .deliverReader ∨ e = .deliverSink ∨ e = .deliverOther)
    (hs : s.step Version.current currentFix ord L e = some s') (hr : s'.rq = []) (hsq : s'.sq = [])
    (hroom : 1 ≤ L - (s'.started - s'.done) - s'.held - sumL s.transit) :
    s'.transit = s.transit ++ [1] :=
  after_offers_freed hL h he hs hr hsq (by simpa [currentFix] using hroom)

/-- One call of the current `offerResources`: the end-of-call recompute is redundant. -/
theorem current_end_eq_loop (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap)
    (hq : sp.minQuantum ≤ sp.maxQuantum) :
    (offerResources Version.current sp devs st m).1.available =
      (runLoop Version.current sp devs st m).available :=
  after_end_eq_loop sp devs st m hq

/-- The current gate: a call that sent an offer leaves its own snapshot's budget ≥ 0. -/
theorem current_gate (sp : ResourceSpec) (devs : List DevInfo) (st : ResourceState) (m : Snap)
    (hq : sp.minQuantum ≤ sp.maxQuantum) (hne : (offerResources Version.current sp devs st m).2 ≠ []) :
    0 ≤ budget sp (offerResources Version.current sp devs st m).1.offered m :=
  after_gate sp devs st m hq hne

/-! ## The driver in `RS` (adversarial metrics, the reader's losses as events) -/

/-- Reachable states of the current code. `eager`/`cap` are the environment of part 3 of
`RateStart` (a reader that reads as soon as it can; the in-flight count at which shared
memory blocks it); every theorem below holds for any values unless it says otherwise. -/
abbrev CReach (eager : Bool) (cap L : Int) (s : RS) : Prop :=
  RReach Version.current Var.current (Flags.current eager cap) L s

/-- **Safety, current code.** Any staleness of any metric, any order. -/
theorem current_ts_safe {eager : Bool} {cap L : Int} (hL : 0 ≤ L) {s : RS}
    (h : CReach eager cap L s) :
    s.inFlight ≤ L ∧ s.inFlight + s.held + sumL s.transit ≤ L :=
  pr_safe hL h

/-- The current budget for whatever values the driver has. -/
theorem current_budget_eq {eager : Bool} {cap L : Int} {s : RS} (h : CReach eager cap L s) :
    budget (tsSpec L) s.rs.offered (s.snap Var.current) =
      L - s.inFlight - s.held - sumL s.transit - s.kS - (s.expired - s.se) - (s.done - s.sd) :=
  pr_budget_eq h

/-- **Fresh budget, current code.** With fresh expired/done (started is irrelevant):
`L - inFlight - held - transit - kS`; `kS` is only the reader's last call
(`current_kS_step`): 0 while the reader runs (`current_no_loss`). -/
theorem current_fresh_budget {eager : Bool} {cap L : Int} {s : RS} (h : CReach eager cap L s)
    (he : s.se = s.expired) (hd : s.sd = s.done) :
    budget (tsSpec L) s.rs.offered (s.snap Var.current) =
      L - s.inFlight - s.held - sumL s.transit - s.kS :=
  pr_fresh_budget h he hd

/-- What costs the driver a timeslice: `readGx` (path G taking two or more timeslices,
gone on `dev` with the G follow-up: `Flags.current` has `gfix = true`) and the reader's
last call; B1/B2 (`loseB`) are gone with #16334. -/
theorem current_kS_step {eager : Bool} {cap L : Int} {s s' : RS} {e : REv}
    (hs : s.step Version.current Var.current (Flags.current eager cap) L e = some s')
    (hx : ∀ g m, e ≠ .readGx g m) (heos : e ≠ .eosCall) : s'.kS = s.kS := by
  cases e with
  | loseB => simp [RS.step, Flags.current] at hs
  | _ => exact kS_step hs ⟨by simp, heos, hx⟩

/-- **No loss, current code** (#16334 and the G follow-up, both merged): while the reader
runs, no timeslice is lost, `kS = 0`. -/
theorem current_no_loss {eager : Bool} {cap L : Int} {s : RS} (h : CReach eager cap L s) :
    s.quit = false → s.kS = 0 :=
  pr_no_loss_with_16334 h rfl rfl

/-- With the G follow-up on top of the current code, nothing is lost while the reader runs
(stated before the follow-up was merged; now `current_no_loss`). -/
theorem current_no_loss_gfix {eager : Bool} {cap L : Int} {s : RS}
    (h : RReach Version.current Var.current { Flags.current eager cap with gfix := true } L s) :
    s.quit = false → s.kS = 0 :=
  pr_no_loss_with_16334 h rfl rfl

/-- **Offers freed, current code.** A callback with fresh expired/done offers one timeslice
as soon as `L - inFlight - held - transit - kS ≥ 1`. -/
theorem current_offers_freed {eager : Bool} {cap L : Int} {s : RS} (h : CReach eager cap L s)
    {a c : Int} (hc : a ≤ s.started ∧ c ≤ s.cons) (hq : s.quit = false)
    (hroom : 1 ≤ L - s.inFlight - s.held - sumL s.transit - s.kS) :
    ∃ s', s.step Version.current Var.current (Flags.current eager cap) L
        (.deliver a c s.expired s.done) = some s' ∧ s'.transit = s.transit ++ [1] :=
  pr_offers_freed h hc hq hroom

/-- **No expiry, current code.** Assumptions: an eager reader (`eager = true`) and enough
shared memory for `L` timeframes in flight (`L ≤ cap`); then no timeslice offer expires
while the reader runs. -/
theorem current_no_expiry {cap L : Int} (hL : 0 ≤ L) {s : RS} (h : CReach true cap L s)
    (hcap : L ≤ cap) : s.quit = false → s.expired = 0 :=
  pr_no_expiry hL h rfl hcap

/-! ### The driver's own bound, and why the remaining losses cannot stall the reader -/

/-- One call of the current snapshot keeps `offered ≤ L + expired + done`. -/
theorem bound_callback {v : Version} {L : Int} (p : RS)
    (havail : p.rs.available ≤ L - p.rs.offered + p.expired + p.done)
    (hse : p.se ≤ p.expired) (hsd : p.sd ≤ p.done) (hb : p.rs.offered ≤ L + p.expired + p.done) :
    (p.callback v .pr L).rs.offered ≤ L + p.expired + p.done := by
  have hst : startAvail v (tsSpec L) p.rs (p.snap .pr) ≤ L - p.rs.offered + p.expired + p.done := by
    cases v
    · simp only [startAvail]; exact havail
    · simp only [startAvail]; rw [pr_snap_budget]; omega
  have hsent := sent_le_start v (tsSpec L) (rdevs p.quit) p.rs (p.snap .pr) (hq1 L)
  obtain ⟨c1, -, -⟩ := callback_acct v .pr L p
  rw [c1]
  by_cases hne : (offerResources v (tsSpec L) (rdevs p.quit) p.rs (RS.snap Var.pr p)).2 = []
  · rw [hne]; simp only [sumQ]; omega
  · have := hsent hne; omega

/-- The driver never offers more than `L` plus what came back (expired, done). -/
structure BInv (L : Int) (s : RS) : Prop where
  pinv : PInv L s
  bound : s.rs.offered ≤ L + s.expired + s.done
  /-- before the last call, a loss leaves at least one unit of the limit -/
  kS_lt : s.quit = false → s.kS = 0 ∨ s.kS + 1 ≤ L

theorem binv_step {eager : Bool} {cap L : Int} {s s' : RS} {e : REv} (h : BInv L s)
    (hs : s.step Version.current Var.current (Flags.current eager cap) L e = some s') :
    BInv L s' := by
  have hP := pinv_step h.pinv hs
  have hA := h.pinv.acct
  have hb' : s'.rs.offered ≤ L + s'.expired + s'.done := by
    cases e with
    | deliver a c x d =>
      simp only [RS.step] at hs; split at hs
      · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
        exact bound_callback { s with ss := a, sc := c, se := x, sd := d }
          h.pinv.avail (by simp only; omega) (by simp only; omega) h.bound
      · exact absurd hs (by simp)
    | recv =>
      simp only [RS.step] at hs; split at hs
      · exact absurd hs (by simp)
      · simp only [Option.some.injEq] at hs; subst hs; exact h.bound
    | expire =>
      simp only [RS.step] at hs; split at hs
      · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
        have := h.bound; have := hA.held_nn; simp only; omega
      · exact absurd hs (by simp)
    | _ =>
      simp only [RS.step] at hs; split at hs
      · simp only [Option.some.injEq] at hs; subst hs; have := h.bound; simp only; omega
      · exact absurd hs (by simp)
  refine ⟨hP, hb', ?_⟩
  intro hq'
  have hA' := hP.acct
  have hsum : s'.inFlight + s'.held + sumL s'.transit + s'.kS ≤ L := by
    have := hA'.acctS; simp only [RS.inFlight]; omega
  have hT := sumL_nn _ hA'.transit_pos
  have hH := hA'.held_nn
  cases e with
  | readGx g m =>
    simp only [RS.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      obtain ⟨-, -, -, -, hmh, -, -⟩ := hc
      right; have := hA.done_le; have := hA.held_nn
      have := sumL_nn _ hA.transit_pos
      simp only [RS.inFlight] at hsum ⊢; omega
    · exact absurd hs (by simp)
  | loseB => simp [RS.step, Flags.current] at hs
  | eosCall =>
    simp only [RS.step] at hs; split at hs
    · simp only [Option.some.injEq] at hs; subst hs; simp at hq'
    · exact absurd hs (by simp)
  | deliver a c x d =>
    have hk := kS_step hs ⟨by simp, by simp, by simp⟩
    have hq : s.quit = false := by
      simp only [RS.step] at hs; split at hs
      · simp only [Option.some.injEq] at hs; subst hs; simpa [RS.callback] using hq'
      · exact absurd hs (by simp)
    rw [hk]; exact h.kS_lt hq
  | recv =>
    have hk := kS_step hs ⟨by simp, by simp, by simp⟩
    have hq : s.quit = false := by
      simp only [RS.step] at hs; split at hs
      · exact absurd hs (by simp)
      · simp only [Option.some.injEq] at hs; subst hs; exact hq'
    rw [hk]; exact h.kS_lt hq
  | _ =>
    have hk := kS_step hs ⟨by simp, by simp, by simp⟩
    have hq : s.quit = false := by
      simp only [RS.step] at hs; split at hs
      · simp only [Option.some.injEq] at hs; subst hs; exact hq'
      · exact absurd hs (by simp)
    rw [hk]; exact h.kS_lt hq

theorem reach_binv {eager : Bool} {cap L : Int} (hL : 0 ≤ L) {s : RS} (h : CReach eager cap L s) :
    BInv L s := by
  induction h with
  | init => exact ⟨pinv_init L hL, by simp [RS.init]; omega, fun _ => Or.inl rfl⟩
  | step e _ hs ih => exact binv_step ih hs

/-- **The current driver's bound.** Timeframes in flight, held and in transit, plus every
timeslice lost for the started count, never exceed `L`: the losses come out of the
limit. -/
theorem current_offered_bound {eager : Bool} {cap L : Int} (hL : 0 ≤ L) {s : RS}
    (h : CReach eager cap L s) : s.inFlight + s.held + sumL s.transit + s.kS ≤ L := by
  have i := reach_binv hL h
  have := i.pinv.acct.acctS; have := i.bound; simp only [RS.inFlight]; omega

/-- While the reader runs, the losses leave at least one unit of the limit (`L ≥ 1`):
path G needs two held timeslices to lose one, and a timeframe it starts is in flight.
(Stated for 6d11296827de; on `dev` `kS = 0` while the reader runs, `current_no_loss`.) -/
theorem current_kS_lt {eager : Bool} {cap L : Int} (hL : 1 ≤ L) {s : RS}
    (h : CReach eager cap L s) (hq : s.quit = false) : s.kS + 1 ≤ L := by
  rcases (reach_binv (by omega) h).kS_lt hq with h0 | h1
  · omega
  · exact h1

/-- **No stall, current code.** While the reader runs, once nothing is in flight, held or in
transit, a callback with fresh expired/done offers it a timeslice (`L ≥ 1`). Before #16334
the B1/B2 losses could reach `L` (`QuotaFindings.stall_limit2`, historical). -/
theorem current_no_stall {eager : Bool} {cap L : Int} (hL : 1 ≤ L) {s : RS}
    (h : CReach eager cap L s) (hq : s.quit = false)
    (h0 : s.inFlight = 0 ∧ s.held = 0 ∧ sumL s.transit = 0) {a c : Int}
    (hc : a ≤ s.started ∧ c ≤ s.cons) :
    ∃ s', s.step Version.current Var.current (Flags.current eager cap) L
        (.deliver a c s.expired s.done) = some s' ∧ s'.transit = s.transit ++ [1] :=
  current_offers_freed h hc hq (by have := current_kS_lt hL h hq; omega)

/-- **Historical (6d11296827de, before the G follow-up).** The G2 loss was reachable in
the driver model: with `L = 2`, two timeslices
offered and received, a G read takes both for one timeframe; after it finishes, nothing
is in flight, held or in transit, and the fresh budget is 1, not 2. -/
theorem at6d11_g2_rs :
    ((RS.init 2).run Version.current Var.current (Flags.at6d11 true 2) 2
      [.deliver 0 0 0 0, .deliver 0 0 0 0, .recv, .recv, .readGx 1 2, .finish]).map
      (fun s => (s.inFlight, s.held, s.transit, s.kS, budget (tsSpec 2) s.rs.offered
        { s.snap Var.current with expired := s.expired, disposed := s.done })) =
      some (0, 0, [], 1, 1) := by decide

/-! ## The reader's evaluator -/

/-- **dispose keeps, current code** (#16334): `dispose` never lowers what the reader holds. -/
theorem current_dispose_keeps (l : List Quota.Offer) (i : Nat) (h : Quota.NN l) (f : Quota.Fld) :
    Quota.heldL f (Quota.dispose Quota.Version.current i l) = Quota.heldL f l :=
  Quota.dispose_keeps .full (by decide) l i h f

/-- **Historical (6d11296827de).** Path G lost one timeslice for the started count
(`QuotaFindings.g2_pr`); on `dev` it does not (`WithG.withG_g2`, `current_g2_none`). -/
theorem at6d11_g2_leaks : (Quota.runQ Quota.Version.at6d11 5 Quota.g2).map Quota.Q.leakS = some 1 :=
  Quota.g2_current

/-- Path G on `dev` (0d267ec5d787): the G2 trace loses nothing. -/
theorem current_g2_none : (Quota.runQ Quota.Version.current 5 Quota.g2).map Quota.Q.leakS = some 0 := by
  decide

/-! ## With the G follow-up ("DPL: forget the user of an expired offer")

The follow-up resets `user` of every offer `handleExpired` takes from `mExpiredOffers`
(before the `sharedMemory < 0 && timeslices < 0` test, so in both of its branches): that is
`expireOne .full`, so the evaluator with it is `Quota.Version.full`
(`Quota.Version.currentWithG`), and the driver's flags are `Flags.current` with
`gfix := true` (`Flags.currentWithG`). It is merged as 77566675517a, so since
0d267ec5d787 these are `Quota.Version.current` and `Flags.current` themselves
(`currentWithG_eq`), and the `current_*` theorems above already hold for it. `withG_started` closes the gap between the two models: with it, every
read of the reader consumes exactly one timeslice, so there is no `readG`/`readGx` event,
which is what `gfix = true` assumes. -/

/-- The current flags with the G follow-up. -/
def Flags.currentWithG (eager : Bool) (cap : Int) : Flags :=
  { Flags.current eager cap with gfix := true }

/-- Since 77566675517a the G follow-up is the current code. -/
theorem currentWithG_eq (eager : Bool) (cap : Int) :
    Flags.currentWithG eager cap = Flags.current eager cap ∧
    Quota.Version.currentWithG = Quota.Version.current := ⟨rfl, rfl⟩

namespace WithG

open Quota

/-- The timeslices of the offers the reader owns (`user == task`), valid or not: what the
timeslice consumer walks. -/
def mineL (f : Fld) : List Offer → Int
  | [] => 0
  | o :: os => (if o.mine then f.get o else 0) + mineL f os

theorem mineL_nonneg (f : Fld) : ∀ (l : List Offer), AllGood l → 0 ≤ mineL f l
  | [], _ => by simp [mineL]
  | o :: os, hg => by
    rw [allGood_cons] at hg
    have ih := mineL_nonneg f os hg.2
    simp only [mineL]
    by_cases hm : o.mine = true
    · have hv : o.valid = true := by
        cases hvo : o.valid
        · have := (hg.1.2 hvo).1; simp [this] at hm
        · rfl
      have := hg.1.1 hv
      cases f <;> simp [hm, Fld.get] <;> omega
    · simp [hm]; omega

/-- A `selectOffer` that returns `enough` leaves the reader owning at least one timeslice. -/
theorem selLoop_enough (R : Int) (exp : Nat → Bool) : ∀ (l : List Offer) (i : Nat) (aS aT : Int),
    AllGood l → (selLoop R exp i aS aT l).2.1 = true → 1 ≤ aT + mineL .ts (selLoop R exp i aS aT l).1
  | [], _, _, _, _, h => by simp [selLoop] at h
  | o :: os, i, aS, aT, hg, h => by
    rw [allGood_cons] at hg
    have hnn : 0 ≤ (if o.mine then o.ts else 0) := by
      by_cases hm : o.mine = true
      · have hv : o.valid = true := by
          cases hvo : o.valid
          · have := (hg.1.2 hvo).1; simp [this] at hm
          · rfl
        have := hg.1.1 hv; simp [hm]; omega
      · simp [hm]
    unfold selLoop at h ⊢
    by_cases hv : o.valid = true
    · simp only [hv, ite_true] at h ⊢
      split
      · rename_i hx; simp only [hx, ite_true] at h
        have := selLoop_enough R exp os (i + 1) aS aT hg.2 h
        simp only [mineL, Fld.get] at this ⊢; omega
      · rename_i hx; simp only [hx] at h
        split
        · rename_i hsc
          have h1 : 1 ≤ aT + o.ts := by
            unfold score at hsc
            split at hsc; · simp at hsc
            split at hsc; · simp at hsc
            split at hsc; · simp at hsc
            split at hsc
            · rename_i hh; exact hh.2
            · simp at hsc
          have := mineL_nonneg .ts os hg.2
          simp only [mineL, Fld.get, ite_true]; omega
        · rename_i hsc; simp only [hsc] at h
          have := selLoop_enough R exp os (i + 1) (aS + o.shm) (aT + o.ts) hg.2 h
          simp only [mineL, Fld.get, ite_true]; omega
        · rename_i hsc; simp only [hsc] at h
          have := selLoop_enough R exp os (i + 1) aS aT hg.2 h
          simp only [mineL, Fld.get] at this ⊢; omega
    · have hv' : o.valid = false := by simpa using hv
      simp only [hv', Bool.false_eq_true, ite_false] at h ⊢
      have := selLoop_enough R exp os (i + 1) aS aT hg.2 h
      simp only [mineL, Fld.get] at this ⊢; omega

/-- The shared-memory consumer does not touch timeslices or owners. -/
theorem mineL_cons_shm : ∀ (b : Int) (l : List Offer), mineL .ts (cons .shm b l).1 = mineL .ts l
  | _, [] => by simp [cons]
  | b, o :: os => by
    unfold cons
    by_cases hm : o.mine = true
    · simp only [hm, ite_true]
      split
      · simp [mineL, Fld.set, Fld.get, hm]
      · have := mineL_cons_shm (b - min b (Fld.get .shm o)) os
        simp [mineL, Fld.set, Fld.get, hm] at this ⊢; omega
    · have hm' : o.mine = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ite_false]
      have := mineL_cons_shm b os
      simp [mineL, hm'] at this ⊢; omega

/-- A consumer that is owed no more than the reader owns takes exactly what it is owed. -/
theorem cons_exact : ∀ (l : List Offer) (b : Int), AllGood l → 0 ≤ b → b ≤ mineL .ts l →
    (cons .ts b l).2 = b
  | [], b, _, hb, h => by simp [mineL] at h; simp [cons]; omega
  | o :: os, b, hg, hb, h => by
    rw [allGood_cons] at hg
    unfold cons
    by_cases hm : o.mine = true
    · simp only [hm, ite_true]
      simp only [mineL, hm, ite_true, Fld.get] at h
      split
      · rename_i hle; simp only [Fld.get] at hle ⊢; omega
      · rename_i hle
        simp only [Fld.get] at hle ⊢
        have hmin : min b o.ts = o.ts := by omega
        rw [hmin] at hle ⊢
        have := cons_exact os (b - o.ts) hg.2 (by omega) (by omega)
        simp only [this]; omega
    · have hm' : o.mine = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ite_false]
      simp only [mineL, hm', Bool.false_eq_true, ite_false] at h
      exact cons_exact os b hg.2 hb (by omega)

/-- **Every read consumes exactly one timeslice** (G follow-up): the reader's
`timeslice-offer-number-consumed` equals the timeframes it read (`timeslices-started`). -/
theorem withG_started {R : Int} {n : Nat} {q : Q} (h : QReach Quota.Version.currentWithG R n q) :
    q.consTs = q.reads := by
  induction h with
  | init => rfl
  | @step q q' e hr hs ih =>
    have hg := (qreach_inv hr).1
    cases e with
    | offers ps =>
      simp only [Q.step] at hs; split at hs
      · simp only [Option.some.injEq] at hs; subst hs; exact ih
      · simp at hs
    | select ex b =>
      simp only [Q.step] at hs; split at hs
      · rename_i hb
        have hsel := selLoop_spec R (fun i => ex.contains i) q.slots 0 0 0 hg
        have hen := selLoop_enough R (fun i => ex.contains i) q.slots 0 0 0 hg
        generalize selLoop R (fun i => ex.contains i) 0 0 0 q.slots = r at hs hsel hen
        obtain ⟨sl, en, pushed⟩ := r
        cases en
        · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hs; subst hs; exact ih
        · simp only [ite_true, Option.some.injEq] at hs; subst hs
          have h1 := hen rfl
          have c1 := cons_spec .shm sl b hb hsel.1
          have hc := cons_exact (cons .shm b sl).1 1 c1.1 (by decide)
            (by rw [mineL_cons_shm]; simpa using h1)
          simp only [hc]; omega
      · simp at hs

/-- **No loss, evaluator with the G follow-up.** Every timeslice the reader received is
started (`timeslices-started`, the driver's count since #16335), expired, held, or dropped
on the logged "losts" path: path G (`g2_pr`) is gone. -/
theorem withG_no_loss {R : Int} {n : Nat} {q : Q} (h : QReach Quota.Version.currentWithG R n q) :
    q.recvTs = q.reads + q.expTs + q.held + q.dropTs := by
  have := (full_conserves h).1; have := withG_started h; omega

theorem withG_leakS {R : Int} {n : Nat} {q : Q} (h : QReach Quota.Version.currentWithG R n q) :
    q.leakS = 0 := by
  have := withG_no_loss h; simp only [Q.leakS]; omega

/-- The G2 trace with the follow-up: the second timeslice stays held. -/
theorem withG_g2 : (runQ Quota.Version.currentWithG 5 g2).map Q.leakS = some 0 := by decide

/-- **Drain, evaluator with the G follow-up** (`full_drain`): 10 s without new offers
and one `selectOffer` give everything back. -/
theorem withG_drain {R : Int} {n : Nat} {q : Q} (h : QReach Quota.Version.currentWithG R n q) :
    ∃ q', q.step Quota.Version.currentWithG R (.select (List.range q.slots.length) 0) = some q' ∧
      q'.held = 0 ∧ q'.recvTs = q'.reads + q'.expTs + q'.dropTs := by
  obtain ⟨q', hs, hh, -, -, -⟩ := full_drain h
  have := withG_no_loss (QReach.step _ h hs)
  exact ⟨q', hs, hh, by omega⟩

end WithG

/-! ### The driver with the G follow-up -/

abbrev CReachG (eager : Bool) (cap L : Int) (s : RS) : Prop :=
  RReach Version.current Var.current (Flags.currentWithG eager cap) L s

/-- **No loss, current code with the G follow-up.** While the reader runs, no timeslice is
lost for the started count (`kS = 0`). -/
theorem currentWithG_no_loss {eager : Bool} {cap L : Int} {s : RS} (h : CReachG eager cap L s) :
    s.quit = false → s.kS = 0 :=
  pr_no_loss_with_16334 h rfl rfl

/-- **Offers freed, current code with the G follow-up.** A callback with fresh
expired/done offers one timeslice as soon as `inFlight + held + transit < L`: no `kS`
term. -/
theorem currentWithG_offers_freed {eager : Bool} {cap L : Int} {s : RS} (h : CReachG eager cap L s)
    {a c : Int} (hc : a ≤ s.started ∧ c ≤ s.cons) (hq : s.quit = false)
    (hroom : s.inFlight + s.held + sumL s.transit < L) :
    ∃ s', s.step Version.current Var.current (Flags.currentWithG eager cap) L
        (.deliver a c s.expired s.done) = some s' ∧ s'.transit = s.transit ++ [1] :=
  pr_live_16334 h rfl rfl hc hq hroom

/-- **No stall, current code with the G follow-up.** While the reader runs, once nothing is
in flight, held or in transit, a callback with fresh expired/done offers it a timeslice
(`L ≥ 1`), and the whole limit stays available (`currentWithG_fresh_budget`). -/
theorem currentWithG_no_stall {eager : Bool} {cap L : Int} (hL : 1 ≤ L) {s : RS}
    (h : CReachG eager cap L s) (hq : s.quit = false)
    (h0 : s.inFlight = 0 ∧ s.held = 0 ∧ sumL s.transit = 0) {a c : Int}
    (hc : a ≤ s.started ∧ c ≤ s.cons) :
    ∃ s', s.step Version.current Var.current (Flags.currentWithG eager cap) L
        (.deliver a c s.expired s.done) = some s' ∧ s'.transit = s.transit ++ [1] :=
  currentWithG_offers_freed h hc hq (by omega)

/-- **Fresh budget, current code with the G follow-up.** While the reader runs, with
fresh expired/done the budget is exactly `L - inFlight - held - transit`. -/
theorem currentWithG_fresh_budget {eager : Bool} {cap L : Int} {s : RS} (h : CReachG eager cap L s)
    (hq : s.quit = false) (he : s.se = s.expired) (hd : s.sd = s.done) :
    budget (tsSpec L) s.rs.offered (s.snap Var.current) =
      L - s.inFlight - s.held - sumL s.transit := by
  rw [pr_fresh_budget h he hd, currentWithG_no_loss h hq]; omega

/-! ## consumeExisting -/

/-- The current `consumeExistingInputsForTimeslice` (d3a409de2754) leaves a well-formed
cell of the same length, every payload moved out. -/
theorem current_consumeExisting_wf (r : List Arena.Msg) (h : Arena.WF r = true) :
    Arena.WF (Arena.moveOut Arena.kCurrent r) = true ∧ (Arena.moveOut Arena.kCurrent r).length = r.length :=
  Arena.moveOut_spec _ r h

/-! ## The SlotArena (#16330 with both performance fixes, 0d267ec5d787)

The arena on `dev` is `CostFix2.SArena`: `appendToInput` is `CostFix2.sappend`
(SlotArena.cxx:45-76), `prepareAppend` + `AppendRef::finish` is `CostFix2.scold`
(SlotArena.cxx:78-95, SlotArena.h:64), and `consumeAllInputsForTimeslice` leaves a fresh
arena whose buffer reserves the size of the one handed out (DataRelayer.cxx:884-900,
`ArenaCurrent.sconsumeAllHintC`). The operations of the relayer on one slot's arena are
`ArenaCurrent.OpC`. -/

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
/-- **The arena invariant is preserved by every operation**: after any sequence of relayer
operations (relay, expire, drop, consumeAll, prune, consumeExisting) from a fresh slot,
every cell is whole header/payload groups and cells do not overlap (`SInv`). -/
theorem current_arena_inv (os : List OpC) (n : Nat) (b : SArena)
    (hrun : os.foldlM stepC (sfresh n) = some b) : SInv b :=
  runC_inv os _ b (sfresh_inv n) hrun

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
/-- **Lookups are total**: every part a cell holds has a header and a payload. -/
theorem current_lookups_total (os : List OpC) (n : Nat) (b : SArena)
    (hrun : os.foldlM stepC (sfresh n) = some b) {i p : Nat} (hi : i < b.n)
    (hp : p < nparts (cellView b.base i)) :
    (∃ sp si, getHeader (cellView b.base i) p = .ok (.hdr sp si)) ∧
    ∃ m, getPayload (cellView b.base i) p = .ok m :=
  runC_lookups_total os n b hrun hi hp

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
/-- **No null first message in `processDanglingInputs`**: the check finds a header or an
empty cell. -/
theorem current_dangling_never_null (os : List OpC) (n : Nat) (b : SArena)
    (hrun : os.foldlM stepC (sfresh n) = some b) {i : Nat} (hi : i < b.n) :
    danglingHead (cellView b.base i) = .absent ∨ danglingHead (cellView b.base i) = .present :=
  runC_dangling_never_null os n b hrun hi

open DPL.Arena DPL.CostFix2 DPL.ArenaCurrent in
/-- **The stale-span assert is fixed**: with asserts compiled in, expiring an input keeps
the invariant, leaves exactly the handler's `[header, payload]`, and the asserts on the
re-read cell pass (`ArenaFindings.expireF03b_throws` is the historical failure). -/
theorem current_expire_assert_ok {a : SArena} (h : SInv a) {i : Nat} (hi : i < a.n) :
    SInv (sexpire true a i).1 ∧ cellView (sexpire true a i).1.base i = expired ∧
    (sexpire true a i).2 = .ok () :=
  sexpire_ok h hi true

open DPL.Arena DPL.Cost DPL.CostFix2 DPL.ArenaCurrent in
/-- **At most 17 moves per message, in any arrival order**: whatever the slot's previous
timeslice left (arena `A`), the next timeslice of `N` messages, relayed from the arena
`consumeAll` leaves behind with the capacity hint, makes at most `17·N` moves; its buffer
is at most `4·N` long. (Before the fixes: `K(K+1)` for K inputs × 1 part in order,
`Cost.inOrder1_new`, and `≥ K·P(P−1)` interleaved, `Cost.relocLB_interleaved`.) -/
theorem current_moves_le (A : SArena) (K : Nat) (t : List (Nat × List Msg)) (hk : ∀ x ∈ t, x.1 < K) :
    (runW sappendC (sconsumeAllHintC A).1.2 t).2.moves ≤ 17 * msgs t ∧
    (runW sappendC (sconsumeAllHintC A).1.2 t).1.1.len ≤ 4 * msgs t :=
  ArenaCurrent.current_moves_le A K t hk

open DPL.Arena DPL.Cost DPL.CostFix2 DPL.ArenaCurrent in
/-- K inputs × P parts interleaved: at most `34·K·P` moves. -/
theorem current_interleaved_moves (A : SArena) (K P : Nat) :
    (runW sappendC (sconsumeAllHintC A).1.2 (Cost.interleaved K P)).2.moves ≤ 34 * K * P :=
  current_interleaved A K P

open DPL.Arena DPL.Cost DPL.CostFix2 DPL.ArenaCurrent in
/-- **0 allocations while relaying, in steady state**: if the slot's next timeslice ends
with a buffer no larger than the one just handed out, relaying it allocates nothing. -/
theorem current_steady_no_alloc (n c : Nat) (t t' : List (Nat × List Msg))
    (hss : (sfoldA (sfresh n) t').len ≤ (sfoldA (sfresh n) t).len) :
    (runW sappendC (sconsumeAllHintC (runW sappendC (sfresh n, c) t).1.1).1.2 t').2.alloc = 0 :=
  current_steady n c t t' hss

open DPL.Arena DPL.Cost DPL.CostFix2 DPL.ArenaCurrent in
/-- The whole steady-state cycle of a slot (hand out with the hint, relay the next
timeslice) costs exactly the consume's allocations: the cell table and the pre-sized
buffer, 2 (1 after an empty timeslice), for any number of inputs and parts. Before the
fixes the K×1 cycle made `K + 1`, the old vector cache `2K + 1`. -/
theorem current_timeslice_allocs (n c : Nat) (t t' : List (Nat × List Msg))
    (hss : (sfoldA (sfresh n) t').len ≤ (sfoldA (sfresh n) t).len) :
    (sconsumeAllHintC (runW sappendC (sfresh n, c) t).1.1).2.alloc +
      (runW sappendC (sconsumeAllHintC (runW sappendC (sfresh n, c) t).1.1).1.2 t').2.alloc =
      1 + (if (runW sappendC (sfresh n, c) t).1.1.len = 0 then 0 else 1) :=
  current_timeslice_steady n c t t' hss

end DPL.Current
