import DplLean.RateStartFindings
import DplLean.QuotaFindings
import DplLean.ArenaNull

/-!
# The current code: O2 remote/dev 6d11296827de (2026-12-12)

The modules analysed the rate limiting of the AOD reader as a sequence of PRs, each with a
"before" and an "after" version. All of them are now merged on remote/dev:

| PR | merged as | analysed as | model of the merged code |
|---|---|---|---|
| #16324 offer on the metrics just received | 8d804ce4c732 | 13e8aa994042 (identical diff) | `RL.Version.current = .after` |
| #16334 keep the timeslices of a disposed offer | 8b3e550f4c93 | 9950b3c61309 (identical diff of ComputingQuotaEvaluator.cxx) | `Quota.Version.current = .pr` |
| #16335 offerConsumed = Σ timeslices-started | 6d11296827de | 0abd680db756 (the one-line change of ArrowSupport.cxx:510) | `RS.Var.current = .pr`, `RL.currentFix = true` |
| "keep every payload when consuming existing inputs" | d3a409de2754 | 4ba89c85b794 (identical diff) | `Arena.kCurrent = kFix` |

#16327 (23012edecbb4, run only the dispatch on a worker thread) and #16328 (c9b1f7c42db4,
the SlotArena data structure, byte-identical to the analysed d02b8fc3be05 copy) are merged
too; neither changes the offers or the metrics (#16327 moves `processDanglingInputs` and
the end of stream into `doHousekeeping`, called from `run_completion` after `dispose`,
DataProcessingDevice.cxx:276, :1715). The relayer's use of the arena (#16330) is open.

Not merged: the G follow-up (`handleExpired` resetting `user`, ComputingQuotaEvaluator.cxx
:299-339 still keeps it), so the current flags are `RS.Flags.current` with `gfix = false`.

This module restates the headline guarantees for the current code, proved from the
existing ones, and adds two that only make sense for it:

* `current_offered_bound` / `current_kS_lt`: the driver's own bound
  `inFlight + held + transit + kS ≤ L`, and with it the losses that remain after #16334
  (path G taking two timeslices, `readGx`; `QuotaFindings.g2_current`) can lower the
  effective limit to 1 but never to 0 while the reader runs (`current_no_stall`).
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
`L - inFlight - held - transit - kS`; `kS` are the G2 losses and the reader's last call
(`current_kS_step`). -/
theorem current_fresh_budget {eager : Bool} {cap L : Int} {s : RS} (h : CReach eager cap L s)
    (he : s.se = s.expired) (hd : s.sd = s.done) :
    budget (tsSpec L) s.rs.offered (s.snap Var.current) =
      L - s.inFlight - s.held - sumL s.transit - s.kS :=
  pr_fresh_budget h he hd

/-- What still costs the current driver a timeslice: only `readGx` (path G taking two
or more timeslices) and the reader's last call; B1/B2 (`loseB`) are gone with #16334. -/
theorem current_kS_step {eager : Bool} {cap L : Int} {s s' : RS} {e : REv}
    (hs : s.step Version.current Var.current (Flags.current eager cap) L e = some s')
    (hx : ∀ g m, e ≠ .readGx g m) (heos : e ≠ .eosCall) : s'.kS = s.kS := by
  cases e with
  | loseB => simp [RS.step, Flags.current] at hs
  | _ => exact kS_step hs ⟨by simp, heos, hx⟩

/-- With the G follow-up on top of the current code, nothing is lost while the reader runs. -/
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
path G needs two held timeslices to lose one, and a timeframe it starts is in flight. -/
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

/-- The G2 loss is reachable in the current driver model: with `L = 2`, two timeslices
offered and received, a G read takes both for one timeframe; after it finishes, nothing
is in flight, held or in transit, and the fresh budget is 1, not 2. -/
theorem current_g2_rs :
    ((RS.init 2).run Version.current Var.current (Flags.current true 2) 2
      [.deliver 0 0 0 0, .deliver 0 0 0 0, .recv, .recv, .readGx 1 2, .finish]).map
      (fun s => (s.inFlight, s.held, s.transit, s.kS, budget (tsSpec 2) s.rs.offered
        { s.snap Var.current with expired := s.expired, disposed := s.done })) =
      some (0, 0, [], 1, 1) := by decide

/-! ## The reader's evaluator -/

/-- **dispose keeps, current code** (#16334): `dispose` never lowers what the reader holds. -/
theorem current_dispose_keeps (l : List Quota.Offer) (i : Nat) (h : Quota.NN l) (f : Quota.Fld) :
    Quota.heldL f (Quota.dispose Quota.Version.current i l) = Quota.heldL f l :=
  Quota.dispose_keeps .pr (by decide) l i h f

/-- Path G is still present: one timeslice lost for the started count (`QuotaFindings.g2_pr`). -/
theorem current_g2_leaks : (Quota.runQ Quota.Version.current 5 Quota.g2).map Quota.Q.leakS = some 1 :=
  Quota.g2_current

/-! ## consumeExisting -/

/-- The current `consumeExistingInputsForTimeslice` (d3a409de2754) leaves a well-formed
cell of the same length, every payload moved out. -/
theorem current_consumeExisting_wf (r : List Arena.Msg) (h : Arena.WF r = true) :
    Arena.WF (Arena.moveOut Arena.kCurrent r) = true ∧ (Arena.moveOut Arena.kCurrent r).length = r.length :=
  Arena.moveOut_spec _ r h

end DPL.Current
