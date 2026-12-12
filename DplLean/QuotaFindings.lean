import DplLean.Quota
import DplLean.RateLimit

/-!
# #16334: timeslices lost in `dispose`, and what they do to the driver

Part 1: traces of `DPL.Quota.Q` (kernel `decide`), shared memory in MB units, request
`R = 100` (the reader's 100 MB), `n + 1` slots.

Part 2: the driver model `DPL.RL.TS` extended with a `lose` step (a timeslice leaves the
reader's held offers without being reported). Each lost timeslice permanently lowers the
effective `--timeframes-rate-limit` by one (`lost_inv`); with `k ≥ L` lost the reader
holds nothing, nothing is in transit and it never reads again (`lost_never_reads`).

## Why `DPL.RL` did not find it

`TS.held` is the abstraction `α(q) = Σ timeslices of the valid offers` (`Quota.Q.held`),
and `TS.read` is `held - 1, started + 1`: it assumes that one computation of the reader
(`selectOffer` → consumers → `handleExpired` → `dispose`) removes exactly the one
timeslice it reports. That is the unproved assumption "dispose loses no timeslices"
(equivalently: held offers are conserved, `offered = started + expired + held + transit`
is `Inv.acct`). It is false before #16334: `dispose` walks every offer with
`user == task` — not only those this computation selected or took from, but also those
an earlier `selectOffer` marked `More` and that a later walk skipped (`B1`), or a
coalesced offer that carried both resources (`B2`) — and invalidates it on
`sharedMemory <= 0` alone. The timeslices in it are neither consumed nor expired: an
invalid slot is skipped by `selectOffer` (so never pushed to `mExpiredOffers`) and is
overwritten by `updateOffers`. A count of timeslices cannot represent "a timeslice in an
offer whose shared memory ran out", and TS also had no shared memory at all ("TS
assumes enough shm"), so the coupling of the two resources in one offer, and the
`user` marks surviving a failed `selectOffer`, were outside the model. "Coalescing
preserves the sums" is true (`updateOffers_spec`) but beside the point: B1 needs no
coalescing.
-/

namespace DPL.Quota

def runQ (v : Version) (n : Nat) (es : List QEv) : Option Q := (Q.init n).run v 100 es

def obs (q : Q) : Int × Int × Int × Int × Int := (q.recvTs, q.consTs, q.expTs, q.held, q.leak)

/-! ## B1: a `More` mark from a failed `selectOffer` (no coalescing, no expiry)

4 slots. (1) the driver's offers arrive: shm → slot 1, ts → slot 2, ts → slot 3
(`pending.back()` first). (2) the reader runs on slots 1+2. (3) no shared memory: the
walk marks slot 3 `More` (user = reader) and ends without `Enough`. (4) shm → slot 1,
ts → slot 2. (5) the walk stops with `Enough` at slot 2; the timeslice is taken from
slot 2; `dispose` resets slot 3's user and, before #16334, invalidates it because it has
no shared memory: its timeslice is gone. -/
def b1 : List QEv :=
  [.offers [tsOffer 1, tsOffer 1, shmOffer 100], .select [] 100, .select [] 0,
   .offers [tsOffer 1, shmOffer 100], .select [] 100]

/-- Before: 3 received, 2 consumed, 0 expired, 0 held: 1 lost. -/
theorem b1_before : (runQ .before 3 b1).map obs = some (3, 2, 0, 0, 1) := by decide
/-- With #16334 the timeslice stays in a valid offer. -/
theorem b1_pr : (runQ .pr 3 b1).map obs = some (3, 2, 0, 1, 0) := by decide

/-- ... and the next computation uses it without any new timeslice offer: shared memory
alone is enough (`leftover_selectable`). -/
theorem b1_pr_reused :
    (runQ .pr 3 (b1 ++ [.offers [shmOffer 100], .select [] 100])).map obs = some (3, 3, 0, 0, 0) := by
  decide

/-! ## B2: coalescing (the PR description's example)

2 slots, slot 1 holds a shm offer, two timeslice offers arrive: no invalid slot, so both
are coalesced into slot 1 (`lastValid`), which now holds 100 MB and 2 timeslices. The
reader uses it, sends 100 MB: shared memory 0, 1 timeslice left; before #16334 dispose
invalidates it. -/
def b2 : List QEv := [.offers [shmOffer 100], .offers [tsOffer 1, tsOffer 1], .select [] 100]

theorem b2_before : (runQ .before 1 b2).map obs = some (2, 1, 0, 0, 1) := by decide
theorem b2_pr : (runQ .pr 1 b2).map obs = some (2, 1, 0, 1, 0) := by decide

/-- Two B1 episodes lose two timeslices: with `--timeframes-rate-limit 2` that is the
whole budget (see `lost_never_reads` below). -/
theorem b1_twice_before :
    (runQ .before 3 (b1 ++ b1)).map Q.leak = some 2 := by decide

/-! ## G: a residual leak after #16334 (`handleExpired` keeps `user`)

`handleExpired` sets an expired offer to `sharedMemory = timeslices = -1`, `valid = false`
but leaves `user`. If the offer had been marked `More` and expires in a `selectOffer`
that fails (DataProcessingDevice.cxx calls `handleExpired` without `dispose` then), it
stays "owned" by the reader. The consumers do not look at `valid`: the timeslice
consumer takes `min(1, -1) = -1` from it, so it then takes 2 from the next offers and
reports `min(-1 + 1, 1) = 0`. Needs a shared-memory offer to expire (10 s without
`Enough`) while a timeslice offer sits in a higher slot.

4 slots: shm A → 1, shm S → 2; A expires, S marked `More`; shm B → 1, ts T → 3; B and S
expire, S keeps its mark (ghost); shm C → 1; the reader runs on C + T. -/
def ghost : List QEv :=
  [.offers [shmOffer 100, shmOffer 100], .select [1] 0,
   .offers [tsOffer 1, shmOffer 100], .select [1, 2] 0,
   .offers [shmOffer 100], .select [] 100]

theorem ghost_pr : (runQ .pr 3 ghost).map obs = some (1, 0, 0, 0, 1) := by decide
theorem ghost_full : (runQ .full 3 ghost).map obs = some (1, 1, 0, 0, 0) := by decide

/-! ### G against the started count (the driver after #16335)

Since #16335 (6d11296827de) the driver counts a timeslice as consumed when the reader
*starts* a timeframe (`timeslices-started` = `Q.reads`), not by
`timeslice-offer-number-consumed` (`Q.consTs`). `leakS` is the leak for that count:
timeslices received but neither started, expired, held nor dropped. In `ghost` the
consumer takes `-1` from the ghost and then exactly one real timeslice: a plain read for
the started count (`ghost_pr_started`, as the #16335 analysis said). But when *two* real
offers owned by the reader follow the ghost, it takes both for one timeframe
(`g2_pr`): one timeslice is lost for the started count too, with #16334 merged
(remote/dev 6d11296827de, `Version.at6d11`, historical). Not with the G follow-up (`g2_full`,
the code on remote/dev 0d267ec5d787).

6 slots. (1) shm F1 → 1, F2 → 2, G (half the request) → 3, E → 4, ts Y → 5. (2) F1, F2,
E expire; G and Y are marked `More`; the select fails. (3) shm P1 → 1, P2 → 2, ts X → 4.
(4) P1, P2 and G expire (G becomes a ghost: user kept), X is marked `More`, Y keeps its
mark; the select fails. (5) shm C → 1. (6) the reader runs on C + X; the timeslice
consumer walks C (0), the ghost (−1), X (1), Y (1): it takes X *and* Y and reports
`min(1, 1) = 1`. -/
def Q.leakS (q : Q) : Int := q.recvTs - q.reads - q.expTs - q.held - q.dropTs

def obsS (q : Q) : Int × Int × Int × Int × Int × Int :=
  (q.recvTs, q.reads, q.expTs, q.held, q.leak, q.leakS)

theorem ghost_pr_started : (runQ .pr 3 ghost).map Q.leakS = some 0 := by decide

def g2 : List QEv :=
  [.offers [tsOffer 1, shmOffer 100, shmOffer 50, shmOffer 100, shmOffer 100], .select [1, 2, 4] 0,
   .offers [tsOffer 1, shmOffer 100, shmOffer 100], .select [1, 2, 3] 0,
   .offers [shmOffer 100], .select [] 100]

/-- Current (#16334 merged, G not fixed): 2 received, 1 started, none held: one lost for
both counts. -/
theorem g2_pr : (runQ .pr 5 g2).map obsS = some (2, 1, 0, 0, 1, 1) := by decide
theorem g2_current : (runQ .at6d11 5 g2).map Q.leakS = some 1 := by decide
/-- With the G follow-up the second timeslice stays held. -/
theorem g2_full : (runQ .full 5 g2).map obsS = some (2, 1, 0, 1, 0, 0) := by decide

/-! ## U: the logged "losts" path of `updateOffers`

Only with no valid slot and more pending offers than slots: slot 0 must have been
coalesced into (runtime becomes 10000) and expired. With 32 slots it needs 33 offers
pending at once; it is logged as an error. Counted in `dropTs`, not in `leak`. -/
def u : List QEv := [.offers [tsOffer 1], .select [0] 0, .offers [tsOffer 1, tsOffer 1]]
theorem u_dropped : (runQ .full 0 u).map (fun q => (q.recvTs, q.expTs, q.held, q.dropTs, q.leak)) =
    some (3, 1, 1, 1, 0) := by decide

/-- #16334's dispose never lowers what the reader holds (any list whose valid offers are
non-negative, which holds in every version). -/
theorem pr_dispose_drops_nothing (l : List Offer) (i : Nat) (h : NN l) (f : Fld) :
    heldL f (dispose .pr i l) = heldL f l := dispose_keeps .pr (by decide) l i h f

end DPL.Quota

/-! ## Part 2: lost timeslices in the driver model -/

namespace DPL.RL

/-- `offered` shifted by `k`. -/
def TS.shift (k : Int) (s : TS) : TS := { s with rs := { s.rs with offered := s.rs.offered - k } }

def Loop.shift (k : Int) (a : Loop) : Loop := { a with offered := a.offered - k }

theorem loopBody_shift (sp : ResourceSpec) (a : Int) (devs : List DevInfo) (ldo : Nat) (k : Int)
    (acc : Loop) (di : Nat) :
    loopBody { sp with maxAvailable := a } devs ldo (acc.shift k) di = (loopBody sp devs ldo acc di).shift k := by
  rcases acc with ⟨av, off, po, lc, ofs, st⟩
  cases st
  · unfold loopBody Loop.shift
    simp only [Bool.false_eq_true, ite_false]
    by_cases h2 : av < po
    · simp [h2]
    · simp only [h2, ite_false]
      split
      · rfl
      · split
        · simp; omega
        · rfl
  · simp [loopBody, Loop.shift]

theorem foldl_shift (sp : ResourceSpec) (a : Int) (devs : List DevInfo) (ldo : Nat) (k : Int) :
    ∀ (l : List Nat) (acc : Loop),
    l.foldl (loopBody { sp with maxAvailable := a } devs ldo) (acc.shift k) =
      (l.foldl (loopBody sp devs ldo) acc).shift k
  | [], _ => rfl
  | d :: l, acc => by
    simp only [List.foldl_cons]; rw [loopBody_shift, foldl_shift sp a devs ldo k l]

theorem budget_shift (L k o : Int) (m : Snap) :
    budget (tsSpec (L - k)) (o - k) m = budget (tsSpec L) o m := by
  simp [budget, tsSpec]; omega

theorem tsSpec_eq (L k : Int) : tsSpec (L - k) = { tsSpec L with maxAvailable := L - k } := rfl

theorem offerResources_shift (v : Version) (L k : Int) (st : ResourceState) (m : Snap) :
    offerResources v (tsSpec (L - k)) tsDevs { st with offered := st.offered - k } m =
      ({ (offerResources v (tsSpec L) tsDevs st m).1 with
          offered := (offerResources v (tsSpec L) tsDevs st m).1.offered - k },
       (offerResources v (tsSpec L) tsDevs st m).2) := by
  have hinit : loopInit v (tsSpec (L - k)) { st with offered := st.offered - k } m =
      (loopInit v (tsSpec L) st m).shift k := by
    cases v <;> simp [loopInit, startAvail, Loop.shift, budget_shift] <;> rfl
  have hl : runLoop v (tsSpec (L - k)) tsDevs { st with offered := st.offered - k } m =
      (runLoop v (tsSpec L) tsDevs st m).shift k := by
    unfold runLoop; rw [hinit, tsSpec_eq, foldl_shift]
  simp only [offerResources, hl, Loop.shift]
  rw [budget_shift]

theorem callback_shift (v : Version) (fix : Bool) (L k : Int) (s : TS) :
    (s.shift k).callback v fix (L - k) = (s.callback v fix L).shift k := by
  simp only [TS.callback, TS.shift, TS.snap]
  rw [offerResources_shift]

section
variable (k : Int) (s : TS)
theorem sh_rq : (s.shift k).rq = s.rq := rfl
theorem sh_sq : (s.shift k).sq = s.sq := rfl
theorem sh_oq : (s.shift k).oq = s.oq := rfl
theorem sh_transit : (s.shift k).transit = s.transit := rfl
theorem sh_held : (s.shift k).held = s.held := rfl
theorem sh_started : (s.shift k).started = s.started := rfl
theorem sh_done : (s.shift k).done = s.done := rfl
theorem sh_seenStarted : (s.shift k).seenStarted = s.seenStarted := rfl
end

theorem step_shift (v : Version) (fix ord : Bool) (L k : Int) (s : TS) (e : Ev) :
    (s.shift k).step v fix ord (L - k) e = (s.step v fix ord L e).map (TS.shift k) := by
  cases e with
  | deliverReader =>
    simp only [TS.step, sh_rq]
    rcases hq : s.rq with _ | ⟨⟨a, x⟩, t⟩
    · rfl
    · rw [Option.map_some]
      exact congrArg some (callback_shift v fix L k { s with rq := t, seenStarted := a, seenExpired := x })
  | deliverSink =>
    simp only [TS.step, sh_sq, sh_seenStarted]
    rcases hq : s.sq with _ | ⟨d, t⟩
    · rfl
    · by_cases h : (ord && decide (s.seenStarted < d)) = true
      · dsimp only; rw [if_pos h]; split
        · rfl
        · rename_i h'; exact absurd h h'
      · dsimp only; rw [if_neg h, Option.map_some]; split
        · rename_i h'; exact absurd h' h
        exact congrArg some (callback_shift v fix L k { s with sq := t, seenDone := d })
  | deliverOther =>
    simp only [TS.step, sh_oq]
    rcases hq : s.oq with _ | n
    · rfl
    · rw [Option.map_some]
      exact congrArg some (callback_shift v fix L k { s with oq := n })
  | recv =>
    simp only [TS.step, sh_transit]
    rcases hq : s.transit with _ | ⟨q, t⟩ <;> rfl
  | read =>
    simp only [TS.step, sh_held]
    by_cases h : 1 ≤ s.held
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false]; rfl
  | finish =>
    simp only [TS.step, sh_done, sh_started]
    by_cases h : s.done < s.started
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false]; rfl
  | expire =>
    simp only [TS.step, sh_held]
    by_cases h : 0 < s.held
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false]; rfl
  | tick => rfl

/-- The driver model where the reader may also lose a held timeslice (before #16334:
`dispose` invalidating an offer that still holds one); `k` counts the losses. -/
inductive LReach (v : Version) (fix ord : Bool) (L : Int) : TS → Int → Prop
  | init : LReach v fix ord L (TS.init L) 0
  | step {s s' k} (e : Ev) : LReach v fix ord L s k → s.step v fix ord L e = some s' →
      LReach v fix ord L s' k
  | lose {s k} : LReach v fix ord L s k → 1 ≤ s.held →
      LReach v fix ord L { s with held := s.held - 1 } (k + 1)

/-- **Each lost timeslice lowers the limit by one, for ever.** A state reached with `k`
losses satisfies, with `offered` shifted by `k`, the invariant of the loss-free system
with `--timeframes-rate-limit L - k`. (The loss-free `Inv.acct` is exactly the
abstraction's assumption; here it holds only up to `k`.) -/
theorem lost_inv {v : Version} {fix ord : Bool} {L : Int} (hL : 0 ≤ L) {s : TS} {k : Int}
    (h : LReach v fix ord L s k) : Inv v fix ord (L - k) (s.shift k) := by
  induction h with
  | init =>
    have : (TS.init L).shift 0 = TS.init L := by simp [TS.shift, TS.init]
    rw [this, Int.sub_zero]; exact inv_init v fix ord L hL
  | @step s1 s2 k1 e _ hs ih =>
    have := step_shift v fix ord L k1 s1 e
    rw [hs] at this
    exact inv_step v fix ord (L - k1) _ _ e ih this
  | @lose s k _ hh ih =>
    obtain ⟨acct, done_le, held_nn, transit_nn, transit_pos, rchain, schain, avail, ordered, safe⟩ := ih
    simp only [TS.shift] at *
    refine ⟨?_, done_le, ?_, transit_nn, transit_pos, rchain, schain, ?_, ordered, ?_⟩
    · simp only at acct ⊢; omega
    · simp only; omega
    · simp only [Consistent] at avail ⊢
      rw [show L - (k + 1) = (L - k) - 1 from by omega,
          show s.rs.offered - (k + 1) = (s.rs.offered - k) - 1 from by omega, budget_shift]
      exact avail
    · intro hfo; have := safe hfo; simp only at this ⊢; omega

/-- **Stall.** With the driver processing the reader's started metric before the sink's
done metric for the same timeframe (`ord`, as `ts_safe`), once `L` timeslices are lost
the reader holds none, none is in transit, nothing is in flight, and `read` is never
enabled again: the AOD reader is stuck (the C++ is `fix = false`). -/
theorem lost_never_reads {v : Version} {fix ord : Bool} {L : Int} (hL : 0 ≤ L) {s : TS} {k : Int}
    (h : LReach v fix ord L s k) (hfo : fix = true ∨ ord = true) (hk : L ≤ k) :
    s.held = 0 ∧ sumL s.transit = 0 ∧ s.started = s.done ∧ s.step v fix ord L .read = none := by
  have i := lost_inv hL h
  have h1 := i.safe hfo; have h2 := i.held_nn; have h3 := i.transit_nn; have h4 := i.done_le
  simp only [TS.shift] at h1 h2 h3 h4
  refine ⟨by omega, by omega, by omega, ?_⟩
  simp only [TS.step]; split <;> first | rfl | omega

theorem lreach_run {v : Version} {fix ord : Bool} {L : Int} : ∀ (es : List Ev) {s s' : TS} {k : Int},
    LReach v fix ord L s k → s.run v fix ord L es = some s' → LReach v fix ord L s' k
  | [], s, s', k, h, hr => by simp [TS.run] at hr; subst hr; exact h
  | e :: es, s, s', k, h, hr => by
    simp only [TS.run] at hr
    cases hs : s.step v fix ord L e with
    | none => rw [hs] at hr; simp at hr
    | some s1 => rw [hs] at hr; exact lreach_run es (LReach.step e h hs) hr

/-- The stall is reachable with `--timeframes-rate-limit 2` after #16324: the driver
offers two timeslices, the reader receives both and loses both (two B1 episodes in the
evaluator); from then on it never reads (`lost_never_reads`). **Historical** (C++ before
#16334/#16335): on remote/dev 6d11296827de the remaining loss (G2) needs two held
timeslices, so the limit never drops below 1 while the reader runs
(`Current.current_no_stall`). -/
theorem stall_limit2 : ∃ s, LReach .after false true 2 s 2 ∧ s.held = 0 ∧
    ∀ s' k, LReach .after false true 2 s' k → 2 ≤ k → s'.step .after false true 2 .read = none := by
  have hrun : ((TS.init 2).run .after false true 2
      [.tick, .deliverOther, .tick, .deliverOther, .recv, .recv]).map TS.held = some 2 := by decide
  cases hr : (TS.init 2).run .after false true 2 [.tick, .deliverOther, .tick, .deliverOther, .recv, .recv] with
  | none => rw [hr] at hrun; simp at hrun
  | some s6 =>
    rw [hr] at hrun; simp at hrun
    have h0 := lreach_run _ LReach.init hr
    have h1 := LReach.lose h0 (by omega)
    have h2 := LReach.lose h1 (by simp; omega)
    refine ⟨_, h2, by simp; omega, fun s' k h hk => (lost_never_reads (by decide) h (Or.inr rfl) hk).2.2.2⟩

/-- `ts_safe` with losses: the bound becomes `L - k`; safety is not harmed by losses. -/
theorem ts_safe_lossy {v : Version} {fix ord : Bool} {L : Int} (hL : 0 ≤ L) {s : TS} {k : Int}
    (h : LReach v fix ord L s k) (hfo : fix = true ∨ ord = true) :
    s.started - s.done + s.held + sumL s.transit ≤ L - k := by
  have := (lost_inv hL h).safe hfo; simpa [TS.shift] using this

/-- `fresh_budget` with losses: every lost timeslice is subtracted from the budget for
ever, so `after_offers_freed`'s room condition must hold for `L - k`. -/
theorem fresh_budget_lossy {v : Version} {fix ord : Bool} {L : Int} (hL : 0 ≤ L) {s : TS} {k : Int}
    (h : LReach v fix ord L s k) (hr : s.rq = []) (hsq : s.sq = []) :
    budget (tsSpec L) s.rs.offered (s.snap fix) =
      L - k - (if fix then 1 else 2) * (s.started - s.done) - s.held - sumL s.transit := by
  have i := lost_inv hL h
  have hc := i.rchain; simp only [TS.shift] at hc; rw [hr] at hc; simp [RChain] at hc
  have hd := i.schain; simp only [TS.shift] at hd; rw [hsq] at hd; simp [SChain] at hd
  have := i.acct; simp only [TS.shift] at this
  unfold budget tsSpec TS.snap
  simp only [Int.tdiv_one]
  cases fix <;> simp <;> omega

end DPL.RL
