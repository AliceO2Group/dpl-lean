import DplLean.Quota
import DplLean.QuotaFindings

/-!
# #16394: claim resource offers only when a select succeeds, with several streams

AliceO2Group/AliceO2 #16394 "DPL: claim resource offers only when a select succeeds",
analysed as commit cb38f82c6641 (on 19515049bf52, which has the evaluator of dev
97ae25d428d9 unchanged); merged on 2026-12-25 as 10e621402a6d with the same diff.
**`Var.pr16394` is dev's evaluator since 10e621402a6d** (`Var.current`); `Var.dev` is dev
before it (up to 97ae25d428d9), historical. Line numbers below are those of cb38f82c6641,
the same at 10e621402a6d (checked in `citations.json`); DataProcessingDevice.cxx lines are
those of 97ae25d428d9, the same at 10e621402a6d.

## What the C++ does

`Quota` has one task (the reader), so `user` is a `Bool` there. With a thread pool
(`DPL_THREADPOOL_SIZE > 0`) the run loop selects on whichever stream is free
(DataProcessingDevice.cxx:1437, `selectOffer(streamRef.index, ..)`, only for a stream that
is not `running`), so the reader's offers can be looked at by several streams:

* `ComputingQuotaEvaluator::selectOffer(task, ..)` (ComputingQuotaEvaluator.cxx:65-221)
  skips an invalid offer (:145-149), then an offer of another user (`offer.user != -1 &&
  offer.user != task`, :150-154), **before** looking at its expiry (:155-162). So another
  stream's offer is never pushed to `mExpiredOffers`.
* On dev the walk calls the `selectOffer` lambda (:69-77, `selected.user = task`) for each
  offer scored `More` or `Enough`, inside the loop: a select that ends without `Enough`
  leaves the offers it looked at owned by its stream.
* #16394 (:186-198, :201-207): the loop only collects `stats.selectedOffers`; after it,
  `if (enough) for (auto i : stats.selectedOffers) selectOffer(i, now);`.
* Only a stream that runs releases its offers: on `enough` the stream is marked `running`
  (DataProcessingDevice.cxx:1484) and its `run_completion` runs the consumers (:308),
  `handleExpired` (:311) and `dispose(task)` (:312, ComputingQuotaEvaluator.cxx:231-256).
  A failed select calls `handleExpired` (DataProcessingDevice.cxx:1553), not `dispose`.
  `handleExpired` (:304-346) resets the user of each offer in `mExpiredOffers` (:322).
* `mExpiredOffers` is one list per evaluator, shared by the streams: a successful select
  leaves what it pushed to the completion's `handleExpired`; a failed select of another
  stream in between handles it first.

So on dev, a failed select on a stream that then never runs again (the pool picks another
free stream next time) leaves offers that no other stream can select (other user) nor expire
(the user test comes first): offered by the driver, unused, for good. With
`DPL_THREADPOOL_SIZE=4` the AOD reader livelocked this way (one timeframe per 10 s offer
expiry, seen as a hang; ~/src/sw/AGENTS/aodhang.report.md, quotafix.report.md).

## What is modelled

`SOffer` is `Quota.Offer` with `user : Int` (-1 = none, else a stream). `S` is the
evaluator with the set of `running` streams and `mExpiredOffers` (`pexp`). Steps: the
driver's offers (`updateOffers`), a select on stream `u ∉ running` (on `enough`: `u` runs
and what the walk pushed waits in `pexp`; otherwise `handleExpired`), and the completion of
a running stream (consumers, `handleExpired`, `dispose`). Steps of different streams
interleave freely, expiry is any set of slots per select (as in `Quota`), so every
interleaving of the pool and every clock are covered. The walk is `Quota.selLoop` with the
user test; it marks the offers it scores `More`/`Enough`, and the variant decides whether
the marks are kept: always (dev) or only on `enough` (#16394). Marking during the walk or
after it is the same, since the walk never looks back at an offer it marked.

`Var`: the `Quota.Version` of `handleExpired`/`dispose` and `claimOnEnough`.
`Var.dev = ⟨.full, false⟩` is O2 dev 97ae25d428d9, `Var.pr16394 = ⟨.full, true⟩` is #16394
on it. With one stream, `⟨v, false⟩` is `Quota`'s version `v` (`agree_b1`, `agree_ghost`,
`agree_g2`).

**Out of scope.** The SIGUSR1 handler's 1 GB offer (DataProcessingDevice.cxx), cpu/memory,
`received` and the clock (expiry is free). The model's `offers` step refuses a batch that
`updateOffers` would coalesce into slot 0 (`into0`): that needs every other slot free and
more offers pending at once than slots (31 in the C++); `dispose` returns at slot 0
(ComputingQuotaEvaluator.cxx:242-244), so an owned slot 0 would end `dispose` early and
leave the stream's later offers owned. The theorems hold for runs without it.

## Results

* `pr16394_owned`: with #16394, in every reachable state every offer with a user is owned
  by a running stream (dispatched, not yet completed). False on dev: `dev_ghost_owner`.
* `claim_conserves` (dev and #16394): every timeslice and byte received is consumed,
  expired, held in a valid offer, or dropped on the logged "losts" path (`leak = 0`, the
  evaluator side of `RL.Inv.acct`, with `held` counting the offers of running streams, the
  driver's "transit"). The dev livelock is no leak: the stranded offers stay held.
* `pr16394_drain`: with #16394, when no stream runs, one select by any stream with every
  offer expired leaves nothing held. On dev not (`livelock_dev`).
* B1, G, G2 with #16394 alone (without #16334 or #16338): `b1_claim`, `ghost_claim`,
  `g2_claim` against `b1_noclaim`, `ghost_noclaim`, `g2_noclaim`.
* The livelock (`strand`, the commit's new test): stream 2 fails a select on 95 MB + one
  timeslice, 100 MB arrive, stream 3 selects: on dev it fails, for every expiry
  (`dev_stranded`), and the stranded offers survive the expiry of everything
  (`livelock_dev`); with #16394 it runs (`livelock_pr`) and the expiry takes everything
  (`livelock_pr_drain`).
-/

namespace DPL.QuotaClaim

open DPL.Quota (Version Score score modifyAt Fld DriverOffer)

structure SOffer where
  shm : Int
  ts : Int
  runtime : Int
  user : Int
  valid : Bool
deriving DecidableEq, Repr

/-- The `Quota.Offer` the request lambda sees (it reads only `shm` and `ts`). -/
def SOffer.toOffer (o : SOffer) : Quota.Offer :=
  { shm := o.shm, ts := o.ts, runtime := o.runtime, mine := o.user != -1, valid := o.valid }

/-- An offer as the driver sends it (`user = -1`). -/
def lift (p : Quota.Offer) : SOffer :=
  { shm := p.shm, ts := p.ts, runtime := p.runtime, user := -1, valid := p.valid }

def slot0 : SOffer := lift Quota.slot0
def unused : SOffer := lift Quota.unused

def get : Fld → SOffer → Int
  | .ts, o => o.ts
  | .shm, o => o.shm

def set : Fld → SOffer → Int → SOffer
  | .ts, o, x => { o with ts := x }
  | .shm, o, x => { o with shm := x }

/-! ## updateOffers (as `Quota.updateOffers`) -/

def fillLoop : Nat → Option Nat → List SOffer → List SOffer → List SOffer × List SOffer × Option Nat
  | _, lv, [], pend => ([], pend, lv)
  | _, lv, o :: os, [] => (o :: os, [], lv)
  | i, lv, o :: os, p :: ps =>
    if o.valid then
      let r := fillLoop (i + 1) (some i) os (p :: ps)
      (o :: r.1, r.2)
    else
      let r := fillLoop (i + 1) lv os ps
      ({ p with valid := true } :: r.1, r.2)

def merge (o p : SOffer) : SOffer :=
  { o with shm := o.shm + p.shm, ts := o.ts + p.ts, runtime := max o.runtime p.runtime }

def updateOffers (slots pending : List SOffer) : List SOffer × List SOffer :=
  let r := fillLoop 0 none slots pending.reverse
  match r.2.1, r.2.2 with
  | [], _ => (r.1, [])
  | rest, none => (r.1, rest)
  | rest, some j => (modifyAt (fun o => rest.reverse.foldl merge o) j r.1, [])

/-- `updateOffers` would coalesce into slot 0 (excluded, see the module doc). -/
def into0 (slots pending : List SOffer) : Bool :=
  let r := fillLoop 0 none slots pending.reverse
  !r.2.1.isEmpty && r.2.2 == some 0

/-! ## selectOffer of stream `u` -/

/-- The walk of `selectOffer` (ComputingQuotaEvaluator.cxx:134-200) for stream `u`, marking
the offers it scores `More` / `Enough` with `user = u`. Returns the marked slots, `enough`
and what was pushed to `mExpiredOffers`. -/
def selLoop (R : Int) (u : Int) (exp : Nat → Bool) : Nat → Int → Int → List SOffer →
    List SOffer × Bool × List Nat
  | _, _, _, [] => ([], false, [])
  | i, aS, aT, o :: os =>
    if o.valid then
      if o.user != -1 && o.user != u then
        let r := selLoop R u exp (i + 1) aS aT os
        (o :: r.1, r.2)
      else if decide (0 ≤ o.runtime) && exp i then
        let r := selLoop R u exp (i + 1) aS aT os
        (o :: r.1, r.2.1, i :: r.2.2)
      else match score R o.toOffer aS aT with
        | .enough => ({ o with user := u } :: os, true, [])
        | .more =>
          let r := selLoop R u exp (i + 1) (aS + o.shm) (aT + o.ts) os
          ({ o with user := u } :: r.1, r.2)
        | .unneeded =>
          let r := selLoop R u exp (i + 1) aS aT os
          (o :: r.1, r.2)
    else
      let r := selLoop R u exp (i + 1) aS aT os
      (o :: r.1, r.2)

/-- The variant: `v` for `handleExpired` / `dispose` (as in `Quota`), and whether the marks
are kept only on `enough` (#16394) or always (dev). -/
structure Var where
  v : Version
  claimOnEnough : Bool
deriving DecidableEq, Repr

/-- O2 dev up to 97ae25d428d9: #16334 and #16338 (`Quota.Version.current`), marks kept
always. Historical since #16394 (10e621402a6d). -/
def Var.dev : Var := ⟨Quota.Version.current, false⟩
/-- #16394 (cb38f82c6641, merged as 10e621402a6d) on dev 97ae25d428d9. -/
def Var.pr16394 : Var := ⟨Quota.Version.current, true⟩

/-- The evaluator on O2 dev since 10e621402a6d. -/
abbrev Var.current : Var := Var.pr16394

/-- The slots after a select: the walk's marks (ComputingQuotaEvaluator.cxx:186-198 on dev,
:201-207 with #16394). -/
def claimed (c : Var) (slots marked : List SOffer) (enough : Bool) : List SOffer :=
  if c.claimOnEnough && !enough then slots else marked

/-! ## Consumers, handleExpired, dispose (stream `u`) -/

def cons (f : Fld) (u : Int) : Int → List SOffer → List SOffer × Int
  | _, [] => ([], 0)
  | b, o :: os =>
    if o.user = u then
      let t := min b (get f o)
      if b - t ≤ 0 then (set f o (get f o - t) :: os, t)
      else
        let r := cons f u (b - t) os
        (set f o (get f o - t) :: r.1, t + r.2)
    else
      let r := cons f u b os
      (o :: r.1, r.2)

def expireOne (v : Version) (o : SOffer) : SOffer × Int × Int :=
  if o.shm < 0 ∧ o.ts < 0 then
    ({ o with valid := false, user := if v = .full then -1 else o.user }, 0, 0)
  else
    ({ o with shm := -1, ts := -1, valid := false, user := if v = .full then -1 else o.user },
     max o.ts 0, max o.shm 0)

def handleExpired (v : Version) : List Nat → List SOffer → List SOffer × Int × Int
  | [], s => (s, 0, 0)
  | i :: is, s =>
    match s[i]? with
    | none => handleExpired v is s
    | some o =>
      let e := expireOne v o
      let r := handleExpired v is (modifyAt (fun _ => e.1) i s)
      (r.1, e.2.1 + r.2.1, e.2.2 + r.2.2)

def dropTest (v : Version) (o : SOffer) : Bool :=
  match v with
  | .before => decide (o.shm ≤ 0)
  | _ => decide (o.shm ≤ 0) && decide (o.ts ≤ 0)

def dispose (v : Version) (u : Int) : Nat → List SOffer → List SOffer
  | _, [] => []
  | i, o :: os =>
    if o.user = u then
      let o1 := { o with user := -1 }
      if i = 0 then o1 :: os
      else if o1.valid then
        if dropTest v o1 then { o1 with valid := false } :: dispose v u (i + 1) os
        else o1 :: dispose v u (i + 1) os
      else o1 :: dispose v u (i + 1) os
    else o :: dispose v u (i + 1) os

/-! ## The evaluator with streams -/

structure S where
  slots : List SOffer
  running : List Int   -- streams marked running (selected, not yet completed)
  pexp : List Nat      -- mExpiredOffers
  recvTs : Int
  recvShm : Int
  consTs : Int
  consShm : Int
  expTs : Int
  expShm : Int
  reads : Int          -- successful selects = timeframes started
  dropTs : Int
  dropShm : Int
deriving DecidableEq, Repr

def S.init (n : Nat) : S :=
  { slots := slot0 :: List.replicate n unused, running := [], pexp := [], recvTs := 0,
    recvShm := 0, consTs := 0, consShm := 0, expTs := 0, expShm := 0, reads := 0,
    dropTs := 0, dropShm := 0 }

def sumF (f : Fld) : List SOffer → Int
  | [] => 0
  | o :: os => get f o + sumF f os

inductive SEv
  /-- the run loop moves `pendingOffers` into the evaluator (DataProcessingDevice.cxx:1379) -/
  | offers (ps : List Quota.Offer)
  /-- `selectOffer` on a free stream `u` with the slots past their runtime (:1437); on
  `enough` the stream runs (:1484), else `handleExpired` (:1553) -/
  | select (u : Int) (exp : List Nat)
  /-- `run_completion` of the running stream `u`, which sent `bytes` (:308-312) -/
  | complete (u : Int) (bytes : Int)
deriving DecidableEq, Repr

def S.step (c : Var) (R : Int) (q : S) : SEv → Option S
  | .offers ps =>
    let lp := ps.map lift
    if ps.all DriverOffer && !into0 q.slots lp then
      let r := updateOffers q.slots lp
      some { q with slots := r.1, recvTs := q.recvTs + sumF .ts lp,
                    recvShm := q.recvShm + sumF .shm lp,
                    dropTs := q.dropTs + sumF .ts r.2, dropShm := q.dropShm + sumF .shm r.2 }
    else none
  | .select u ex =>
    if 0 ≤ u ∧ u ∉ q.running then
      let r := selLoop R u (fun i => ex.contains i) 0 0 0 q.slots
      let sl := claimed c q.slots r.1 r.2.1
      if r.2.1 then
        some { q with slots := sl, running := u :: q.running, pexp := q.pexp ++ r.2.2,
                      reads := q.reads + 1 }
      else
        let h := handleExpired c.v (q.pexp ++ r.2.2) sl
        some { q with slots := h.1, pexp := [], expTs := q.expTs + h.2.1,
                      expShm := q.expShm + h.2.2 }
    else none
  | .complete u b =>
    if u ∈ q.running ∧ 0 ≤ b then
      let c1 := cons .shm u b q.slots
      let c2 := cons .ts u 1 c1.1
      let h := handleExpired c.v q.pexp c2.1
      some { q with slots := dispose c.v u 0 h.1, running := q.running.erase u, pexp := [],
                    consShm := q.consShm + c1.2, consTs := q.consTs + min c2.2 1,
                    expTs := q.expTs + h.2.1, expShm := q.expShm + h.2.2 }
    else none

def S.run (c : Var) (R : Int) (q : S) : List SEv → Option S
  | [] => some q
  | e :: es => (q.step c R e).bind fun q' => q'.run c R es

inductive SReach (c : Var) (R : Int) (n : Nat) : S → Prop
  | init : SReach c R n (S.init n)
  | step {q q'} (e : SEv) : SReach c R n q → q.step c R e = some q' → SReach c R n q'

def heldL (f : Fld) : List SOffer → Int
  | [] => 0
  | o :: os => (if o.valid then get f o else 0) + heldL f os

def S.held (q : S) : Int := heldL .ts q.slots
def S.heldShm (q : S) : Int := heldL .shm q.slots
def S.leak (q : S) : Int := q.recvTs - q.consTs - q.expTs - q.held - q.dropTs
def S.leakShm (q : S) : Int := q.recvShm - q.consShm - q.expShm - q.heldShm - q.dropShm

/-- Every offer with a user is owned by a running stream. -/
def Owned (q : S) : Prop := ∀ o ∈ q.slots, o.user ≠ -1 → o.user ∈ q.running

/-! ## Conservation (dev and #16394) -/

end DPL.QuotaClaim

namespace DPL.QuotaClaim

open DPL.Quota (Version Score score modifyAt Fld DriverOffer getElem?_modifyAt)

set_option linter.unusedSimpArgs false

/-- The per-offer invariant (as `Quota.Good`, with `user = -1` for an invalid offer). -/
def Good (o : SOffer) : Prop :=
  (o.valid = true → 0 ≤ o.ts ∧ 0 ≤ o.shm ∧ (o.runtime < 0 → o.ts = 0 ∧ o.shm = 0)) ∧
  (o.valid = false → o.user = -1 ∧ o.ts ≤ 0 ∧ o.shm ≤ 0)

def AllGood (l : List SOffer) : Prop := ∀ o ∈ l, Good o

theorem allGood_cons {o : SOffer} {l : List SOffer} : AllGood (o :: l) ↔ Good o ∧ AllGood l := by
  simp [AllGood]

/-- An offer as the driver sends it, after `lift`. -/
def Drv (p : SOffer) : Prop :=
  p.user = -1 ∧ p.valid = true ∧ p.runtime = 10000 ∧ 0 ≤ p.shm ∧ 0 ≤ p.ts

theorem lift_drv {p : Quota.Offer} (h : DriverOffer p = true) : Drv (lift p) := by
  obtain ⟨_, h2, h3, h4, h5⟩ := Quota.driver_iff.1 h
  exact ⟨rfl, h2, h3, h4, h5⟩

theorem drv_good {p : SOffer} (h : Drv p) : Good { p with valid := true } :=
  ⟨fun _ => ⟨h.2.2.2.2, h.2.2.2.1, fun hr => by have := h.2.2.1; simp at hr; omega⟩,
   fun h' => by simp at h'⟩

theorem sumF_append (f : Fld) (a b : List SOffer) : sumF f (a ++ b) = sumF f a + sumF f b := by
  induction a with
  | nil => simp [sumF]
  | cons x t ih => simp [sumF, ih]; omega

theorem sumF_reverse (f : Fld) (l : List SOffer) : sumF f l.reverse = sumF f l := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [List.reverse_cons, sumF_append, sumF, ih]; omega

def contrib (f : Fld) (o : SOffer) : Int := if o.valid then get f o else 0

theorem heldL_cons (f : Fld) (o : SOffer) (l : List SOffer) :
    heldL f (o :: l) = contrib f o + heldL f l := rfl

theorem fillLoop_spec (f : Fld) : ∀ (os pend : List SOffer) (i : Nat) (lv : Option Nat),
    AllGood os → (∀ p ∈ pend, Drv p) →
    AllGood (fillLoop i lv os pend).1 ∧
    heldL f (fillLoop i lv os pend).1 + sumF f (fillLoop i lv os pend).2.1 = heldL f os + sumF f pend ∧
    (∀ p ∈ (fillLoop i lv os pend).2.1, Drv p) ∧
    ((fillLoop i lv os pend).2.1 ≠ [] → ∀ j, (fillLoop i lv os pend).2.2 = some j →
      lv = some j ∨ (i ≤ j ∧ ∃ o, (fillLoop i lv os pend).1[j - i]? = some o ∧ o.valid = true)) := by
  intro os
  induction os with
  | nil =>
    intro pend i lv _ hp
    simp only [fillLoop]
    exact ⟨by simp [AllGood], by simp [heldL], hp, fun _ j hj => Or.inl hj⟩
  | cons o os ih =>
    intro pend i lv hg hp
    rw [allGood_cons] at hg
    cases pend with
    | nil =>
      simp only [fillLoop]
      exact ⟨allGood_cons.2 hg, by simp [sumF], by simp, fun h => absurd rfl h⟩
    | cons p ps =>
      by_cases hv : o.valid = true
      · simp only [fillLoop, hv, ite_true]
        obtain ⟨a1, a2, a3, a4⟩ := ih (p :: ps) (i + 1) (some i) hg.2 hp
        refine ⟨allGood_cons.2 ⟨hg.1, a1⟩, ?_, a3, ?_⟩
        · simp only [heldL, hv, ite_true]; omega
        · intro hne j hj
          rcases a4 hne j hj with h | ⟨hij, o', ho', hv'⟩
          · simp at h; subst h; right; exact ⟨Nat.le_refl _, o, by simp, hv⟩
          · right
            refine ⟨by omega, o', ?_, hv'⟩
            have : j - i = (j - (i + 1)) + 1 := by omega
            rw [this, List.getElem?_cons_succ]; exact ho'
      · have hv' : o.valid = false := by simpa using hv
        simp only [fillLoop, hv', Bool.false_eq_true, ite_false]
        have hp' : ∀ q ∈ ps, Drv q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
        have hpp := hp p List.mem_cons_self
        obtain ⟨a1, a2, a3, a4⟩ := ih ps (i + 1) lv hg.2 hp'
        refine ⟨allGood_cons.2 ⟨drv_good hpp, a1⟩, ?_, a3, ?_⟩
        · cases f <;> simp only [heldL, hv', sumF, get, Bool.false_eq_true, ite_false, ite_true] at a2 ⊢ <;> omega
        · intro hne j hj
          rcases a4 hne j hj with h | ⟨hij, o', ho', hv''⟩
          · exact Or.inl h
          · right
            refine ⟨by omega, o', ?_, hv''⟩
            have : j - i = (j - (i + 1)) + 1 := by omega
            rw [this, List.getElem?_cons_succ]; exact ho'

theorem heldL_modifyAt (f : Fld) (g : SOffer → SOffer) : ∀ (j : Nat) (l : List SOffer) (o : SOffer),
    l[j]? = some o → heldL f (modifyAt g j l) = heldL f l - contrib f o + contrib f (g o)
  | _, [], o, h => by simp at h
  | 0, x :: xs, o, h => by
    simp at h; subst h; simp only [modifyAt, heldL_cons]; omega
  | j + 1, x :: xs, o, h => by
    simp at h; simp only [modifyAt, heldL_cons]; rw [heldL_modifyAt f g j xs o h]; omega

theorem allGood_modifyAt (g : SOffer → SOffer) : ∀ (j : Nat) (l : List SOffer) (o : SOffer),
    AllGood l → l[j]? = some o → Good (g o) → AllGood (modifyAt g j l)
  | _, [], _, _, h, _ => by simp at h
  | 0, x :: xs, o, hl, h, hg => by
    simp at h; subst h; simp only [modifyAt]; exact allGood_cons.2 ⟨hg, (allGood_cons.1 hl).2⟩
  | j + 1, x :: xs, o, hl, h, hg => by
    simp at h; simp only [modifyAt]
    exact allGood_cons.2 ⟨(allGood_cons.1 hl).1, allGood_modifyAt g j xs o (allGood_cons.1 hl).2 h hg⟩

theorem foldl_merge : ∀ (ps : List SOffer) (o : SOffer),
    (ps.foldl merge o).valid = o.valid ∧ (ps.foldl merge o).user = o.user ∧
    (ps.foldl merge o).ts = o.ts + sumF .ts ps ∧ (ps.foldl merge o).shm = o.shm + sumF .shm ps ∧
    o.runtime ≤ (ps.foldl merge o).runtime ∧ (∀ p ∈ ps, p.runtime ≤ (ps.foldl merge o).runtime)
  | [], o => by simp [sumF, get]
  | p :: ps, o => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := foldl_merge ps (merge o p)
    simp only [List.foldl_cons]
    refine ⟨by simpa [merge] using h1, by simpa [merge] using h2, ?_, ?_, ?_, ?_⟩
    · rw [h3]; simp [merge, sumF, get]; omega
    · rw [h4]; simp [merge, sumF, get]; omega
    · exact Int.le_trans (Int.le_max_left o.runtime p.runtime) h5
    · intro q hq
      simp at hq
      rcases hq with rfl | hq
      · exact Int.le_trans (Int.le_max_right o.runtime q.runtime) h5
      · exact h6 q hq

theorem sumF_nonneg (f : Fld) : ∀ (ps : List SOffer), (∀ p ∈ ps, Drv p) → 0 ≤ sumF f ps
  | [], _ => by simp [sumF]
  | p :: ps, h => by
    have := h p List.mem_cons_self
    have := sumF_nonneg f ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    cases f <;> simp [sumF, get, Drv] at * <;> omega

theorem updateOffers_spec (slots ps : List SOffer) (hg : AllGood slots) (hp : ∀ p ∈ ps, Drv p) :
    AllGood (updateOffers slots ps).1 ∧
    (∀ f, heldL f (updateOffers slots ps).1 + sumF f (updateOffers slots ps).2 = heldL f slots + sumF f ps) := by
  have hp' : ∀ p ∈ ps.reverse, Drv p := fun p h => hp p (List.mem_reverse.1 h)
  have spec := fun f => fillLoop_spec f slots ps.reverse 0 none hg hp'
  unfold updateOffers
  generalize hr : fillLoop 0 none slots ps.reverse = r at spec
  obtain ⟨a, rest, lv⟩ := r
  have hA := (spec .ts).1
  have hR := (spec .ts).2.2.1
  match rest, lv with
  | [], _ =>
    dsimp only at spec ⊢
    refine ⟨hA, fun f => ?_⟩
    have := (spec f).2.1; simp only [sumF, sumF_reverse] at this ⊢; omega
  | x :: xs, none =>
    dsimp only at spec ⊢
    refine ⟨hA, fun f => ?_⟩
    have := (spec f).2.1; simp only [sumF_reverse] at this ⊢; omega
  | x :: xs, some j =>
    dsimp only at spec ⊢
    obtain ⟨_, o, ho, hv⟩ := ((spec .ts).2.2.2 (by simp) j rfl).resolve_left (by simp)
    simp only [Nat.sub_zero] at ho
    have hm := foldl_merge (x :: xs).reverse o
    have hsn := fun f => sumF_nonneg f (x :: xs).reverse (fun p h => hR p (List.mem_reverse.1 h))
    have hgo : Good o := hA o (List.mem_of_getElem? ho)
    refine ⟨allGood_modifyAt _ j a o hA ho ?_, fun f => ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm
      have hrt : 10000 ≤ (List.foldl merge o (x :: xs).reverse).runtime := by
        have := h6 x (by simp); have := (hR x (by simp)).2.2.1; omega
      have ho1 := hgo.1 hv
      have hs1 := hsn .ts
      have hs2 := hsn .shm
      refine ⟨fun _ => ⟨?_, ?_, fun hlt => absurd hlt (by omega)⟩, fun h => ?_⟩
      · rw [h3]; omega
      · rw [h4]; omega
      · rw [h1] at h; simp [hv] at h
    · rw [heldL_modifyAt f _ j a o ho]
      have e1 := (spec f).2.1
      have e2 : contrib f (List.foldl merge o (x :: xs).reverse) = contrib f o + sumF f (x :: xs).reverse := by
        obtain ⟨h1, _, h3, h4, _, _⟩ := hm
        cases f
        · simp only [contrib, h1, hv, ite_true, get]; exact h3
        · simp only [contrib, h1, hv, ite_true, get]; exact h4
      have e0 : sumF f [] = 0 := rfl
      have e3 := sumF_reverse f (x :: xs)
      have e4 := sumF_reverse f ps
      omega

theorem selLoop_spec (R u : Int) (exp : Nat → Bool) : ∀ (l : List SOffer) (i : Nat) (aS aT : Int),
    AllGood l → AllGood (selLoop R u exp i aS aT l).1 ∧
      ∀ f, heldL f (selLoop R u exp i aS aT l).1 = heldL f l
  | [], _, _, _, _ => by simp [selLoop, AllGood, heldL]
  | o :: os, i, aS, aT, hg => by
    rw [allGood_cons] at hg
    unfold selLoop
    by_cases hv : o.valid = true
    · simp only [hv, ite_true]
      split
      · have ih := selLoop_spec R u exp os (i + 1) aS aT hg.2
        exact ⟨allGood_cons.2 ⟨hg.1, ih.1⟩, fun f => by simp only [heldL_cons, ih.2 f]⟩
      split
      · have ih := selLoop_spec R u exp os (i + 1) aS aT hg.2
        exact ⟨allGood_cons.2 ⟨hg.1, ih.1⟩, fun f => by simp only [heldL_cons, ih.2 f]⟩
      split
      · exact ⟨allGood_cons.2 ⟨⟨fun _ => hg.1.1 hv, fun h' => by simp [hv] at h'⟩, hg.2⟩,
          fun f => by simp only [heldL_cons, contrib, ite_true, hv]; cases f <;> rfl⟩
      · have ih := selLoop_spec R u exp os (i + 1) (aS + o.shm) (aT + o.ts) hg.2
        exact ⟨allGood_cons.2 ⟨⟨fun _ => hg.1.1 hv, fun h' => by simp [hv] at h'⟩, ih.1⟩,
          fun f => by simp only [heldL_cons, ih.2 f, contrib, ite_true, hv]; cases f <;> rfl⟩
      · have ih := selLoop_spec R u exp os (i + 1) aS aT hg.2
        exact ⟨allGood_cons.2 ⟨hg.1, ih.1⟩, fun f => by simp only [heldL_cons, ih.2 f]⟩
    · have hv' : o.valid = false := by simpa using hv
      simp only [hv', Bool.false_eq_true, ite_false]
      have ih := selLoop_spec R u exp os (i + 1) aS aT hg.2
      exact ⟨allGood_cons.2 ⟨hg.1, ih.1⟩, fun f => by simp only [heldL_cons, ih.2 f]⟩

theorem claimed_spec (c : Var) {slots marked : List SOffer} (en : Bool) (hs : AllGood slots)
    (hm : AllGood marked) (he : ∀ f, heldL f marked = heldL f slots) :
    AllGood (claimed c slots marked en) ∧ ∀ f, heldL f (claimed c slots marked en) = heldL f slots := by
  unfold claimed; split
  · exact ⟨hs, fun _ => rfl⟩
  · exact ⟨hm, he⟩

theorem get_set (f : Fld) (o : SOffer) (x : Int) : get f (set f o x) = x := by cases f <;> rfl
theorem valid_set (f : Fld) (o : SOffer) (x : Int) : (set f o x).valid = o.valid := by cases f <;> rfl
theorem user_set (f : Fld) (o : SOffer) (x : Int) : (set f o x).user = o.user := by cases f <;> rfl
theorem get_set_other {f g : Fld} (h : g ≠ f) (o : SOffer) (x : Int) : get g (set f o x) = get g o := by
  cases f <;> cases g <;> first | rfl | exact absurd rfl h

theorem good_set (f : Fld) {o : SOffer} (h : Good o) (hv : o.valid = true) {x : Int} (hx : 0 ≤ x)
    (hz : o.runtime < 0 → x = 0) : Good (set f o x) := by
  have := h.1 hv
  cases f <;> simp only [set, Good] <;>
    exact ⟨fun _ => ⟨by omega, by omega, fun hr => by have := hz hr; omega⟩,
           fun h' => by simp [hv] at h'⟩

theorem cons_spec (f : Fld) (u : Int) (hu : u ≠ -1) : ∀ (l : List SOffer) (b : Int), 0 ≤ b → AllGood l →
    AllGood (cons f u b l).1 ∧ heldL f (cons f u b l).1 = heldL f l - (cons f u b l).2 ∧
    (∀ g, g ≠ f → heldL g (cons f u b l).1 = heldL g l) ∧ 0 ≤ (cons f u b l).2 ∧ (cons f u b l).2 ≤ b
  | [], b, hb, _ => by simp [cons, AllGood, heldL]; omega
  | o :: os, b, hb, hg => by
    rw [allGood_cons] at hg
    unfold cons
    by_cases hm : o.user = u
    · have hv : o.valid = true := by
        cases hvo : o.valid
        · have := (hg.1.2 hvo).1; omega
        · rfl
      have hnn := hg.1.1 hv
      have hx : 0 ≤ get f o := by cases f <;> simp [get] <;> omega
      have hrz : o.runtime < 0 → get f o = 0 := fun hr => by
        have := hnn.2.2 hr; cases f <;> simp [get] <;> omega
      have hmin : min b (get f o) ≤ b ∧ min b (get f o) ≤ get f o ∧ 0 ≤ min b (get f o) := by
        refine ⟨Int.min_le_left _ _, Int.min_le_right _ _, ?_⟩
        rcases Int.le_total b (get f o) with h | h
        · rw [Int.min_eq_left h]; exact hb
        · rw [Int.min_eq_right h]; exact hx
      have hgs : Good (set f o (get f o - min b (get f o))) :=
        good_set f hg.1 hv (by omega) (fun hr => by have := hrz hr; omega)
      simp only [hm, ite_true]
      split
      · refine ⟨allGood_cons.2 ⟨hgs, hg.2⟩, ?_, fun g hgf => ?_, hmin.2.2, hmin.1⟩
        · simp only [heldL_cons, contrib, valid_set, hv, ite_true, get_set]; omega
        · simp only [heldL_cons, contrib, valid_set, hv, ite_true, get_set_other hgf]
      · have ih := cons_spec f u hu os (b - min b (get f o)) (by omega) hg.2
        refine ⟨allGood_cons.2 ⟨hgs, ih.1⟩, ?_, fun g hgf => ?_, by omega, by omega⟩
        · simp only [heldL_cons, contrib, valid_set, hv, ite_true, get_set, ih.2.1]; omega
        · simp only [heldL_cons, contrib, valid_set, hv, ite_true, get_set_other hgf, ih.2.2.1 g hgf]
    · simp only [hm, ite_false]
      have ih := cons_spec f u hu os b hb hg.2
      refine ⟨allGood_cons.2 ⟨hg.1, ih.1⟩, ?_, fun g hgf => ?_, ih.2.2.2.1, ih.2.2.2.2⟩
      · simp only [heldL_cons, ih.2.1]; omega
      · simp only [heldL_cons, ih.2.2.1 g hgf]

theorem expireOne_full {o : SOffer} (h : Good o) :
    Good (expireOne .full o).1 ∧ contrib .ts o = (expireOne .full o).2.1 + contrib .ts (expireOne .full o).1 ∧
    contrib .shm o = (expireOne .full o).2.2 + contrib .shm (expireOne .full o).1 ∧
    (expireOne .full o).1.valid = false := by
  unfold expireOne
  cases hv : o.valid
  · have := h.2 hv
    split <;> simp [Good, contrib, hv, get] <;> omega
  · have := h.1 hv
    have hn : ¬ (o.shm < 0 ∧ o.ts < 0) := by omega
    simp only [hn, ite_false]
    simp [Good, contrib, hv, get]
    omega

theorem handleExpired_full : ∀ (is : List Nat) (s : List SOffer), AllGood s →
    AllGood (handleExpired .full is s).1 ∧
    heldL .ts (handleExpired .full is s).1 + (handleExpired .full is s).2.1 = heldL .ts s ∧
    heldL .shm (handleExpired .full is s).1 + (handleExpired .full is s).2.2 = heldL .shm s
  | [], s, h => by simp [handleExpired, h]
  | i :: is, s, h => by
    unfold handleExpired
    split
    · exact handleExpired_full is s h
    · rename_i o ho
      have he := expireOne_full (h o (List.mem_of_getElem? ho))
      have ih := handleExpired_full is _ (allGood_modifyAt (fun _ => (expireOne .full o).1) i s o h ho he.1)
      refine ⟨ih.1, ?_, ?_⟩
      · have := heldL_modifyAt .ts (fun _ => (expireOne .full o).1) i s o ho
        simp only at this ⊢; omega
      · have := heldL_modifyAt .shm (fun _ => (expireOne .full o).1) i s o ho
        simp only at this ⊢; omega

/-- Valid offers hold non-negative resources. -/
def NN (l : List SOffer) : Prop := ∀ o ∈ l, o.valid = true → 0 ≤ o.ts ∧ 0 ≤ o.shm

theorem dispose_keeps (v : Version) (hv : v ≠ .before) (u : Int) : ∀ (l : List SOffer) (i : Nat), NN l →
    ∀ f, heldL f (dispose v u i l) = heldL f l
  | [], _, _, _ => rfl
  | o :: os, i, h, f => by
    have hos : NN os := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have ih := dispose_keeps v hv u os (i + 1) hos f
    unfold dispose
    by_cases hm : o.user = u
    · simp only [hm, ite_true]
      split
      · cases f <;> simp [heldL_cons, contrib, get]
      · split
        · rename_i hvo
          split
          · rename_i hd
            have := h o List.mem_cons_self hvo
            have hd' : o.shm ≤ 0 ∧ o.ts ≤ 0 := by
              cases v <;> simp [dropTest] at hd hv ⊢ <;> omega
            simp only [heldL_cons, contrib, ih]
            cases f <;> simp [get, hvo] <;> omega
          · cases f <;> simp [heldL_cons, contrib, ih, get]
        · cases f <;> simp [heldL_cons, contrib, ih, get]
    · simp only [hm, ite_false, heldL_cons, ih]

theorem dispose_good (v : Version) (hv : v ≠ .before) (u : Int) : ∀ (l : List SOffer) (i : Nat), AllGood l →
    AllGood (dispose v u i l)
  | [], _, h => h
  | o :: os, i, h => by
    rw [allGood_cons] at h
    have ih := dispose_good v hv u os (i + 1) h.2
    have hg := h.1
    unfold dispose
    by_cases hm : o.user = u
    · simp only [hm, ite_true]
      split
      · exact allGood_cons.2 ⟨⟨fun hvo => hg.1 hvo, fun hvo => ⟨rfl, (hg.2 hvo).2⟩⟩, h.2⟩
      · split
        · rename_i hvo
          split
          · rename_i hd
            have := hg.1 hvo
            have hd' : o.shm ≤ 0 ∧ o.ts ≤ 0 := by
              cases v <;> simp [dropTest] at hd hv ⊢ <;> omega
            exact allGood_cons.2 ⟨⟨fun h' => by simp at h', fun _ => ⟨rfl, hd'.2, hd'.1⟩⟩, ih⟩
          · exact allGood_cons.2 ⟨⟨fun _ => hg.1 hvo, fun h' => by simp [hvo] at h'⟩, ih⟩
        · rename_i hvo
          exact allGood_cons.2 ⟨⟨fun h' => by simp [hvo] at h', fun _ => ⟨rfl, (hg.2 (by simpa using hvo)).2⟩⟩, ih⟩
    · simp only [hm, ite_false]
      exact allGood_cons.2 ⟨hg, ih⟩

theorem allGood_nn {l : List SOffer} (h : AllGood l) : NN l := fun o ho hv =>
  ⟨((h o ho).1 hv).1, ((h o ho).1 hv).2.1⟩

theorem heldL_replicate (f : Fld) : ∀ n : Nat, heldL f (List.replicate n unused) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, heldL_cons, heldL_replicate f n]; rfl

/-- The conservation invariant: every slot `Good`, running streams are streams (`≥ 0`),
nothing leaked. -/
def CInv (q : S) : Prop :=
  AllGood q.slots ∧ (∀ w ∈ q.running, 0 ≤ w) ∧ q.leak = 0 ∧ q.leakShm = 0

theorem cinv_init (n : Nat) : CInv (S.init n) := by
  refine ⟨?_, by simp [S.init], ?_, ?_⟩
  · intro o ho
    simp only [S.init, List.mem_cons, List.mem_replicate] at ho
    rcases ho with rfl | ⟨_, rfl⟩
    · exact ⟨fun _ => ⟨by decide, by decide, fun _ => ⟨rfl, rfl⟩⟩, fun h => by simp [slot0, lift, Quota.slot0] at h⟩
    · exact ⟨fun h => by simp [unused, lift, Quota.unused] at h, fun _ => ⟨rfl, by decide, by decide⟩⟩
  · simp [S.leak, S.held, S.init, heldL_cons, contrib, slot0, lift, Quota.slot0, heldL_replicate, get]
  · simp [S.leakShm, S.heldShm, S.init, heldL_cons, contrib, slot0, lift, Quota.slot0, heldL_replicate, get]

theorem cinv_step (c : Var) (hc : c.v = .full) (R : Int) {q q' : S} {e : SEv} (h : CInv q)
    (hs : q.step c R e = some q') : CInv q' := by
  obtain ⟨hg, hrn, hl, hls⟩ := h
  cases e with
  | offers ps =>
    simp only [S.step] at hs
    split at hs
    · rename_i hall
      simp only [Option.some.injEq] at hs; subst hs
      have hp : ∀ p ∈ ps.map lift, Drv p := by
        intro p hp
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
        have hall' : ps.all DriverOffer = true := by
          simp only [Bool.and_eq_true] at hall; exact hall.1
        exact lift_drv (List.all_eq_true.1 hall' p0 hp0)
      obtain ⟨g, hf⟩ := updateOffers_spec q.slots _ hg hp
      have := hf .ts; have := hf .shm
      refine ⟨g, hrn, ?_, ?_⟩ <;> simp only [S.leak, S.leakShm, S.held, S.heldShm] at * <;> omega
    · simp at hs
  | select u ex =>
    simp only [S.step] at hs
    split at hs
    · rename_i hu
      have hsel := selLoop_spec R u (fun i => ex.contains i) q.slots 0 0 0 hg
      generalize selLoop R u (fun i => ex.contains i) 0 0 0 q.slots = r at hs hsel
      obtain ⟨sl, en, pushed⟩ := r
      simp only at hs hsel
      have hcl := claimed_spec c en hg hsel.1 hsel.2
      cases en
      · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hs; subst hs
        rw [hc] at *
        have hh := handleExpired_full (q.pexp ++ pushed) _ hcl.1
        have := hcl.2 .ts; have := hcl.2 .shm
        refine ⟨hh.1, hrn, ?_, ?_⟩ <;> simp only [S.leak, S.leakShm, S.held, S.heldShm] at * <;> omega
      · simp only [ite_true, Option.some.injEq] at hs; subst hs
        have := hcl.2 .ts; have := hcl.2 .shm
        refine ⟨hcl.1, ?_, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact hu.1
          · exact hrn w hw
        all_goals simp only [S.leak, S.leakShm, S.held, S.heldShm] at *; omega
    · simp at hs
  | complete u b =>
    simp only [S.step] at hs
    split at hs
    · rename_i hu
      simp only [Option.some.injEq] at hs; subst hs
      have hu1 : u ≠ -1 := by have := hrn u hu.1; omega
      rw [hc]
      have c1 := cons_spec .shm u hu1 q.slots b hu.2 hg
      have c2 := cons_spec .ts u hu1 (cons .shm u b q.slots).1 1 (by decide) c1.1
      have hh := handleExpired_full q.pexp _ c2.1
      have hd := dispose_keeps .full (by decide) u _ 0 (allGood_nn hh.1)
      have hdg := dispose_good .full (by decide) u _ 0 hh.1
      have e3 := c1.2.2.1 .ts (by decide)
      have e4 := c2.2.2.1 .shm (by decide)
      have e5 := hd .ts; have e6 := hd .shm
      have e7 : min (cons .ts u 1 (cons .shm u b q.slots).1).2 1 = (cons .ts u 1 (cons .shm u b q.slots).1).2 :=
        Int.min_eq_left c2.2.2.2.2
      refine ⟨hdg, fun w hw => hrn w (List.mem_of_mem_erase hw), ?_, ?_⟩
      · simp only [S.leak, S.held, e7] at *; omega
      · simp only [S.leakShm, S.heldShm] at *; omega
    · simp at hs

theorem sreach_cinv {c : Var} (hc : c.v = .full) {R : Int} {n : Nat} {q : S} (h : SReach c R n q) :
    CInv q := by
  induction h with
  | init => exact cinv_init n
  | step e _ hs ih => exact cinv_step c hc R ih hs

/-- **Conservation, dev and #16394, any number of streams.** Every timeslice the reader
received is reported consumed, reported expired, still held in a valid offer (also the
offers of running streams: the driver's "transit"), or dropped on updateOffers' logged
"losts" path; the same for shared memory. -/
theorem claim_conserves {c : Var} (hc : c.v = .full) {R : Int} {n : Nat} {q : S}
    (h : SReach c R n q) :
    q.recvTs = q.consTs + q.expTs + q.held + q.dropTs ∧
    q.recvShm = q.consShm + q.expShm + q.heldShm + q.dropShm := by
  have := (sreach_cinv hc h).2.2
  simp only [S.leak, S.leakShm] at this; omega

theorem pr16394_no_leak {R : Int} {n : Nat} {q : S} (h : SReach .pr16394 R n q) :
    q.leak = 0 ∧ q.leakShm = 0 := (sreach_cinv rfl h).2.2

theorem dev_no_leak {R : Int} {n : Nat} {q : S} (h : SReach .dev R n q) :
    q.leak = 0 ∧ q.leakShm = 0 := (sreach_cinv rfl h).2.2

end DPL.QuotaClaim

/-! ## Ownership (#16394) -/

namespace DPL.QuotaClaim

open DPL.Quota (Version Score score modifyAt Fld DriverOffer getElem?_modifyAt)

/-- Every user of an offer in `l` satisfies `P`. -/
def UsersIn (P : Int → Prop) (l : List SOffer) : Prop := ∀ o ∈ l, o.user ≠ -1 → P o.user

theorem fillLoop_users : ∀ (os pend : List SOffer) (i : Nat) (lv : Option Nat),
    (∀ p ∈ pend, p.user = -1) → ∀ o ∈ (fillLoop i lv os pend).1, o ∈ os ∨ o.user = -1
  | [], _, _, _, _, o, ho => by simp [fillLoop] at ho
  | x :: xs, [], _, _, _, o, ho => by simp only [fillLoop] at ho; exact Or.inl ho
  | x :: xs, p :: ps, i, lv, hp, o, ho => by
    unfold fillLoop at ho
    split at ho
    · simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact Or.inl List.mem_cons_self
      · rcases fillLoop_users xs (p :: ps) (i + 1) (some i) hp o ho with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
    · simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact Or.inr (hp p List.mem_cons_self)
      · rcases fillLoop_users xs ps (i + 1) lv (fun q hq => hp q (List.mem_cons_of_mem _ hq)) o ho with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

theorem modifyAt_mem {α : Type} (g : α → α) : ∀ (j : Nat) (l : List α) (o : α),
    o ∈ modifyAt g j l → o ∈ l ∨ ∃ o' ∈ l, o = g o'
  | _, [], o, h => by simp [modifyAt] at h
  | 0, x :: xs, o, h => by
    simp only [modifyAt, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
    · exact Or.inl (List.mem_cons_of_mem _ h)
  | j + 1, x :: xs, o, h => by
    simp only [modifyAt, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl List.mem_cons_self
    · rcases modifyAt_mem g j xs o h with h | ⟨o', h1, h2⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨o', List.mem_cons_of_mem _ h1, h2⟩

theorem updateOffers_users {P : Int → Prop} (slots ps : List SOffer) (hs : UsersIn P slots)
    (hp : ∀ p ∈ ps, p.user = -1) : UsersIn P (updateOffers slots ps).1 := by
  have hp' : ∀ p ∈ ps.reverse, p.user = -1 := fun p h => hp p (List.mem_reverse.1 h)
  have hf := fillLoop_users slots ps.reverse 0 none hp'
  have hf' : UsersIn P (fillLoop 0 none slots ps.reverse).1 := fun o ho hu => by
    rcases hf o ho with h | h
    · exact hs o h hu
    · exact absurd h hu
  unfold updateOffers
  generalize fillLoop 0 none slots ps.reverse = r at hf'
  obtain ⟨a, rest, lv⟩ := r
  match rest, lv with
  | [], _ => exact hf'
  | x :: xs, none => exact hf'
  | x :: xs, some j =>
    intro o ho hu
    rcases modifyAt_mem _ j a o ho with h | ⟨o', h1, rfl⟩
    · exact hf' o h hu
    · have := (foldl_merge (x :: xs).reverse o').2.1
      rw [this] at hu ⊢; exact hf' o' h1 hu

theorem fillLoop_head (o : SOffer) (hv : o.valid = true) (os pend : List SOffer) (i : Nat)
    (lv : Option Nat) : (fillLoop i lv (o :: os) pend).1[0]? = some o := by
  cases pend with
  | nil => simp [fillLoop]
  | cons p ps => simp [fillLoop, hv]

theorem updateOffers_head (o : SOffer) (hv : o.valid = true) (os ps : List SOffer)
    (h0 : into0 (o :: os) ps = false) : (updateOffers (o :: os) ps).1[0]? = some o := by
  have hh := fillLoop_head o hv os ps.reverse 0 none
  unfold into0 at h0
  unfold updateOffers
  generalize fillLoop 0 none (o :: os) ps.reverse = r at hh h0
  obtain ⟨a, rest, lv⟩ := r
  match rest, lv with
  | [], _ => exact hh
  | x :: xs, none => exact hh
  | x :: xs, some j =>
    dsimp only at h0 hh ⊢
    have hj : j ≠ 0 := by
      intro hj; subst hj; simp at h0
    rw [getElem?_modifyAt]; simpa [Ne.symm hj] using hh

theorem selLoop_users (R u : Int) (exp : Nat → Bool) : ∀ (l : List SOffer) (i : Nat) (aS aT : Int),
    ∀ o ∈ (selLoop R u exp i aS aT l).1, o ∈ l ∨ o.user = u
  | [], _, _, _, o, ho => by simp [selLoop] at ho
  | x :: xs, i, aS, aT, o, ho => by
    have ih' : ∀ aS aT, o ∈ (selLoop R u exp (i + 1) aS aT xs).1 → o ∈ x :: xs ∨ o.user = u :=
      fun aS aT h => (selLoop_users R u exp xs (i + 1) aS aT o h).imp (List.mem_cons_of_mem _) id
    unfold selLoop at ho
    split at ho
    · split at ho
      · simp only [List.mem_cons] at ho
        rcases ho with rfl | ho
        · exact Or.inl List.mem_cons_self
        · exact ih' _ _ ho
      split at ho
      · simp only [List.mem_cons] at ho
        rcases ho with rfl | ho
        · exact Or.inl List.mem_cons_self
        · exact ih' _ _ ho
      split at ho
      · simp only [List.mem_cons] at ho
        rcases ho with rfl | ho
        · exact Or.inr rfl
        · exact Or.inl (List.mem_cons_of_mem _ ho)
      · simp only [List.mem_cons] at ho
        rcases ho with rfl | ho
        · exact Or.inr rfl
        · exact ih' _ _ ho
      · simp only [List.mem_cons] at ho
        rcases ho with rfl | ho
        · exact Or.inl List.mem_cons_self
        · exact ih' _ _ ho
    · simp only [List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact Or.inl List.mem_cons_self
      · exact ih' _ _ ho

theorem selLoop_pushed (R u : Int) (exp : Nat → Bool) : ∀ (l : List SOffer) (i : Nat) (aS aT : Int),
    ∀ k ∈ (selLoop R u exp i aS aT l).2.2, i ≤ k
  | [], _, _, _, k, hk => by simp [selLoop] at hk
  | x :: xs, i, aS, aT, k, hk => by
    have ih' : ∀ aS aT, k ∈ (selLoop R u exp (i + 1) aS aT xs).2.2 → i ≤ k :=
      fun aS aT h => Nat.le_of_succ_le (selLoop_pushed R u exp xs (i + 1) aS aT k h)
    unfold selLoop at hk
    split at hk
    · split at hk
      · exact ih' _ _ hk
      split at hk
      · simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact Nat.le_refl _
        · exact ih' _ _ hk
      split at hk
      · simp at hk
      · exact ih' _ _ hk
      · exact ih' _ _ hk
    · exact ih' _ _ hk

theorem selLoop_slot0 (R u : Int) (exp : Nat → Bool) (i : Nat) (aS aT : Int) (os : List SOffer) :
    selLoop R u exp i aS aT (slot0 :: os) =
      (slot0 :: (selLoop R u exp (i + 1) aS aT os).1, (selLoop R u exp (i + 1) aS aT os).2) := by
  have hs : score R slot0.toOffer aS aT = .unneeded := Quota.score_empty R aS aT _ rfl rfl
  conv => lhs; unfold selLoop
  simp only [hs]
  rfl

theorem expireOne_user (v : Version) (o : SOffer) :
    (expireOne v o).1.user = -1 ∨ (expireOne v o).1.user = o.user := by
  unfold expireOne; split <;> (split <;> simp)

theorem handleExpired_users {P : Int → Prop} (v : Version) : ∀ (is : List Nat) (s : List SOffer),
    UsersIn P s → UsersIn P (handleExpired v is s).1
  | [], s, h => h
  | i :: is, s, h => by
    unfold handleExpired
    split
    · exact handleExpired_users v is s h
    · rename_i o ho
      show UsersIn P (handleExpired v is (modifyAt (fun _ => (expireOne v o).1) i s)).1
      refine handleExpired_users (P := P) v is _ ?_
      intro o' ho' hu
      rcases modifyAt_mem _ i s o' ho' with h1 | ⟨o2, _, rfl⟩
      · exact h o' h1 hu
      · rcases expireOne_user v o with h2 | h2
        · exact absurd h2 hu
        · rw [h2] at hu ⊢; exact h o (List.mem_of_getElem? ho) hu

theorem handleExpired_get (v : Version) : ∀ (is : List Nat) (s : List SOffer) (k : Nat),
    k ∉ is → (handleExpired v is s).1[k]? = s[k]?
  | [], s, _, _ => rfl
  | i :: is, s, k, hk => by
    have hki : k ≠ i := fun h => hk (h ▸ List.mem_cons_self)
    have hk' : k ∉ is := fun h => hk (List.mem_cons_of_mem _ h)
    unfold handleExpired
    split
    · exact handleExpired_get v is s k hk'
    · rw [handleExpired_get v is _ k hk', getElem?_modifyAt]; simp [hki]

theorem cons_users (f : Fld) (u : Int) : ∀ (b : Int) (l : List SOffer),
    (cons f u b l).1.map SOffer.user = l.map SOffer.user
  | _, [] => rfl
  | b, o :: os => by
    unfold cons
    dsimp only
    split
    · split
      · simp [user_set]
      · simp [user_set, cons_users f u _ os]
    · simp [cons_users f u b os]

theorem usersIn_cons {P : Int → Prop} (f : Fld) (u b : Int) {l : List SOffer} (h : UsersIn P l) :
    UsersIn P (cons f u b l).1 := by
  intro o ho hu
  have : o.user ∈ l.map SOffer.user := by rw [← cons_users f u b l]; exact List.mem_map_of_mem ho
  obtain ⟨o', h1, h2⟩ := List.mem_map.1 this
  rw [← h2] at hu ⊢; exact h o' h1 hu

theorem cons_head (f : Fld) (u b : Int) (o : SOffer) (os : List SOffer) (hu : o.user ≠ u) :
    (cons f u b (o :: os)).1[0]? = some o := by
  simp [cons, hu]

theorem dispose_users (v : Version) (u : Int) (hu : u ≠ -1) : ∀ (l : List SOffer) (i : Nat),
    (i = 0 → ∀ o ∈ l.head?, o.user ≠ u) →
    ∀ o ∈ dispose v u i l, o.user ≠ u ∧ (o.user = -1 ∨ o ∈ l)
  | [], _, _, o, ho => by simp [dispose] at ho
  | x :: xs, i, h0, o, ho => by
    have ih' : o ∈ dispose v u (i + 1) xs → o.user ≠ u ∧ (o.user = -1 ∨ o ∈ x :: xs) := fun h =>
      (dispose_users v u hu xs (i + 1) (fun h => absurd h (Nat.succ_ne_zero i)) o h).imp id
        (Or.imp id (List.mem_cons_of_mem _))
    unfold dispose at ho
    by_cases hx : x.user = u
    · have hi : i ≠ 0 := fun hi => h0 hi x (by simp) hx
      simp only [hx, ite_true, hi, ite_false] at ho
      split at ho
      · split at ho
        · simp only [List.mem_cons] at ho
          rcases ho with rfl | ho
          · exact ⟨by simp; omega, Or.inl rfl⟩
          · exact ih' ho
        · simp only [List.mem_cons] at ho
          rcases ho with rfl | ho
          · exact ⟨by simp; omega, Or.inl rfl⟩
          · exact ih' ho
      · simp only [List.mem_cons] at ho
        rcases ho with rfl | ho
        · exact ⟨by simp; omega, Or.inl rfl⟩
        · exact ih' ho
    · simp only [hx, ite_false, List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact ⟨hx, Or.inr List.mem_cons_self⟩
      · exact ih' ho

/-- The ownership invariant: slot 0 is as the constructor made it (it never takes resources,
so it is never selected, never expires), `mExpiredOffers` does not hold it, running streams
are streams, and every user is a running stream. -/
def OInv (q : S) : Prop :=
  q.slots[0]? = some slot0 ∧ 0 ∉ q.pexp ∧ (∀ w ∈ q.running, 0 ≤ w) ∧
    UsersIn (· ∈ q.running) q.slots

theorem oinv_init (n : Nat) : OInv (S.init n) := by
  refine ⟨rfl, by simp [S.init], by simp [S.init], ?_⟩
  intro o ho hu
  simp only [S.init, List.mem_cons, List.mem_replicate] at ho
  rcases ho with rfl | ⟨_, rfl⟩ <;> simp [slot0, unused, lift] at hu

theorem usersIn_mono {P Q : Int → Prop} {l : List SOffer} (h : UsersIn P l) (hpq : ∀ w, P w → Q w) :
    UsersIn Q l := fun o ho hu => hpq _ (h o ho hu)

theorem slot0_user : slot0.user = -1 := rfl

theorem cons_cons (f : Fld) (u b : Int) (o : SOffer) (os : List SOffer) (hu : o.user ≠ u) :
    (cons f u b (o :: os)).1 = o :: (cons f u b os).1 := by
  simp [cons, hu]

theorem head_eq {l : List SOffer} {o : SOffer} (h : l[0]? = some o) : ∃ t, l = o :: t := by
  cases l with
  | nil => simp at h
  | cons x xs => simp at h; exact ⟨xs, by rw [h]⟩

theorem dispose_slot0 (v : Version) (u : Int) (hu : u ≠ -1) (t : List SOffer) :
    dispose v u 0 (slot0 :: t) = slot0 :: dispose v u 1 t := by
  have : slot0.user ≠ u := fun h => hu (by rw [← h]; rfl)
  simp [dispose, this]

theorem oinv_step (c : Var) (hc : c.claimOnEnough = true) (R : Int) {q q' : S} {e : SEv}
    (h : OInv q) (hs : q.step c R e = some q') : OInv q' := by
  obtain ⟨h0, hp0, hrn, hus⟩ := h
  obtain ⟨os, hq⟩ := head_eq h0
  cases e with
  | offers ps =>
    simp only [S.step] at hs
    split at hs
    · rename_i hg
      simp only [Option.some.injEq] at hs; subst hs
      have hi : into0 q.slots (ps.map lift) = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg; exact hg.2
      refine ⟨?_, hp0, hrn, ?_⟩
      · rw [hq] at hi ⊢; exact updateOffers_head slot0 rfl os _ hi
      · exact updateOffers_users q.slots _ hus (fun p hp => by
          obtain ⟨p0, _, rfl⟩ := List.mem_map.1 hp; rfl)
    · simp at hs
  | select u ex =>
    simp only [S.step] at hs
    split at hs
    · rename_i hu
      have hsl := selLoop_slot0 R u (fun i => ex.contains i) 0 0 0 os
      have hU := selLoop_users R u (fun i => ex.contains i) os 1 0 0
      have hP := selLoop_pushed R u (fun i => ex.contains i) os 1 0 0
      rw [hq, hsl] at hs
      generalize selLoop R u (fun i => ex.contains i) 1 0 0 os = r at hs hU hP
      obtain ⟨sl, en, pushed⟩ := r
      have hpn : 0 ∉ q.pexp ++ pushed := by
        simp only [List.mem_append, not_or]; exact ⟨hp0, fun h => by have := hP 0 h; omega⟩
      cases en
      · simp only [claimed, hc, Bool.not_false, Bool.and_self, ite_true, Bool.false_eq_true,
          ite_false, Option.some.injEq] at hs
        subst hs
        refine ⟨?_, by simp, hrn, ?_⟩
        · rw [handleExpired_get c.v _ _ 0 hpn, ← hq]; exact h0
        · rw [← hq]; exact handleExpired_users c.v _ _ hus
      · simp only [claimed, hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
          ite_true, Option.some.injEq] at hs
        subst hs
        refine ⟨rfl, hpn, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact hu.1
          · exact hrn w hw
        · intro o ho hou
          simp only [List.mem_cons] at ho ⊢
          rcases ho with rfl | ho
          · exact absurd slot0_user hou
          · rcases hU o ho with h1 | h1
            · exact Or.inr (hus o (by rw [hq]; exact List.mem_cons_of_mem _ h1) hou)
            · exact Or.inl h1
    · simp at hs
  | complete u b =>
    simp only [S.step] at hs
    split at hs
    · rename_i hu
      simp only [Option.some.injEq] at hs; subst hs
      have hu1 : u ≠ -1 := by have := hrn u hu.1; omega
      have hsu : slot0.user ≠ u := fun h => hu1 (by rw [← h]; rfl)
      have hc2 : (cons .ts u 1 (cons .shm u b q.slots).1).1 =
          slot0 :: (cons .ts u 1 (cons .shm u b os).1).1 := by
        rw [hq, cons_cons _ _ _ _ _ hsu, cons_cons _ _ _ _ _ hsu]
      have hp : 0 ∉ q.pexp := hp0
      have hh0 := handleExpired_get c.v q.pexp (cons .ts u 1 (cons .shm u b q.slots).1).1 0 hp
      have hL0 : (cons .ts u 1 (cons .shm u b q.slots).1).1[0]? = some slot0 := by rw [hc2]; rfl
      rw [hL0] at hh0
      have hhu : UsersIn (· ∈ q.running)
          (handleExpired c.v q.pexp (cons .ts u 1 (cons .shm u b q.slots).1).1).1 :=
        handleExpired_users c.v _ _ (usersIn_cons .ts u 1 (usersIn_cons .shm u b hus))
      generalize handleExpired c.v q.pexp (cons .ts u 1 (cons .shm u b q.slots).1).1 = hres at hh0 hhu
      obtain ⟨t, ht⟩ := head_eq hh0
      refine ⟨?_, by simp, fun w hw => hrn w (List.mem_of_mem_erase hw), ?_⟩
      · simp only [ht, dispose_slot0 c.v u hu1]; rfl
      · intro o ho hou
        have hd := dispose_users c.v u hu1 hres.1 0 (fun _ o' ho' => by
          rw [ht] at ho'; simp at ho'; rw [← ho']; exact hsu) o ho
        rcases hd.2 with h1 | h1
        · exact absurd h1 hou
        · exact (List.mem_erase_of_ne hd.1).2 (hhu o h1 hou)
    · simp at hs

theorem sreach_oinv {c : Var} (hc : c.claimOnEnough = true) {R : Int} {n : Nat} {q : S}
    (h : SReach c R n q) : OInv q := by
  induction h with
  | init => exact oinv_init n
  | step e _ hs ih => exact oinv_step c hc R ih hs

/-- **Ownership (#16394).** In every reachable state, every offer with a user is owned by a
running stream: one which `selectOffer` dispatched (`enough`) and whose `run_completion`
(and so `dispose`) has not run yet. Holds for any `handleExpired` / `dispose` version. -/
theorem claim_owned {c : Var} (hc : c.claimOnEnough = true) {R : Int} {n : Nat} {q : S}
    (h : SReach c R n q) : Owned q := (sreach_oinv hc h).2.2.2

theorem pr16394_owned {R : Int} {n : Nat} {q : S} (h : SReach .pr16394 R n q) : Owned q :=
  claim_owned rfl h

/-! ### Drain: with #16394 any stream expires everything nobody runs on -/

theorem selLoop_all (R u : Int) (exp : Nat → Bool) : ∀ (l : List SOffer) (i : Nat) (aS aT : Int),
    AllGood l → (∀ o ∈ l, o.user = -1) → (∀ k, k < l.length → exp (i + k) = true) →
    (selLoop R u exp i aS aT l).1 = l ∧ (selLoop R u exp i aS aT l).2.1 = false ∧
    ∀ k o, l[k]? = some o → o.valid = true → 0 ≤ o.runtime → i + k ∈ (selLoop R u exp i aS aT l).2.2
  | [], _, _, _, _, _, _ => by simp [selLoop]
  | o :: os, i, aS, aT, hg, hu, he => by
    rw [allGood_cons] at hg
    have he' : ∀ k, k < os.length → exp (i + 1 + k) = true := fun k hk => by
      have := he (k + 1) (by simp; omega); rwa [show i + (k + 1) = i + 1 + k by omega] at this
    have ih := selLoop_all R u exp os (i + 1) aS aT hg.2 (fun o' h => hu o' (List.mem_cons_of_mem _ h)) he'
    have hou : o.user = -1 := hu o List.mem_cons_self
    unfold selLoop
    by_cases hv : o.valid = true
    · simp only [hv, ite_true, hou, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false]
      by_cases hr : 0 ≤ o.runtime
      · have hx : (decide (0 ≤ o.runtime) && exp i) = true := by
          simp [hr]; have := he 0 (by simp); simpa using this
        simp only [hx, ite_true]
        refine ⟨by rw [ih.1], ih.2.1, fun k o' hk hv' hr' => ?_⟩
        cases k with
        | zero => simp
        | succ k =>
          simp at hk
          have := ih.2.2 k o' hk hv' hr'
          simp only [List.mem_cons]; right; rwa [show i + (k + 1) = i + 1 + k by omega]
      · have hx : (decide (0 ≤ o.runtime) && exp i) = false := by simp [hr]
        have hz := (hg.1.1 hv).2.2 (by omega)
        have hs : score R o.toOffer aS aT = .unneeded := Quota.score_empty R aS aT _ hz.1 hz.2
        simp only [hx, Bool.false_eq_true, ite_false, hs]
        refine ⟨by rw [ih.1], ih.2.1, fun k o' hk hv' hr' => ?_⟩
        cases k with
        | zero => simp at hk; subst hk; omega
        | succ k =>
          simp at hk
          rw [show i + (k + 1) = i + 1 + k by omega]; exact ih.2.2 k o' hk hv' hr'
    · have hv' : o.valid = false := by simpa using hv
      simp only [hv', Bool.false_eq_true, ite_false]
      refine ⟨by rw [ih.1], ih.2.1, fun k o' hk hv'' hr' => ?_⟩
      cases k with
      | zero => simp at hk; subst hk; simp [hv'] at hv''
      | succ k =>
        simp at hk
        rw [show i + (k + 1) = i + 1 + k by omega]; exact ih.2.2 k o' hk hv'' hr'

theorem expireOne_full_idem (o : SOffer) :
    expireOne .full (expireOne .full o).1 = ((expireOne .full o).1, 0, 0) := by
  unfold expireOne
  by_cases h : o.shm < 0 ∧ o.ts < 0
  · simp [h]
  · simp [h]

theorem handleExpired_slots : ∀ (is : List Nat) (s : List SOffer) (k : Nat),
    (handleExpired .full is s).1[k]? =
      if k ∈ is then (s[k]?).map (fun o => (expireOne .full o).1) else s[k]?
  | [], s, k => by simp [handleExpired]
  | i :: is, s, k => by
    unfold handleExpired
    split
    · rename_i hn
      rw [handleExpired_slots is s k]
      by_cases hk : k = i
      · subst hk; simp [hn]
      · simp [hk]
    · rename_i o ho
      rw [handleExpired_slots is _ k, getElem?_modifyAt]
      by_cases hk : k = i
      · subst hk; simp only [ho, List.mem_cons, true_or, ite_true, Option.map_some]
        split <;> simp [expireOne_full_idem]
      · simp [hk]

theorem heldL_zero (f : Fld) : ∀ (l : List SOffer),
    (∀ (k : Nat) (o : SOffer), l[k]? = some o → contrib f o = 0) → heldL f l = 0
  | [], _ => rfl
  | o :: os, h => by
    rw [heldL_cons, h 0 o rfl, heldL_zero f os (fun k o' hk => h (k + 1) o' (by simpa using hk))]; rfl

/-- **Drain (#16394).** In a reachable state where no stream runs, one `selectOffer` on any
free stream with every offer past its runtime selects nothing, and afterwards the reader
holds no timeslice and no byte: everything received is consumed or expired (or dropped on
the "losts" path). On dev an offer of a stream whose select failed is skipped before its
expiry is looked at: `livelock_dev`. -/
theorem pr16394_drain {R : Int} {n : Nat} {q : S} (h : SReach .pr16394 R n q) (hr : q.running = [])
    (u : Int) (hu : 0 ≤ u) :
    ∃ q', q.step .pr16394 R (.select u (List.range q.slots.length)) = some q' ∧
      q'.held = 0 ∧ q'.heldShm = 0 ∧ q'.running = [] ∧
      q'.recvTs = q'.consTs + q'.expTs + q'.dropTs ∧
      q'.recvShm = q'.consShm + q'.expShm + q'.dropShm := by
  have hi := sreach_cinv (c := .pr16394) rfl h
  have hown := pr16394_owned h
  have hus : ∀ o ∈ q.slots, o.user = -1 := fun o ho => by
    refine Decidable.byContradiction fun hne => ?_
    have := hown o ho hne; rw [hr] at this; simp at this
  have hsel := selLoop_all R u (fun i => (List.range q.slots.length).contains i) q.slots 0 0 0 hi.1 hus
    (fun k hk => by simp [hk])
  have hg : 0 ≤ u ∧ u ∉ q.running := ⟨hu, by rw [hr]; simp⟩
  have hs : ∃ q', q.step .pr16394 R (.select u (List.range q.slots.length)) = some q' := by
    simp only [S.step]; rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ := hs
  have hc := claim_conserves (c := .pr16394) rfl (SReach.step _ h hq')
  have hzero : (∀ f, heldL f q'.slots = 0) ∧ q'.running = [] := by
    simp only [S.step] at hq'; rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at hq'
    generalize hsl : selLoop R u (fun i => (List.range q.slots.length).contains i) 0 0 0 q.slots = r at hq' hsel
    obtain ⟨sl, en, pushed⟩ := r
    simp only at hsel hq'
    obtain ⟨h1, h2, h3⟩ := hsel
    subst h1 h2
    simp only [Bool.false_eq_true, ite_false, Option.some.injEq, claimed] at hq'
    subst hq'
    refine ⟨fun f => ?_, hr⟩
    apply heldL_zero
    intro k o hk
    simp only [ite_self] at hk
    rw [show Var.pr16394.v = .full from rfl, handleExpired_slots] at hk
    split at hk
    · simp only [Option.map_eq_some_iff] at hk
      obtain ⟨o0, _, rfl⟩ := hk
      have := (expireOne_full (hi.1 o0 (List.mem_of_getElem? (by assumption)))).2.2.2
      simp [contrib, this]
    · rename_i hnk
      have hg := hi.1 o (List.mem_of_getElem? hk)
      unfold contrib
      split
      · rename_i hv
        have hr : ¬ 0 ≤ o.runtime := fun hr =>
          hnk (List.mem_append_right _ (by simpa using h3 k o hk hv hr))
        have := (hg.1 hv).2.2 (by omega)
        cases f <;> simp [get, this]
      · rfl
  refine ⟨q', hq', hzero.1 .ts, hzero.1 .shm, hzero.2, ?_, ?_⟩
  · have := hc.1; simp only [S.held, hzero.1 .ts] at this; omega
  · have := hc.2; simp only [S.heldShm, hzero.1 .shm] at this; omega

end DPL.QuotaClaim

/-! ## Traces (kernel `decide`; shared memory in MB, request `R = 100`) -/

namespace DPL.QuotaClaim

open DPL.Quota (Version Fld tsOffer shmOffer)

def runS (c : Var) (n : Nat) (es : List SEv) : Option S := (S.init n).run c 100 es

def obs (q : S) : Int × Int × Int × Int × Int := (q.recvTs, q.consTs, q.expTs, q.held, q.leak)

def S.leakS (q : S) : Int := q.recvTs - q.reads - q.expTs - q.held - q.dropTs

def obsS (q : S) : Int × Int × Int × Int × Int × Int :=
  (q.recvTs, q.reads, q.expTs, q.held, q.leak, q.leakS)

/-! ### B1, G, G2 on one stream (stream 0): `Quota`'s traces, and #16394 alone -/

/-- `Quota.b1`: a select runs, then completes; the next select fails; ... -/
def b1 : List SEv :=
  [.offers [tsOffer 1, tsOffer 1, shmOffer 100], .select 0 [], .complete 0 100, .select 0 [],
   .offers [tsOffer 1, shmOffer 100], .select 0 [], .complete 0 100]

def ghost : List SEv :=
  [.offers [shmOffer 100, shmOffer 100], .select 0 [1],
   .offers [tsOffer 1, shmOffer 100], .select 0 [1, 2],
   .offers [shmOffer 100], .select 0 [], .complete 0 100]

def g2 : List SEv :=
  [.offers [tsOffer 1, shmOffer 100, shmOffer 50, shmOffer 100, shmOffer 100], .select 0 [1, 2, 4],
   .offers [tsOffer 1, shmOffer 100, shmOffer 100], .select 0 [1, 2, 3],
   .offers [shmOffer 100], .select 0 [], .complete 0 100]

/-- With one stream and the marks kept always, the model is `Quota.Q` (each `Quota` select
is a select and, on `enough`, the completion). -/
theorem agree_b1 (v : Version) : (runS ⟨v, false⟩ 3 b1).map obs = (Quota.runQ v 3 Quota.b1).map Quota.obs := by
  cases v <;> decide
theorem agree_ghost (v : Version) :
    (runS ⟨v, false⟩ 3 ghost).map obs = (Quota.runQ v 3 Quota.ghost).map Quota.obs := by
  cases v <;> decide
theorem agree_g2 (v : Version) :
    (runS ⟨v, false⟩ 5 g2).map obsS = (Quota.runQ v 5 Quota.g2).map Quota.obsS := by
  cases v <;> decide

/-- B1 with the dispose before #16334: the failed select marks slot 3, the next dispose
drops its timeslice (`Quota.b1_before`). -/
theorem b1_noclaim : (runS ⟨.before, false⟩ 3 b1).map obs = some (3, 2, 0, 0, 1) := by decide
/-- #16394 alone (dispose before #16334): the failed select marks nothing, the timeslice
stays held. -/
theorem b1_claim : (runS ⟨.before, true⟩ 3 b1).map obs = some (3, 2, 0, 1, 0) := by decide

/-- G without #16338: the expired offer keeps the mark of a failed select (ghost), the
consumer takes -1 from it (`Quota.ghost_pr`). -/
theorem ghost_noclaim : (runS ⟨.pr, false⟩ 3 ghost).map obs = some (1, 0, 0, 0, 1) := by decide
/-- #16394 alone (without #16338): no ghost, no leak. -/
theorem ghost_claim : (runS ⟨.pr, true⟩ 3 ghost).map obs = some (1, 1, 0, 0, 0) := by decide

theorem g2_noclaim : (runS ⟨.pr, false⟩ 5 g2).map obsS = some (2, 1, 0, 0, 1, 1) := by decide
theorem g2_claim : (runS ⟨.pr, true⟩ 5 g2).map obsS = some (2, 1, 0, 1, 0, 0) := by decide
/-- #16394 on dev: the same. -/
theorem g2_pr16394 : (runS .pr16394 5 g2).map obsS = some (2, 1, 0, 1, 0, 0) := by decide

/-! ### The livelock (the commit's new test, test_ComputingQuotaEvaluator.cxx:301-318 at cb38f82c6641)

3 slots besides slot 0. The driver offers 95 MB (→ slot 1) and a timeslice (→ slot 2);
stream 2 selects: `More`, `More`, not enough. 100 MB arrive (→ slot 3). -/
def strand : List SEv := [.offers [tsOffer 1, shmOffer 95], .select 2 [], .offers [shmOffer 100]]

def ownersL (q : S) : List Int := q.slots.map SOffer.user
def strandObs (q : S) : Int × Int × Int × List Int × List Int :=
  (q.reads, q.held, q.heldShm, q.running, ownersL q)

/-- Dev: slots 1 and 2 are owned by stream 2, which does not run. -/
theorem strand_dev : (runS .dev 3 strand).map strandObs = some (0, 1, 195, [], [-1, 2, 2, -1]) := by
  decide
/-- #16394: the failed select owns nothing. -/
theorem strand_pr : (runS .pr16394 3 strand).map strandObs = some (0, 1, 195, [], [-1, -1, -1, -1]) := by
  decide

theorem sreach_run {c : Var} {R : Int} {n : Nat} : ∀ (es : List SEv) {q q' : S},
    SReach c R n q → q.run c R es = some q' → SReach c R n q'
  | [], q, q', h, hr => by simp [S.run] at hr; subst hr; exact h
  | e :: es, q, q', h, hr => by
    simp only [S.run] at hr
    cases hs : q.step c R e with
    | none => rw [hs] at hr; simp at hr
    | some q1 => rw [hs] at hr; exact sreach_run es (SReach.step e h hs) hr

/-- **Ownership fails on dev**: a reachable state with offers owned by a stream that does
not run. -/
theorem dev_ghost_owner : ∃ q, SReach .dev 100 3 q ∧ ¬ Owned q := by
  cases hr : runS .dev 3 strand with
  | none => simp [runS] at hr; exact absurd hr (by decide)
  | some q =>
    refine ⟨q, sreach_run strand SReach.init hr, fun ho => ?_⟩
    have hq : (runS .dev 3 strand).map (fun q => decide (∀ o ∈ q.slots, o.user ≠ -1 → o.user ∈ q.running)) =
        some false := by decide
    rw [hr] at hq; simp only [Option.map_some, Option.some.injEq, decide_eq_false_iff_not] at hq
    exact hq ho

/-- The state after `strand` on dev. -/
def strandDev : S :=
  { slots := [slot0, { shm := 95, ts := 0, runtime := 10000, user := 2, valid := true },
              { shm := 0, ts := 1, runtime := 10000, user := 2, valid := true },
              { shm := 100, ts := 0, runtime := 10000, user := -1, valid := true }],
    running := [], pexp := [], recvTs := 1, recvShm := 195, consTs := 0, consShm := 0,
    expTs := 0, expShm := 0, reads := 0, dropTs := 0, dropShm := 0 }

theorem strandDev_eq : runS .dev 3 strand = some strandDev := by decide

theorem strandDev_sel (e : Nat → Bool) :
    selLoop 100 3 e 0 0 0 strandDev.slots =
      if e 3 then (strandDev.slots, false, [3])
      else (strandDev.slots.take 3 ++ [{ shm := 100, ts := 0, runtime := 10000, user := 3, valid := true }],
            false, []) := by
  cases h : e 3 <;> simp [strandDev, selLoop, h, Quota.score, SOffer.toOffer, slot0, lift, Quota.slot0]

/-- **Dev: stream 3 cannot use them**, whatever has expired: its select fails, slots 1 and 2
stay valid, unexpired and owned by stream 2. -/
theorem dev_stranded (ex : List Nat) : ∃ q', strandDev.step .dev 100 (.select 3 ex) = some q' ∧
    q'.reads = 0 ∧ q'.running = [] ∧
    q'.slots[1]? = some { shm := 95, ts := 0, runtime := 10000, user := 2, valid := true } ∧
    q'.slots[2]? = some { shm := 0, ts := 1, runtime := 10000, user := 2, valid := true } := by
  have hs := strandDev_sel (fun i => ex.contains i)
  simp only [S.step]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide : (0 : Int) ≤ 3 ∧ (3 : Int) ∉ strandDev.running)), hs]
  cases ex.contains 3 <;> exact ⟨_, rfl, rfl, rfl, by decide, by decide⟩

/-- **Dev: nothing expires them either** but stream 2 itself: stream 3's select with every
offer past its runtime expires slot 3 and leaves 95 MB and the timeslice held, by nobody
running. -/
theorem livelock_dev :
    (runS .dev 3 (strand ++ [.select 3 [1, 2, 3]])).map strandObs = some (0, 1, 95, [], [-1, 2, 2, -1]) := by
  decide

/-- **#16394: stream 3 runs** on 95 + 100 MB and the timeslice. -/
theorem livelock_pr :
    (runS .pr16394 3 (strand ++ [.select 3 []])).map strandObs = some (1, 1, 195, [3], [-1, 3, 3, 3]) := by
  decide

/-- ... and, as in the test, after its completion stream 2 fails (no timeslice) and the
expiry takes the 195 MB left (`totalExpiredBytes == 195000000`, one timeslice consumed). -/
theorem livelock_pr_drain :
    (runS .pr16394 3 (strand ++ [.select 3 [], .complete 3 0, .select 2 [], .select 3 [1, 2, 3]])).map
      (fun q => (q.reads, q.consTs, q.expShm, q.held, q.heldShm)) = some (1, 1, 195, 0, 0) := by
  decide

end DPL.QuotaClaim
