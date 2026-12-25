/-!
# The reader's offers: `ComputingQuotaEvaluator` at offer level

Source of truth: O2 remote/dev 4e7653ba9d3a and AliceO2Group/AliceO2 #16334 (9950b3c61309).
Read-only copies of the C++ are in ~/src/data/pr16334-20261211/src/.

**Current (remote/dev 0d267ec5d787, 2026-12-12).** #16334 is merged as 8b3e550f4c93: the
merged diff of ComputingQuotaEvaluator.cxx is the analysed one (`dispose`, :226-251, test
`sharedMemory <= 0 && timeslices <= 0` at :244). The G follow-up (#16338, "DPL: forget the
user of an expired offer") is merged as 77566675517a, the same diff as the analysed local
commit 3a322f7bfbbb: `handleExpired` (0d267ec5d787 :299-341) sets `offer.user = -1`
(0d267ec5d787 :301-302) before anything else. So the current evaluator is
`Version.current = .full`. `Version.before` (B1/B2 in `QuotaFindings`) and
`Version.pr = Version.at6d11` (path G, 6d11296827de) are **historical**. The line numbers
below are those of 6d11296827de (`citations.json` has them at the pinned revision; in
ComputingQuotaEvaluator.cxx the lines after :300 moved down by 2). Line numbers at
6d11296827de: constructor :31-54,
`selectOffer` :65-216 (the user/expiry tests :150-161), `consume` :218-223, `updateOffers`
:254-297, `handleExpired` :299-339 (`totalExpiredTimeslices` :328);
ComputingQuotaEvaluator.h:35 (`MAX_INFLIGHT_OFFERS = 32`); WSDriverClient.cxx:98, :123
(`/shm-offer`, `/timeslice-offer`); ResourcePolicyHelpers.cxx:43; DataProcessingDevice.cxx
`run_completion` :234-278 (consume :270-273, `handleExpired` :274, `dispose` :275, then
`doHousekeeping` :276, added by #16327, which does not touch the evaluator), `updateOffers`
:1332, `selectOffer` :1390, `if (enough)` :1437, `handleExpired` after a failed select
:1502; DataProcessor.cxx:125-146 (`disposeResources`).

## What the C++ does (file: function)

* `ComputingQuotaOffer` (include/Framework/ComputingQuotaOffer.h): `cpu`, `memory`,
  `sharedMemory`, `timeslices`, `runtime` (ms), `user` (task id, -1 = none), `score`,
  `valid`. `ComputingQuotaEvaluator` (ComputingQuotaEvaluator.h) holds 32 of them
  (`MAX_INFLIGHT_OFFERS`). Slot 0 is created valid and empty with `runtime = -1`
  (never expires; constructor in ComputingQuotaEvaluator.cxx).
* The driver offers the two resources separately (ArrowSupport.cxx `offerResources`,
  `/shm-offer 100` MB, `/timeslice-offer 1`); WSDriverClient.cxx parses them into
  `DeviceState::pendingOffers` as `{sharedMemory = N·10⁶, timeslices = 0}` and
  `{sharedMemory = 0, timeslices = N}`, both `runtime = 10000`, `user = -1`, `valid`.
* `ComputingQuotaEvaluator::updateOffers` (run loop, DataProcessingDevice.cxx): walks the
  slots; stops as soon as `pending` is empty; a valid slot sets `lastValid`; an invalid
  slot is overwritten by `pending.back()` (popped) and made valid. Offers still pending
  after the walk are **coalesced** into `lastValid` (sums of cpu/memory/sharedMemory/
  timeslices, `runtime = max`, `received` unchanged); if there is no `lastValid` they are
  dropped ("ComputingQuotaOffer losts").
* `ComputingQuotaEvaluator::selectOffer` with the reader's request
  `rateLimitedSharedMemoryBoundTask("internal-dpl-aod-reader.*", 100000000, 1)`
  (ResourcePolicy.cxx, ResourcePolicyHelpers.cxx): walks the slots, skips invalid ones,
  other users' ones and expired ones (`runtime >= 0 && runtime + received < now`, pushed to
  `mExpiredOffers`); scores the others against the accumulated offer; `More` and `Enough`
  set `user = task` and accumulate; `Enough` stops the walk. Offers selected with `More`
  keep `user = task` even if the walk ends without `Enough`.
* After the reader ran (DataProcessingDevice.cxx `run_completion`):
  `consume` runs each `offerConsumers` entry: the shared-memory one (DataProcessor.cxx,
  `disposeResources`: bytes sent) and the timeslice one (CommonDataProcessors.cxx
  `wrapWithTimesliceConsumption`: 1). Both walk **all** slots with `user == task` (valid
  or not) and take `min(remaining, field)` from each until nothing remains. Then
  `reportConsumedOffer` adds the taken bytes to `totalConsumedBytes` and
  `min(taken timeslices, 1)` to `totalConsumedTimeslices`
  (`timeslice-offer-number-consumed`); then `handleExpired`; then `dispose`.
* `ComputingQuotaEvaluator::handleExpired` (also after a `selectOffer` that found too
  little, DataProcessingDevice.cxx): for each offer in `mExpiredOffers`, unless
  `sharedMemory < 0 && timeslices < 0`, adds `max(·, 0)` of its shared memory /
  timeslices to `totalExpiredBytes` / `totalExpiredTimeslices` (`arrow-bytes-expired`,
  `timeslices-expired`), sets both to -1 and `valid = false`. It does **not** reset `user`.
* `ComputingQuotaEvaluator::dispose(task)`: for each slot with `user == task`: `user = -1`;
  slot 0 → `return`; invalid → skip; **before #16334**: `sharedMemory <= 0` → `valid =
  false`; **after**: `sharedMemory <= 0 && timeslices <= 0` → `valid = false`.

## What is modelled

One task (the reader), so `user` is `mine : Bool`. `cpu`/`memory` are 0 in every offer the
driver sends and are left out; `score` only steers logging. Time is abstract: a select
takes the set of offers that are past `received + runtime` as an argument (`exp`), any
set is allowed, so expiry may happen at any time after an offer arrives (`received` is
not tracked; coalescing keeps it, which only moves the expiry earlier). Shared memory is
in arbitrary units with request `R` (the C++ is bytes, `R = 10⁸`; all operations are
sums, differences, `min` and comparisons, so scaling is exact).

Three versions: `before` (remote/dev), `pr` (#16334), `full` (#16334 plus
`handleExpired` resetting `user`, a candidate, not in O2).

**Since 10e621402a6d (#16394, 2026-12-25)** `selectOffer` claims the offers only when they
are enough. `selLoop` here marks them during the walk and keeps the marks of a failed
select: as `selectOffer` it is the code up to 97ae25d428d9, **historical** since. Dev's
evaluator is `QuotaClaim.Var.pr16394` (several streams; `dispose` and `handleExpired` are
`Version.full` there too).
-/

namespace DPL.Quota

structure Offer where
  shm : Int
  ts : Int
  runtime : Int
  mine : Bool
  valid : Bool
deriving DecidableEq, Repr

/-- Slot 0 as built by the constructor. -/
def slot0 : Offer := { shm := 0, ts := 0, runtime := -1, mine := false, valid := true }
/-- A default-constructed (`valid = false`) slot. -/
def unused : Offer := { shm := 0, ts := 0, runtime := 0, mine := false, valid := false }
/-- `/shm-offer` and `/timeslice-offer` as parsed by WSDriverClient.cxx. -/
def shmOffer (x : Int) : Offer := { shm := x, ts := 0, runtime := 10000, mine := false, valid := true }
def tsOffer (n : Int) : Offer := { shm := 0, ts := n, runtime := 10000, mine := false, valid := true }

/-- What the driver can send: non-negative, unowned, valid, 10 s. -/
def DriverOffer (p : Offer) : Bool :=
  p.mine == false && p.valid && p.runtime == 10000 && decide (0 ≤ p.shm) && decide (0 ≤ p.ts)

/-- `before`: remote/dev 4e7653ba9d3a, **historical**. `pr`: #16334, merged as
8b3e550f4c93, the code at 6d11296827de, **historical** since the G follow-up was merged.
`full`: `pr` + `handleExpired` resetting `user` (#16338, merged as 77566675517a): the code
on remote/dev 0d267ec5d787. -/
inductive Version | before | pr | full
deriving DecidableEq, Repr

/-- The evaluator on remote/dev 0d267ec5d787: #16334 and the G follow-up ("DPL: forget
the user of an expired offer", 77566675517a: `offer.user = -1` at the top of the
`handleExpired` loop, 0d267ec5d787 ComputingQuotaEvaluator.cxx:301-302). -/
abbrev Version.current : Version := .full

/-- The evaluator at 6d11296827de (#16334 without the G follow-up), **historical**. -/
abbrev Version.at6d11 : Version := .pr

/-- The evaluator with the G follow-up: since 77566675517a the same as `Version.current`. -/
abbrev Version.currentWithG : Version := .full

/-! ## updateOffers -/

/-- The slot walk of `updateOffers`. `pend` is `pending` reversed (head = `back()`).
Returns the walked slots, what is still pending (reversed) and `lastValid`. -/
def fillLoop : Nat → Option Nat → List Offer → List Offer → List Offer × List Offer × Option Nat
  | _, lv, [], pend => ([], pend, lv)
  | _, lv, o :: os, [] => (o :: os, [], lv)
  | i, lv, o :: os, p :: ps =>
    if o.valid then
      let r := fillLoop (i + 1) (some i) os (p :: ps)
      (o :: r.1, r.2)
    else
      let r := fillLoop (i + 1) lv os ps
      ({ p with valid := true } :: r.1, r.2)

/-- One step of the coalescing loop: `lastValidOffer.x += stillPending.x`, runtime max. -/
def merge (o p : Offer) : Offer :=
  { o with shm := o.shm + p.shm, ts := o.ts + p.ts, runtime := max o.runtime p.runtime }

def modifyAt {α : Type} (f : α → α) : Nat → List α → List α
  | _, [] => []
  | 0, x :: xs => f x :: xs
  | n + 1, x :: xs => x :: modifyAt f n xs

/-- `updateOffers`: the new slots and the offers dropped on the "losts" path. -/
def updateOffers (slots pending : List Offer) : List Offer × List Offer :=
  let r := fillLoop 0 none slots pending.reverse
  match r.2.1, r.2.2 with
  | [], _ => (r.1, [])
  | rest, none => (r.1, rest)
  | rest, some j => (modifyAt (fun o => rest.reverse.foldl merge o) j r.1, [])

/-! ## selectOffer with `rateLimitedSharedMemoryBoundTask(.., R, 1)` -/

inductive Score | enough | more | unneeded
deriving DecidableEq, Repr

/-- The request lambda of `rateLimitedSharedMemoryBoundTask` (`Unsuitable` is never
returned). `aS`, `aT`: the accumulated offer. -/
def score (R : Int) (o : Offer) (aS aT : Int) : Score :=
  if R ≤ aS ∧ o.ts = 0 then .unneeded
  else if 1 ≤ aT ∧ o.shm = 0 then .unneeded
  else if o.shm = 0 ∧ o.ts = 0 then .unneeded
  else if R ≤ aS + o.shm ∧ 1 ≤ aT + o.ts then .enough
  else .more

/-- The walk of `selectOffer` for the reader. `exp i`: slot i is past its runtime now.
Returns the slots, `enough`, and what was pushed to `mExpiredOffers`. -/
def selLoop (R : Int) (exp : Nat → Bool) : Nat → Int → Int → List Offer →
    List Offer × Bool × List Nat
  | _, _, _, [] => ([], false, [])
  | i, aS, aT, o :: os =>
    if o.valid then
      if decide (0 ≤ o.runtime) && exp i then
        let r := selLoop R exp (i + 1) aS aT os
        (o :: r.1, r.2.1, i :: r.2.2)
      else match score R o aS aT with
        | .enough => ({ o with mine := true } :: os, true, [])
        | .more =>
          let r := selLoop R exp (i + 1) (aS + o.shm) (aT + o.ts) os
          ({ o with mine := true } :: r.1, r.2)
        | .unneeded =>
          let r := selLoop R exp (i + 1) aS aT os
          (o :: r.1, r.2)
    else
      let r := selLoop R exp (i + 1) aS aT os
      (o :: r.1, r.2)

/-! ## The consumers -/

inductive Fld | ts | shm
deriving DecidableEq, Repr

def Fld.get : Fld → Offer → Int
  | .ts, o => o.ts
  | .shm, o => o.shm

def Fld.set : Fld → Offer → Int → Offer
  | .ts, o, x => { o with ts := x }
  | .shm, o, x => { o with shm := x }

/-- `disposeResources` of DataProcessor.cxx (`f = shm`, `b` = bytes sent) and of
`wrapWithTimesliceConsumption` (`f = ts`, `b = 1`): walk every slot with `user == task`,
take `min(b, x)`, stop when `b <= 0`. Returns the slots and the total taken. -/
def cons (f : Fld) : Int → List Offer → List Offer × Int
  | _, [] => ([], 0)
  | b, o :: os =>
    if o.mine then
      let t := min b (f.get o)
      if b - t ≤ 0 then (f.set o (f.get o - t) :: os, t)
      else
        let r := cons f (b - t) os
        (f.set o (f.get o - t) :: r.1, t + r.2)
    else
      let r := cons f b os
      (o :: r.1, r.2)

/-! ## handleExpired and dispose -/

/-- One offer of `mExpiredOffers`: the offer after, timeslices and bytes reported. -/
def expireOne (v : Version) (o : Offer) : Offer × Int × Int :=
  if o.shm < 0 ∧ o.ts < 0 then
    ({ o with valid := false, mine := if v = .full then false else o.mine }, 0, 0)
  else
    ({ o with shm := -1, ts := -1, valid := false, mine := if v = .full then false else o.mine },
     max o.ts 0, max o.shm 0)

def handleExpired (v : Version) : List Nat → List Offer → List Offer × Int × Int
  | [], s => (s, 0, 0)
  | i :: is, s =>
    match s[i]? with
    | none => handleExpired v is s
    | some o =>
      let e := expireOne v o
      let r := handleExpired v is (modifyAt (fun _ => e.1) i s)
      (r.1, e.2.1 + r.2.1, e.2.2 + r.2.2)

/-- The invalidation test of `dispose`. -/
def dropTest (v : Version) (o : Offer) : Bool :=
  match v with
  | .before => decide (o.shm ≤ 0)
  | _ => decide (o.shm ≤ 0) && decide (o.ts ≤ 0)

def dispose (v : Version) : Nat → List Offer → List Offer
  | _, [] => []
  | i, o :: os =>
    if o.mine then
      let o1 := { o with mine := false }
      if i = 0 then o1 :: os
      else if o1.valid then
        if dropTest v o1 then { o1 with valid := false } :: dispose v (i + 1) os
        else o1 :: dispose v (i + 1) os
      else o1 :: dispose v (i + 1) os
    else o :: dispose v (i + 1) os

/-! ## The reader's evaluator as a transition system -/

structure Q where
  slots : List Offer
  recvTs : Int     -- ghost: timeslices received from the driver
  recvShm : Int
  consTs : Int     -- totalConsumedTimeslices (timeslice-offer-number-consumed)
  consShm : Int    -- totalConsumedBytes (shm-offer-bytes-consumed)
  expTs : Int      -- totalExpiredTimeslices (timeslices-expired)
  expShm : Int     -- totalExpiredBytes (arrow-bytes-expired)
  reads : Int      -- computations of the reader = timeframes read (timeslices-started)
  dropTs : Int     -- ghost: in offers dropped by updateOffers ("losts")
  dropShm : Int
deriving DecidableEq, Repr

/-- `n + 1` slots (the C++ has 32). -/
def Q.init (n : Nat) : Q :=
  { slots := slot0 :: List.replicate n unused, recvTs := 0, recvShm := 0, consTs := 0,
    consShm := 0, expTs := 0, expShm := 0, reads := 0, dropTs := 0, dropShm := 0 }

def sumF (f : Fld) : List Offer → Int
  | [] => 0
  | o :: os => f.get o + sumF f os

inductive QEv
  /-- the run loop moves `pendingOffers` into the evaluator -/
  | offers (ps : List Offer)
  /-- the reader's `selectOffer`, with the slots past their runtime; if enough, the
  computation sends `bytes`, then `run_completion` -/
  | select (exp : List Nat) (bytes : Int)
deriving DecidableEq, Repr

def Q.step (v : Version) (R : Int) (q : Q) : QEv → Option Q
  | .offers ps =>
    if ps.all DriverOffer then
      let r := updateOffers q.slots ps
      some { q with slots := r.1, recvTs := q.recvTs + sumF .ts ps,
                    recvShm := q.recvShm + sumF .shm ps,
                    dropTs := q.dropTs + sumF .ts r.2, dropShm := q.dropShm + sumF .shm r.2 }
    else none
  | .select ex b =>
    if 0 ≤ b then
      let r := selLoop R (fun i => ex.contains i) 0 0 0 q.slots
      if r.2.1 then
        let c1 := cons .shm b r.1
        let c2 := cons .ts 1 c1.1
        let h := handleExpired v r.2.2 c2.1
        some { q with slots := dispose v 0 h.1, consShm := q.consShm + c1.2,
                      consTs := q.consTs + min c2.2 1, expTs := q.expTs + h.2.1,
                      expShm := q.expShm + h.2.2, reads := q.reads + 1 }
      else
        let h := handleExpired v r.2.2 r.1
        some { q with slots := h.1, expTs := q.expTs + h.2.1, expShm := q.expShm + h.2.2 }
    else none

def Q.run (v : Version) (R : Int) (q : Q) : List QEv → Option Q
  | [] => some q
  | e :: es => (q.step v R e).bind fun q' => q'.run v R es

inductive QReach (v : Version) (R : Int) (n : Nat) : Q → Prop
  | init : QReach v R n (Q.init n)
  | step {q q'} (e : QEv) : QReach v R n q → q.step v R e = some q' → QReach v R n q'

/-- **The abstraction** used by `DPL.RL.TS.held`: the timeslices in the reader's valid
offers. -/
def heldL (f : Fld) : List Offer → Int
  | [] => 0
  | o :: os => (if o.valid then f.get o else 0) + heldL f os

def Q.held (q : Q) : Int := heldL .ts q.slots

/-- Timeslices received but neither reported (consumed or expired), nor held in a valid
offer, nor dropped by the logged "losts" path: lost without trace. -/
def Q.leak (q : Q) : Int := q.recvTs - q.consTs - q.expTs - q.held - q.dropTs
def Q.leakShm (q : Q) : Int := q.recvShm - q.consShm - q.expShm - heldL .shm q.slots - q.dropShm

end DPL.Quota

/-! ## Conservation -/

namespace DPL.Quota

set_option linter.unusedSimpArgs false

/-- The per-offer invariant of the `full` version. -/
def Good (o : Offer) : Prop :=
  (o.valid = true → 0 ≤ o.ts ∧ 0 ≤ o.shm ∧ (o.runtime < 0 → o.ts = 0 ∧ o.shm = 0)) ∧
  (o.valid = false → o.mine = false ∧ o.ts ≤ 0 ∧ o.shm ≤ 0)

def AllGood (l : List Offer) : Prop := ∀ o ∈ l, Good o

theorem allGood_cons {o : Offer} {l : List Offer} : AllGood (o :: l) ↔ Good o ∧ AllGood l := by
  simp [AllGood]

theorem sumF_append (f : Fld) (a b : List Offer) : sumF f (a ++ b) = sumF f a + sumF f b := by
  induction a with
  | nil => simp [sumF]
  | cons x t ih => simp [sumF, ih]; omega

theorem sumF_reverse (f : Fld) (l : List Offer) : sumF f l.reverse = sumF f l := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [List.reverse_cons, sumF_append, sumF, ih]; omega

theorem driver_iff {p : Offer} : DriverOffer p = true ↔
    (p.mine = false ∧ p.valid = true ∧ p.runtime = 10000 ∧ 0 ≤ p.shm ∧ 0 ≤ p.ts) := by
  rcases p with ⟨shm, ts, rt, m, v⟩
  cases m <;> cases v <;> simp [DriverOffer, and_assoc]

theorem driver_good {p : Offer} (h : DriverOffer p = true) :
    Good { p with valid := true } ∧ p.runtime = 10000 ∧ 0 ≤ p.ts ∧ 0 ≤ p.shm := by
  obtain ⟨_, _, h3, h4, h5⟩ := driver_iff.1 h
  refine ⟨⟨fun _ => ⟨h5, h4, fun hr => by simp at hr; omega⟩, fun h' => by simp at h'⟩, h3, h5, h4⟩

theorem fillLoop_spec (f : Fld) : ∀ (os pend : List Offer) (i : Nat) (lv : Option Nat),
    AllGood os → (∀ p ∈ pend, DriverOffer p = true) →
    AllGood (fillLoop i lv os pend).1 ∧
    heldL f (fillLoop i lv os pend).1 + sumF f (fillLoop i lv os pend).2.1 = heldL f os + sumF f pend ∧
    (∀ p ∈ (fillLoop i lv os pend).2.1, DriverOffer p = true) ∧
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
        have hp' : ∀ q ∈ ps, DriverOffer q = true := fun q hq => hp q (List.mem_cons_of_mem _ hq)
        have hpp := driver_good (hp p List.mem_cons_self)
        obtain ⟨a1, a2, a3, a4⟩ := ih ps (i + 1) lv hg.2 hp'
        refine ⟨allGood_cons.2 ⟨hpp.1, a1⟩, ?_, a3, ?_⟩
        · cases f <;> simp only [heldL, hv', sumF, Fld.get, Bool.false_eq_true, ite_false, ite_true] at a2 ⊢ <;> omega
        · intro hne j hj
          rcases a4 hne j hj with h | ⟨hij, o', ho', hv''⟩
          · exact Or.inl h
          · right
            refine ⟨by omega, o', ?_, hv''⟩
            have : j - i = (j - (i + 1)) + 1 := by omega
            rw [this, List.getElem?_cons_succ]; exact ho'


def contrib (f : Fld) (o : Offer) : Int := if o.valid then f.get o else 0

theorem heldL_cons (f : Fld) (o : Offer) (l : List Offer) : heldL f (o :: l) = contrib f o + heldL f l := rfl

theorem heldL_modifyAt (f : Fld) (g : Offer → Offer) : ∀ (j : Nat) (l : List Offer) (o : Offer),
    l[j]? = some o → heldL f (modifyAt g j l) = heldL f l - contrib f o + contrib f (g o)
  | _, [], o, h => by simp at h
  | 0, x :: xs, o, h => by
    simp at h; subst h; simp only [modifyAt, heldL_cons]; omega
  | j + 1, x :: xs, o, h => by
    simp at h; simp only [modifyAt, heldL_cons]; rw [heldL_modifyAt f g j xs o h]; omega

theorem allGood_modifyAt (g : Offer → Offer) : ∀ (j : Nat) (l : List Offer) (o : Offer),
    AllGood l → l[j]? = some o → Good (g o) → AllGood (modifyAt g j l)
  | _, [], _, _, h, _ => by simp at h
  | 0, x :: xs, o, hl, h, hg => by
    simp at h; subst h; simp only [modifyAt]; exact allGood_cons.2 ⟨hg, (allGood_cons.1 hl).2⟩
  | j + 1, x :: xs, o, hl, h, hg => by
    simp at h; simp only [modifyAt]
    exact allGood_cons.2 ⟨(allGood_cons.1 hl).1, allGood_modifyAt g j xs o (allGood_cons.1 hl).2 h hg⟩

theorem foldl_merge : ∀ (ps : List Offer) (o : Offer),
    (ps.foldl merge o).valid = o.valid ∧ (ps.foldl merge o).mine = o.mine ∧
    (ps.foldl merge o).ts = o.ts + sumF .ts ps ∧ (ps.foldl merge o).shm = o.shm + sumF .shm ps ∧
    o.runtime ≤ (ps.foldl merge o).runtime ∧ (∀ p ∈ ps, p.runtime ≤ (ps.foldl merge o).runtime)
  | [], o => by simp [sumF, Fld.get]
  | p :: ps, o => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := foldl_merge ps (merge o p)
    simp only [List.foldl_cons]
    refine ⟨by simpa [merge] using h1, by simpa [merge] using h2, ?_, ?_, ?_, ?_⟩
    · rw [h3]; simp [merge, sumF, Fld.get]; omega
    · rw [h4]; simp [merge, sumF, Fld.get]; omega
    · exact Int.le_trans (Int.le_max_left o.runtime p.runtime) h5
    · intro q hq
      simp at hq
      rcases hq with rfl | hq
      · exact Int.le_trans (Int.le_max_right o.runtime q.runtime) h5
      · exact h6 q hq

theorem sumF_nonneg (f : Fld) : ∀ (ps : List Offer), (∀ p ∈ ps, DriverOffer p = true) → 0 ≤ sumF f ps
  | [], _ => by simp [sumF]
  | p :: ps, h => by
    have := (driver_good (h p List.mem_cons_self))
    have := sumF_nonneg f ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    cases f <;> simp [sumF, Fld.get] at * <;> omega

theorem updateOffers_spec (slots ps : List Offer) (hg : AllGood slots)
    (hp : ∀ p ∈ ps, DriverOffer p = true) :
    AllGood (updateOffers slots ps).1 ∧
    (∀ f, heldL f (updateOffers slots ps).1 + sumF f (updateOffers slots ps).2 = heldL f slots + sumF f ps) := by
  have hp' : ∀ p ∈ ps.reverse, DriverOffer p = true := fun p h => hp p (List.mem_reverse.1 h)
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
        have := h6 x (by simp); have := (driver_good (hR x (by simp))).2.1; omega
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
        · simp only [contrib, h1, hv, ite_true, Fld.get]; exact h3
        · simp only [contrib, h1, hv, ite_true, Fld.get]; exact h4
      have e0 : sumF f [] = 0 := rfl
      have e3 := sumF_reverse f (x :: xs)
      have e4 := sumF_reverse f ps
      omega

/-! ### selectOffer only sets `user` on valid offers -/

theorem good_mine {o : Offer} (hv : o.valid = true) (h : Good o) : Good { o with mine := true } :=
  ⟨fun _ => h.1 hv, fun h' => by simp [hv] at h'⟩

theorem selLoop_spec (R : Int) (exp : Nat → Bool) : ∀ (l : List Offer) (i : Nat) (aS aT : Int),
    AllGood l → AllGood (selLoop R exp i aS aT l).1 ∧
      ∀ f, heldL f (selLoop R exp i aS aT l).1 = heldL f l
  | [], _, _, _, _ => by simp [selLoop, AllGood, heldL]
  | o :: os, i, aS, aT, hg => by
    rw [allGood_cons] at hg
    unfold selLoop
    by_cases hv : o.valid = true
    · simp only [hv, ite_true]
      split
      · have ih := selLoop_spec R exp os (i + 1) aS aT hg.2
        exact ⟨allGood_cons.2 ⟨hg.1, ih.1⟩, fun f => by simp only [heldL_cons, ih.2 f]⟩
      · split
        · exact ⟨allGood_cons.2 ⟨⟨fun _ => hg.1.1 hv, fun h' => by simp at h'⟩, hg.2⟩,
            fun f => by simp only [heldL_cons, contrib, ite_true, hv]; cases f <;> rfl⟩
        · have ih := selLoop_spec R exp os (i + 1) (aS + o.shm) (aT + o.ts) hg.2
          exact ⟨allGood_cons.2 ⟨⟨fun _ => hg.1.1 hv, fun h' => by simp at h'⟩, ih.1⟩,
            fun f => by simp only [heldL_cons, ih.2 f, contrib, ite_true, hv]; cases f <;> rfl⟩
        · have ih := selLoop_spec R exp os (i + 1) aS aT hg.2
          exact ⟨allGood_cons.2 ⟨hg.1, ih.1⟩, fun f => by simp only [heldL_cons, ih.2 f]⟩
    · have hv' : o.valid = false := by simpa using hv
      simp only [hv', Bool.false_eq_true, ite_false]
      have ih := selLoop_spec R exp os (i + 1) aS aT hg.2
      exact ⟨allGood_cons.2 ⟨hg.1, ih.1⟩, fun f => by simp only [heldL_cons, ih.2 f]⟩

/-! ### The consumers take what they report -/

@[simp] theorem get_mine (f : Fld) (o : Offer) (b : Bool) : f.get { o with mine := b } = f.get o := by
  cases f <;> rfl

theorem get_set (f : Fld) (o : Offer) (x : Int) : f.get (f.set o x) = x := by cases f <;> rfl
theorem valid_set (f : Fld) (o : Offer) (x : Int) : (f.set o x).valid = o.valid := by cases f <;> rfl
theorem mine_set (f : Fld) (o : Offer) (x : Int) : (f.set o x).mine = o.mine := by cases f <;> rfl
theorem get_set_other {f g : Fld} (h : g ≠ f) (o : Offer) (x : Int) : g.get (f.set o x) = g.get o := by
  cases f <;> cases g <;> first | rfl | exact absurd rfl h

theorem good_set (f : Fld) {o : Offer} (h : Good o) (hv : o.valid = true) {x : Int} (hx : 0 ≤ x)
    (hz : o.runtime < 0 → x = 0) : Good (f.set o x) := by
  have := h.1 hv
  cases f <;> simp only [Fld.set, Good] <;>
    exact ⟨fun _ => ⟨by omega, by omega, fun hr => by have := hz hr; have := this; omega⟩,
           fun h' => by simp [hv] at h'⟩

theorem cons_spec (f : Fld) : ∀ (l : List Offer) (b : Int), 0 ≤ b → AllGood l →
    AllGood (cons f b l).1 ∧ heldL f (cons f b l).1 = heldL f l - (cons f b l).2 ∧
    (∀ g, g ≠ f → heldL g (cons f b l).1 = heldL g l) ∧ 0 ≤ (cons f b l).2 ∧ (cons f b l).2 ≤ b
  | [], b, hb, _ => by simp [cons, AllGood, heldL]; omega
  | o :: os, b, hb, hg => by
    rw [allGood_cons] at hg
    unfold cons
    by_cases hm : o.mine = true
    · have hv : o.valid = true := by
        cases hvo : o.valid
        · have := (hg.1.2 hvo).1; simp [this] at hm
        · rfl
      have hnn := hg.1.1 hv
      have hx : 0 ≤ f.get o := by cases f <;> simp [Fld.get] <;> omega
      have hrz : o.runtime < 0 → f.get o = 0 := fun hr => by
        have := hnn.2.2 hr; cases f <;> simp [Fld.get] <;> omega
      have hmin : min b (f.get o) ≤ b ∧ min b (f.get o) ≤ f.get o ∧ 0 ≤ min b (f.get o) := by
        refine ⟨Int.min_le_left _ _, Int.min_le_right _ _, ?_⟩
        rcases Int.le_total b (f.get o) with h | h
        · rw [Int.min_eq_left h]; exact hb
        · rw [Int.min_eq_right h]; exact hx
      have hgs : Good (f.set o (f.get o - min b (f.get o))) :=
        good_set f hg.1 hv (by omega) (fun hr => by have := hrz hr; omega)
      simp only [hm, ite_true]
      split
      · refine ⟨allGood_cons.2 ⟨hgs, hg.2⟩, ?_, fun g hgf => ?_, hmin.2.2, hmin.1⟩
        · simp only [heldL_cons, contrib, valid_set, hv, ite_true, get_set]; omega
        · simp only [heldL_cons, contrib, valid_set, hv, ite_true, get_set_other hgf]
      · have ih := cons_spec f os (b - min b (f.get o)) (by omega) hg.2
        refine ⟨allGood_cons.2 ⟨hgs, ih.1⟩, ?_, fun g hgf => ?_, by omega, by omega⟩
        · simp only [heldL_cons, contrib, valid_set, hv, ite_true, get_set, ih.2.1]; omega
        · simp only [heldL_cons, contrib, valid_set, hv, ite_true, get_set_other hgf, ih.2.2.1 g hgf]
    · have hm' : o.mine = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ite_false]
      have ih := cons_spec f os b hb hg.2
      refine ⟨allGood_cons.2 ⟨hg.1, ih.1⟩, ?_, fun g hgf => ?_, ih.2.2.2.1, ih.2.2.2.2⟩
      · simp only [heldL_cons, ih.2.1]; omega
      · simp only [heldL_cons, ih.2.2.1 g hgf]

/-! ### handleExpired (full) reports what it takes -/

theorem expireOne_full {o : Offer} (h : Good o) :
    Good (expireOne .full o).1 ∧ contrib .ts o = (expireOne .full o).2.1 + contrib .ts (expireOne .full o).1 ∧
    contrib .shm o = (expireOne .full o).2.2 + contrib .shm (expireOne .full o).1 ∧
    (expireOne .full o).1.valid = false := by
  unfold expireOne
  cases hv : o.valid
  · have := h.2 hv
    split <;> simp [Good, contrib, hv, Fld.get] <;> omega
  · have := h.1 hv
    have hn : ¬ (o.shm < 0 ∧ o.ts < 0) := by omega
    simp only [hn, ite_false]
    simp [Good, contrib, hv, Fld.get]
    omega

theorem handleExpired_full : ∀ (is : List Nat) (s : List Offer), AllGood s →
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

/-! ### dispose after #16334 drops nothing -/

/-- Valid offers hold non-negative resources (true in every version). -/
def NN (l : List Offer) : Prop := ∀ o ∈ l, o.valid = true → 0 ≤ o.ts ∧ 0 ≤ o.shm

theorem dispose_keeps (v : Version) (hv : v ≠ .before) : ∀ (l : List Offer) (i : Nat), NN l →
    ∀ f, heldL f (dispose v i l) = heldL f l
  | [], _, _, _ => rfl
  | o :: os, i, h, f => by
    have hos : NN os := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have ih := dispose_keeps v hv os (i + 1) hos f
    unfold dispose
    by_cases hm : o.mine = true
    · simp only [hm, ite_true]
      split
      · simp [heldL_cons, contrib, get_mine]
      · split
        · rename_i hvo
          split
          · rename_i hd
            have := h o List.mem_cons_self hvo
            have hd' : o.shm ≤ 0 ∧ o.ts ≤ 0 := by
              cases v <;> simp [dropTest] at hd hv ⊢ <;> omega
            simp only [heldL_cons, contrib, ih]
            cases f <;> simp [Fld.get, hvo] <;> omega
          · simp [heldL_cons, contrib, ih, get_mine]
        · simp [heldL_cons, contrib, ih, get_mine]
    · have hm' : o.mine = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ite_false, heldL_cons, ih]

theorem dispose_good (v : Version) (hv : v ≠ .before) : ∀ (l : List Offer) (i : Nat), AllGood l →
    AllGood (dispose v i l)
  | [], _, h => h
  | o :: os, i, h => by
    rw [allGood_cons] at h
    have ih := dispose_good v hv os (i + 1) h.2
    have hg := h.1
    unfold dispose
    by_cases hm : o.mine = true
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
    · have hm' : o.mine = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ite_false]
      exact allGood_cons.2 ⟨hg, ih⟩


theorem allGood_nn {l : List Offer} (h : AllGood l) : NN l := fun o ho hv =>
  ⟨(( h o ho).1 hv).1, ((h o ho).1 hv).2.1⟩

theorem heldL_replicate (f : Fld) : ∀ n : Nat, heldL f (List.replicate n unused) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, heldL_cons, heldL_replicate f n]; rfl

/-! ### The reader's evaluator conserves timeslices and bytes (full version) -/

/-- The invariant of the `full` version: every slot `Good`, nothing leaked. -/
def QInv (q : Q) : Prop := AllGood q.slots ∧ q.leak = 0 ∧ q.leakShm = 0

theorem qinv_init (n : Nat) : QInv (Q.init n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    simp only [Q.init, List.mem_cons, List.mem_replicate] at ho
    rcases ho with rfl | ⟨_, rfl⟩
    · exact ⟨fun _ => ⟨by decide, by decide, fun _ => ⟨rfl, rfl⟩⟩, fun h => by simp [slot0] at h⟩
    · exact ⟨fun h => by simp [unused] at h, fun _ => ⟨rfl, by decide, by decide⟩⟩
  · simp [Q.leak, Q.held, Q.init, heldL_cons, contrib, slot0, heldL_replicate, Fld.get]
  · simp [Q.leakShm, Q.init, heldL_cons, contrib, slot0, heldL_replicate, Fld.get]

theorem qinv_step (R : Int) {q q' : Q} {e : QEv} (h : QInv q) (hs : q.step .full R e = some q') :
    QInv q' := by
  obtain ⟨hg, hl, hls⟩ := h
  cases e with
  | offers ps =>
    simp only [Q.step] at hs
    split at hs
    · rename_i hall
      simp only [Option.some.injEq] at hs; subst hs
      have hp : ∀ p ∈ ps, DriverOffer p = true := fun p hp => List.all_eq_true.1 hall p hp
      obtain ⟨g, hf⟩ := updateOffers_spec q.slots ps hg hp
      have := hf .ts; have := hf .shm
      refine ⟨g, ?_, ?_⟩ <;> simp only [Q.leak, Q.leakShm, Q.held] at * <;> omega
    · simp at hs
  | select ex b =>
    simp only [Q.step] at hs
    split at hs
    · rename_i hb
      have hsel := selLoop_spec R (fun i => ex.contains i) q.slots 0 0 0 hg
      generalize selLoop R (fun i => ex.contains i) 0 0 0 q.slots = r at hs hsel
      obtain ⟨sl, en, pushed⟩ := r
      simp only at hs hsel
      cases en
      · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hs; subst hs
        have hh := handleExpired_full pushed sl hsel.1
        have := hsel.2 .ts; have := hsel.2 .shm
        refine ⟨hh.1, ?_, ?_⟩ <;> simp only [Q.leak, Q.leakShm, Q.held] at * <;> omega
      · simp only [ite_true, Option.some.injEq] at hs; subst hs
        have c1 := cons_spec .shm sl b hb hsel.1
        have c2 := cons_spec .ts (cons .shm b sl).1 1 (by decide) c1.1
        have hh := handleExpired_full pushed _ c2.1
        have hd := dispose_keeps .full (by decide) _ 0 (allGood_nn hh.1)
        have hdg := dispose_good .full (by decide) _ 0 hh.1
        have e1 := hsel.2 .ts; have e2 := hsel.2 .shm
        have e3 := c1.2.2.1 .ts (by decide)
        have e4 := c2.2.2.1 .shm (by decide)
        have e5 := hd .ts; have e6 := hd .shm
        have e7 : min (cons .ts 1 (cons .shm b sl).1).2 1 = (cons .ts 1 (cons .shm b sl).1).2 :=
          Int.min_eq_left c2.2.2.2.2
        refine ⟨hdg, ?_, ?_⟩
        · simp only [Q.leak, Q.held, e7] at *; omega
        · simp only [Q.leakShm] at *; omega
    · simp at hs

theorem qreach_inv {R : Int} {n : Nat} {q : Q} (h : QReach .full R n q) : QInv q := by
  induction h with
  | init => exact qinv_init n
  | step e _ hs ih => exact qinv_step R ih hs

/-- **Conservation (full version).** Every timeslice the reader received is reported
consumed (`timeslice-offer-number-consumed`), reported expired (`timeslices-expired`),
still held in a valid offer, or was dropped on updateOffers' logged "losts" path; the
same for shared memory (`shm-offer-bytes-consumed`, `arrow-bytes-expired`). -/
theorem full_conserves {R : Int} {n : Nat} {q : Q} (h : QReach .full R n q) :
    q.recvTs = q.consTs + q.expTs + q.held + q.dropTs ∧
    q.recvShm = q.consShm + q.expShm + heldL .shm q.slots + q.dropShm := by
  have := (qreach_inv h).2
  simp only [Q.leak, Q.leakShm] at this; omega

/-! ### Fairness: expiry reports everything that is held

The offers the driver sends have `runtime = 10000`; once 10 s passed since the newest one
arrived and the reader's run loop calls `selectOffer` (the loop is woken by the timer
`selectOffer` arms for the next expiry), every valid offer except slot 0 is past its
runtime. -/

theorem score_empty (R aS aT : Int) (o : Offer) (h0 : o.ts = 0) (h1 : o.shm = 0) :
    score R o aS aT = .unneeded := by
  unfold score; simp [h0, h1]

/-- With every slot past its runtime, `selectOffer` selects nothing and pushes every valid
offer with `runtime >= 0`. -/
theorem selLoop_all (R : Int) (exp : Nat → Bool) : ∀ (l : List Offer) (i : Nat) (aS aT : Int),
    AllGood l → (∀ k, k < l.length → exp (i + k) = true) →
    (selLoop R exp i aS aT l).1 = l ∧ (selLoop R exp i aS aT l).2.1 = false ∧
    ∀ k o, l[k]? = some o → o.valid = true → 0 ≤ o.runtime → i + k ∈ (selLoop R exp i aS aT l).2.2
  | [], _, _, _, _, _ => by simp [selLoop]
  | o :: os, i, aS, aT, hg, he => by
    rw [allGood_cons] at hg
    have he' : ∀ k, k < os.length → exp (i + 1 + k) = true := fun k hk => by
      have := he (k + 1) (by simp; omega); rwa [show i + (k + 1) = i + 1 + k by omega] at this
    have ih := selLoop_all R exp os (i + 1) aS aT hg.2 he'
    unfold selLoop
    by_cases hv : o.valid = true
    · simp only [hv, ite_true]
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
        simp only [hx, Bool.false_eq_true, ite_false, score_empty R aS aT o hz.1 hz.2]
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

theorem getElem?_modifyAt {α : Type} (g : α → α) : ∀ (j k : Nat) (l : List α),
    (modifyAt g j l)[k]? = if k = j then (l[k]?).map g else l[k]?
  | _, _, [] => by simp [modifyAt]
  | 0, 0, x :: xs => by simp [modifyAt]
  | 0, k + 1, x :: xs => by simp [modifyAt]
  | j + 1, 0, x :: xs => by simp [modifyAt]
  | j + 1, k + 1, x :: xs => by
    simp only [modifyAt, List.getElem?_cons_succ]; rw [getElem?_modifyAt g j k xs]; simp

theorem expireOne_full_idem (o : Offer) : expireOne .full (expireOne .full o).1 = ((expireOne .full o).1, 0, 0) := by
  unfold expireOne
  by_cases h : o.shm < 0 ∧ o.ts < 0
  · simp [h]
  · simp [h]

/-- After `handleExpired` (full), every pushed slot is invalid, the others unchanged. -/
theorem handleExpired_slots : ∀ (is : List Nat) (s : List Offer) (k : Nat),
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

theorem heldL_zero (f : Fld) : ∀ (l : List Offer),
    (∀ (k : Nat) (o : Offer), l[k]? = some o → contrib f o = 0) → heldL f l = 0
  | [], _ => rfl
  | o :: os, h => by
    rw [heldL_cons, h 0 o rfl, heldL_zero f os (fun k o' hk => h (k + 1) o' (by simpa using hk))]; rfl

/-- **Drain (full version).** In any reachable state, one `selectOffer` with every offer
past its runtime (10 s without new offers, run loop running) selects nothing, and
afterwards the reader holds no timeslice and no byte: everything received is reported
consumed or expired (or was dropped on the logged "losts" path). -/
theorem full_drain {R : Int} {n : Nat} {q : Q} (h : QReach .full R n q) :
    ∃ q', q.step .full R (.select (List.range q.slots.length) 0) = some q' ∧
      q'.held = 0 ∧ heldL .shm q'.slots = 0 ∧
      q'.recvTs = q'.consTs + q'.expTs + q'.dropTs ∧
      q'.recvShm = q'.consShm + q'.expShm + q'.dropShm := by
  have hi := qreach_inv h
  have hsel := selLoop_all R (fun i => (List.range q.slots.length).contains i) q.slots 0 0 0 hi.1
    (fun k hk => by simp [hk])
  have hs : ∃ q', q.step .full R (.select (List.range q.slots.length) 0) = some q' := by
    simp only [Q.step, show (0 : Int) ≤ 0 from Int.le_refl 0, ite_true]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ := hs
  have hr : QReach .full R n q' := QReach.step _ h hq'
  have hc := full_conserves hr
  have hzero : ∀ f, heldL f q'.slots = 0 := by
    intro f
    simp only [Q.step, show (0 : Int) ≤ 0 from Int.le_refl 0, ite_true] at hq'
    generalize hsl : selLoop R (fun i => (List.range q.slots.length).contains i) 0 0 0 q.slots = r at hq' hsel
    obtain ⟨sl, en, pushed⟩ := r
    simp only at hsel hq'
    obtain ⟨h1, h2, h3⟩ := hsel
    subst h1 h2
    simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hq'
    subst hq'
    apply heldL_zero
    intro k o hk
    rw [handleExpired_slots] at hk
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
        have hr : ¬ 0 ≤ o.runtime := fun hr => hnk (by simpa using h3 k o hk hv hr)
        have := (hg.1 hv).2.2 (by omega)
        cases f <;> simp [Fld.get, this]
      · rfl
  refine ⟨q', hq', hzero .ts, hzero .shm, ?_, ?_⟩
  · have := hc.1; simp only [Q.held, hzero .ts] at this; omega
  · have := hc.2; rw [hzero .shm] at this; omega

/-! ### The policy accepts a leftover timeslice without shared memory -/

/-- An offer with no shared memory left and `k > 0` timeslices, as #16334 keeps it valid:
the reader's request takes it (`More`) when nothing is accumulated yet, and it completes
(`Enough`) an accumulated ≥ R bytes without timeslices. So the leftover is used by the
next computation that has ≥ R bytes, wherever it sits; it waits for expiry only if no
shared memory arrives for 10 s. -/
theorem leftover_selectable (R : Int) (o : Offer) (hR : 0 < R) (hs : o.shm = 0) (hk : 0 < o.ts) :
    score R o 0 0 = .more ∧ (∀ aS, R ≤ aS → score R o aS 0 = .enough) := by
  refine ⟨?_, fun aS ha => ?_⟩
  · unfold score
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · unfold score
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
end DPL.Quota
