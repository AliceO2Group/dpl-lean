import DplLean.RateFindings
import DplLean.QuotaClaim
import DplLean.RateStart

/-!
# What the AOD reader's shared-memory rate limit promises (O2 dev 10e621402a6d)

`RateLimit` models the driver's `offerResources` exactly, and `TS` / `RS` the timeslice
resource as a system; for shared memory only single calls were modelled (`after_gate`,
`gate_bytes`, `RateFindings.shm_overshoot`). This module is the shared-memory resource as a
system on O2 dev **10e621402a6d**, without a thread pool (one stream), and states what the
limit bounds: the Arrow bytes created and not yet destroyed, plus the offers the reader
holds or that are on their way to it.

## What the C++ does (10e621402a6d)

* The driver (`ArrowSupport::arrowBackendSpec`, ArrowSupport.cxx:515-519) calls
  `offerResources` (:130-243, `RL.offerResources .after`) with `maxAvailable =
  --aod-memory-rate-limit / 1e6` MB (default `readers * 2000`), offers of 50..100 MB,
  `metricOfferScaleFactor = 1e6`, and the sums over all devices: offerConsumed =
  Σ `shm-offer-bytes-consumed`, offerExpired = Σ `arrow-bytes-expired`, acquired =
  Σ `arrow-bytes-created`, disposed = Σ `arrow-bytes-destroyed`.
* `arrow-bytes-created`: every device that sends Arrow tables, `Set` to its
  `ArrowContext::bytesSent()` after each `doSend` (DataProcessor.cxx:121, :152). Not only
  the reader: spawners, index builders and tasks producing tables count too (`other`).
* `shm-offer-bytes-consumed`: the consumer queued by `doSend` (DataProcessor.cxx:129-150)
  takes `min(bytesSent, offer.sharedMemory)` from each offer of the task, until the bytes
  sent are covered; `run_completion` runs it and publishes the total
  (DataProcessingDevice.cxx:285-295, :308). So a read of `D` bytes charges
  `c = min(D, owned)`, where `owned` is the shared memory of the offers the select claimed.
* The select (`rateLimitedSharedMemoryBoundTask(.., 100000000, 1)`, ResourcePolicy.cxx:23,
  ResourcePolicyHelpers.cxx:43) is `Enough` once the claimed offers reach `R` = 100 MB
  and one timeslice; with #16394 (`QuotaClaim.Var.current`) exactly the offers walked up to
  `Enough` are claimed, so `R ≤ owned`. An offer of `N` MB is `N * 1e6` bytes in the
  evaluator (WSDriverClient.cxx:116).
* `arrow-bytes-destroyed`: every device, for each Arrow input it does not forward
  (ArrowSupport.cxx:520-558, `postDispatching`).
* `arrow-bytes-expired`: what is left in an offer when it expires (`handleExpired`).

## The model

`SM`: the driver's `ResourceState`, the offers in transit (MB), the bytes the reader holds
in valid offers, and the true sums (`rc` reader created, `oc` other devices created, `de`
destroyed, `cons` consumed, `ex` expired). `deliver a k x d` is the driver processing
metrics and calling `offerResources` with *any* non-negative values not ahead of the truth
(as `RS`: any staleness, any order). `read D c` is a reader computation that sends `D` bytes
and is charged `c`: it needs `R` bytes held (the select's `Enough`), `0 ≤ c ≤ min(D, held)`
and, with `Par.claimR`, `min(D, R) ≤ c` (the claim of #16394). Timeslices are left out:
they only disable reads, so every bound here holds whatever the timeslice limit is.

Notation (bytes; `s` = `metricOfferScaleFactor`, `L` = `maxAvailable` in MB):
* `inUse = rc + oc - de` (Arrow bytes created and not destroyed),
* `Q = inUse + held + s·transit` (`SM.Q`),
* `E = rc + oc - cons` (bytes created beyond what offers covered, `SM.E`),
* `aL` = `a - k` of the last callback that sent an offer: the driver's view of `E` then,
* `g = eL - aL`: the excess the driver had not seen at its last offer (`eL` = `E` then).

## Results

* `rs_acct`: `s·offered = cons + ex + held + s·transit`.
* **`shm_bound`**: in every reachable state, for every staleness,
  `Q < s·(L + 1) + (E - aL)`; so `inUse < s·(L+1) + (E - aL)` (`shm_inUse_bound`).
  `E - aL = g + (E - eL)`: what the driver had not seen when it last offered, plus every
  byte created beyond its charge since. This holds with the reads split into a send and a
  later charge (`Par.split`, the pool's interleaving: part 4).
* **`shm_bound_D`** (no pool, `claimR`, every DF `≤ Dmax`, `R ≤ Dmax`):
  `R·Q < Dmax·(s·(L+1) + g) + R·(oc - oL)`, i.e. with no other Arrow producer
  `inUse ≤ Q < (Dmax / R)·(s·(L+1) + g)`; for `Dmax ≤ R` simply `Q < s·(L+1) + g`
  (`shm_bound_small`).
* So the limit is **not** "L plus one DF": a read is charged at most what it claimed, and
  the claim is `R` = 100 MB whatever the DF size, so each offer outstanding at the last
  offer can carry one DF. `overshoot` (decide): `L` = 200 MB, DFs of 350 MB, every metric
  fresh at every callback (`g = 0`): 700 MB in use, above `L + D` = 550 MB and below the
  bound `(350/100)·201 MB` = 703.5 MB. `agree_overshoot`: `QuotaClaim`'s evaluator
  (#16394, one stream) charges the same 100 MB per DF on that trace.

## Parameters and what is open

* `g` (metric delay). Without a pool the reader updates `arrow-bytes-created` in `doSend`
  and `shm-offer-bytes-consumed` in `run_completion` of the same dispatch, before the next
  `flushMetrics` (CommonServices.cxx:909); if the driver gets both from one flush, `aL` is
  a past value of `E` and `g` is the excess of the reads it had not yet processed:
  `g ≤ k·max(0, Dmax - R)` + other producers' bytes, for `k` reads of metric delay. The
  pairing is an assumption about the websocket chunks, not proved; the bound holds with `g`
  as it is in any case.
* Open obligation (refinement): that `QuotaClaim.S` with one stream refines `read`'s
  guard, i.e. a select + `complete u D` charges `c` with `min(D, R) ≤ c ≤ min(D, held)`.
  `0 ≤ c ≤ D` and `c ≤ held` are `QuotaClaim.cons_spec`; `R ≤ owned` (the walk claims up to
  `Enough`, an `offers` step in between may only merge into a claimed slot) is checked on
  `agree_overshoot` only. `shm_bound` does not need it; `shm_bound_D` does.
* Not modelled: `updateOffers`' "losts" path (drops only lower `Q`), the reader's quit,
  several readers, the truncation of `/ 1e6` other than through `gate_bytes` (it is in
  `s·(L+1)`). Physical memory is not the metric: `inUse` counts a message from its `doSend`
  to the `postDispatching` of its last non-forwarding consumer; the reader's own buffers
  (file reading, decompression, table building before `doSend`) are not in it.
* With the timeslice limit `TL` the reads since the last offer are also at most the
  timeslices held and in transit (`RS.pr_safe`); combining the two systems is not done.

## Part 4: a thread pool

With `DPL_THREADPOOL_SIZE > 0` the select runs on the loop, the dispatch (and `doSend`) on
a pool thread, and the charge in `run_completion`, while the loop keeps processing offers
and metrics (and other streams select). `Par.split` adds `send D` and `consume c` as
separate steps in any interleaving with `deliver`/`recv`: `shm_bound` holds unchanged
(both change `Q` and `E` by the same amount), so the pool does not break the accounting;
a send seen before its charge only makes the driver more conservative (`aL` larger).
What it changes is the count of reads that can be in flight on claims made before the
driver saw them (each free stream claims `R`): the per-DF form `shm_bound_D` is stated
without a pool only; the pool's version (claims in flight as a parameter) is the next
step.
-/

namespace DPL.RSM
open DPL.RL

/-- What `RL.offerResources` needs of the spec (true of `RL.shmSpec L` for `L ≥ 0`). -/
structure SpecOk (sp : ResourceSpec) : Prop where
  scale_pos : 0 < sp.scale
  quanta : sp.minQuantum ≤ sp.maxQuantum
  min_nn : 0 ≤ sp.minQuantum
  max_nn : 0 ≤ sp.maxAvailable

theorem shmSpec_ok {L : Int} (hL : 0 ≤ L) : SpecOk (shmSpec L) :=
  ⟨by simp [shmSpec], by simp [shmSpec], by simp [shmSpec], hL⟩

/-- `R`: the reader's request (100000000 bytes, ResourcePolicy.cxx:23); `Dmax`: the largest
DF the run sends; `claimR`: a read is charged at least `min(D, R)` (#16394's claim);
`split`: sends and charges are separate steps (part 4, a pool). -/
structure Par where
  R : Int
  Dmax : Int
  claimR : Bool
  split : Bool
deriving DecidableEq, Repr

structure SM where
  rs : ResourceState
  transit : List Int  -- "/shm-offer N" (MB) queued by the driver
  held : Int          -- bytes in the reader's valid offers
  rc : Int            -- the reader's arrow-bytes-created (truth)
  oc : Int            -- other devices' arrow-bytes-created (truth)
  de : Int            -- Σ arrow-bytes-destroyed (truth)
  cons : Int          -- the reader's shm-offer-bytes-consumed (truth)
  ex : Int            -- the reader's arrow-bytes-expired (truth)
  -- ghosts, set by the last callback that sent an offer
  qL : Int            -- `Q` after it
  eL : Int            -- `E` then
  aL : Int            -- the driver's view of `E` then (created - consumed it was given)
  cL : Int            -- `cons` then
  oL : Int            -- `oc` then
deriving DecidableEq, Repr

def SM.init (sp : ResourceSpec) : SM :=
  { rs := { available := sp.maxAvailable, offered := 0, lastDeviceOffered := 0 },
    transit := [], held := 0, rc := 0, oc := 0, de := 0, cons := 0, ex := 0,
    qL := 0, eL := 0, aL := 0, cL := 0, oL := 0 }

def SM.inUse (s : SM) : Int := s.rc + s.oc - s.de
def SM.Q (sp : ResourceSpec) (s : SM) : Int := s.inUse + s.held + sp.scale * sumL s.transit
def SM.E (s : SM) : Int := s.rc + s.oc - s.cons

/-- The driver's callback with the sums `a` (created), `k` (consumed), `x` (expired),
`d` (destroyed); reader, dummy sink and one other device (`RL.tsDevs`). -/
def SM.callback (sp : ResourceSpec) (a k x d : Int) (s : SM) : SM :=
  let r := offerResources .after sp tsDevs s.rs ⟨k, x, a, d⟩
  if r.2 = [] then { s with rs := r.1 }
  else
    let s' : SM := { s with rs := r.1, transit := s.transit ++ r.2.map Prod.snd }
    { s' with qL := s'.Q sp, eL := s.E, aL := a - k, cL := s.cons, oL := s.oc }

inductive Ev
  | deliver (a k x d : Int) -- the driver gets metric values, not ahead of the truth
  | recv                    -- the reader moves the oldest offer into its evaluator
  | read (D c : Int)        -- a reader computation: sends `D` bytes, is charged `c`
  | expire (x : Int)        -- `x` bytes of the reader's offers expire
  | destroy (b : Int)       -- a consumer's postDispatching returns `b` bytes
  | other (b : Int)         -- another device sends `b` bytes of Arrow tables
  | send (D : Int)          -- part 4: a pool dispatch's doSend
  | consume (c : Int)       -- part 4: its run_completion charges `c`
deriving DecidableEq, Repr

def SM.step (sp : ResourceSpec) (p : Par) (s : SM) : Ev → Option SM
  | .deliver a k x d =>
    if 0 ≤ k ∧ 0 ≤ x ∧ a ≤ s.rc + s.oc ∧ k ≤ s.cons ∧ x ≤ s.ex ∧ d ≤ s.de then
      some (s.callback sp a k x d)
    else none
  | .recv => match s.transit with
    | [] => none
    | q :: t => some { s with transit := t, held := s.held + sp.scale * q }
  | .read D c =>
    if p.R ≤ s.held ∧ 0 ≤ c ∧ c ≤ D ∧ c ≤ s.held ∧ D ≤ p.Dmax ∧
        (p.claimR = true → min D p.R ≤ c) then
      some { s with rc := s.rc + D, cons := s.cons + c, held := s.held - c }
    else none
  | .expire x => if 0 ≤ x ∧ x ≤ s.held then
      some { s with held := s.held - x, ex := s.ex + x } else none
  | .destroy b => if 0 ≤ b ∧ s.de + b ≤ s.rc + s.oc then
      some { s with de := s.de + b } else none
  | .other b => if 0 ≤ b then some { s with oc := s.oc + b } else none
  | .send D => if p.split = true ∧ 0 ≤ D then some { s with rc := s.rc + D } else none
  | .consume c => if p.split = true ∧ 0 ≤ c ∧ c ≤ s.held then
      some { s with cons := s.cons + c, held := s.held - c } else none

def SM.run (sp : ResourceSpec) (p : Par) (s : SM) : List Ev → Option SM
  | [] => some s
  | e :: es => (s.step sp p e).bind fun s' => s'.run sp p es

inductive Reach (sp : ResourceSpec) (p : Par) : SM → Prop
  | init : Reach sp p (SM.init sp)
  | step {s s'} (e : Ev) : Reach sp p s → s.step sp p e = some s' → Reach sp p s'

/-! ## The invariant -/

structure Inv (sp : ResourceSpec) (s : SM) : Prop where
  acct : sp.scale * s.rs.offered = s.cons + s.ex + s.held + sp.scale * sumL s.transit
  tpos : ∀ q ∈ s.transit, 0 ≤ q
  held_nn : 0 ≤ s.held
  de_le : s.de ≤ s.rc + s.oc
  i1 : s.Q sp ≤ s.qL + (s.E - s.eL)
  i2 : s.qL < sp.scale * (sp.maxAvailable + 1) + s.eL - s.aL

theorem inv_init {sp : ResourceSpec} (ok : SpecOk sp) : Inv sp (SM.init sp) := by
  have hs := ok.scale_pos; have hm := ok.max_nn
  have := Int.mul_pos hs (show 0 < sp.maxAvailable + 1 by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [SM.init, SM.Q, SM.E, SM.inUse, sumL] <;> omega

theorem sumL_offers_nn {sp : ResourceSpec} (ok : SpecOk sp) (st : ResourceState) (m : Snap) :
    ∀ q ∈ (offerResources .after sp tsDevs st m).2.map Prod.snd, 0 ≤ q := by
  intro q hq
  simp only [List.mem_map] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  have := (offers_eligible_quantum .after sp tsDevs st m ok.quanta x hx).2.1
  have := ok.min_nn; omega

theorem callback_inv {sp : ResourceSpec} (ok : SpecOk sp) {s : SM} {a k x d : Int}
    (h : Inv sp s) (hk : 0 ≤ k) (hx : 0 ≤ x) (_hk' : k ≤ s.cons) (hx' : x ≤ s.ex)
    (hd : d ≤ s.de) : Inv sp (s.callback sp a k x d) := by
  have hacc := offered_accounting .after sp tsDevs s.rs ⟨k, x, a, d⟩ ok.quanta
  have hpos := sumL_offers_nn ok s.rs ⟨k, x, a, d⟩
  have hacct := h.acct
  have hm : sumL ((offerResources .after sp tsDevs s.rs ⟨k, x, a, d⟩).2.map Prod.snd) =
      sumQ (offerResources .after sp tsDevs s.rs ⟨k, x, a, d⟩).2 := sumL_map _
  unfold SM.callback; dsimp only
  split
  · rename_i he
    rw [he] at hacc; simp only [sumQ, Int.add_zero] at hacc
    exact ⟨by simp only; rw [hacc]; exact hacct, h.tpos, h.held_nn, h.de_le, h.i1, h.i2⟩
  · rename_i hne
    have hg := gate_bytes sp _ ⟨k, x, a, d⟩ ok.scale_pos (by simp only; omega)
      (after_gate sp tsDevs s.rs ⟨k, x, a, d⟩ ok.quanta hne)
    simp only at hg
    generalize hO : (offerResources .after sp tsDevs s.rs ⟨k, x, a, d⟩) = r at hacc hpos hm hg
    have hacct' : sp.scale * r.1.offered =
        s.cons + s.ex + s.held + sp.scale * sumL (s.transit ++ r.2.map Prod.snd) := by
      rw [sumL_append, hm, Int.mul_add, hacc, Int.mul_add]; omega
    refine ⟨hacct', ?_, h.held_nn, h.de_le, ?_, ?_⟩
    · intro q hq; simp only [List.mem_append] at hq
      rcases hq with hq | hq
      · exact h.tpos q hq
      · exact hpos q hq
    · simp only [SM.E, SM.Q, SM.inUse]; omega
    · simp only [SM.E, SM.Q, SM.inUse]
      rw [hacct'] at hg
      omega

theorem inv_step {sp : ResourceSpec} {p : Par} (ok : SpecOk sp) {s s' : SM} {e : Ev}
    (h : Inv sp s) (hs : s.step sp p e = some s') : Inv sp s' := by
  have hacct := h.acct; have hi1 := h.i1; have hi2 := h.i2
  have hh := h.held_nn; have hde := h.de_le
  simp only [SM.Q, SM.E, SM.inUse] at hi1
  cases e with
  | deliver a k x d =>
    simp only [SM.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact callback_inv ok h hc.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
    · exact absurd hs (by simp)
  | recv =>
    simp only [SM.step] at hs; split at hs
    · exact absurd hs (by simp)
    · rename_i q t ht; simp only [Option.some.injEq] at hs; subst hs
      have hq := h.tpos q (by simp [ht])
      rw [ht] at hacct hi1; simp only [sumL, Int.mul_add] at hacct hi1
      refine ⟨by simp only; omega, fun y hy => h.tpos y (by simp [ht, hy]),
        by simp only; have := Int.mul_nonneg (Int.le_of_lt ok.scale_pos) hq; omega,
        h.de_le, by simp only [SM.Q, SM.E, SM.inUse]; omega, hi2⟩
  | read D c =>
    simp only [SM.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      obtain ⟨_, h0, hcD, hch, _⟩ := hc
      exact ⟨by simp only; omega, h.tpos, by simp only; omega, by simp only; omega,
        by simp only [SM.Q, SM.E, SM.inUse]; omega, hi2⟩
    · exact absurd hs (by simp)
  | expire x =>
    simp only [SM.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨by simp only; omega, h.tpos, by simp only; omega, h.de_le,
        by simp only [SM.Q, SM.E, SM.inUse]; omega, hi2⟩
    · exact absurd hs (by simp)
  | destroy b =>
    simp only [SM.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨hacct, h.tpos, hh, by simp only; omega,
        by simp only [SM.Q, SM.E, SM.inUse]; omega, hi2⟩
    · exact absurd hs (by simp)
  | other b =>
    simp only [SM.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨hacct, h.tpos, hh, by simp only; omega,
        by simp only [SM.Q, SM.E, SM.inUse]; omega, hi2⟩
    · exact absurd hs (by simp)
  | send D =>
    simp only [SM.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨hacct, h.tpos, hh, by simp only; omega,
        by simp only [SM.Q, SM.E, SM.inUse]; omega, hi2⟩
    · exact absurd hs (by simp)
  | consume c =>
    simp only [SM.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨by simp only; omega, h.tpos, by simp only; omega, h.de_le,
        by simp only [SM.Q, SM.E, SM.inUse]; omega, hi2⟩
    · exact absurd hs (by simp)

theorem reach_inv {sp : ResourceSpec} {p : Par} (ok : SpecOk sp) {s : SM}
    (h : Reach sp p s) : Inv sp s := by
  induction h with
  | init => exact inv_init ok
  | step e _ hs ih => exact inv_step ok ih hs

/-- The driver's accounting: everything offered (in bytes) is consumed, expired, held or
in transit. -/
theorem rs_acct {sp : ResourceSpec} {p : Par} (ok : SpecOk sp) {s : SM} (h : Reach sp p s) :
    sp.scale * s.rs.offered = s.cons + s.ex + s.held + sp.scale * sumL s.transit :=
  (reach_inv ok h).acct

/-- **What the limit bounds.** For any staleness of the metrics (any values not ahead of
the truth, in any order), with or without the pool's split of a read (`p.split`): bytes in
use + held + in transit `< s·(L + 1) + (E - aL)`, where `E - aL` is the excess (bytes
created beyond their charge, other producers' bytes included) the driver had not seen when
it last offered, plus all of it since. -/
theorem shm_bound {sp : ResourceSpec} {p : Par} (ok : SpecOk sp) {s : SM} (h : Reach sp p s) :
    s.Q sp < sp.scale * (sp.maxAvailable + 1) + (s.E - s.aL) := by
  have i := reach_inv ok h
  have := i.i1; have := i.i2; omega

theorem Q_ge_inUse {sp : ResourceSpec} (ok : SpecOk sp) {s : SM} (i : Inv sp s) :
    s.inUse ≤ s.Q sp := by
  have := i.held_nn
  have := Int.mul_nonneg (Int.le_of_lt ok.scale_pos) (RS.sumL_nn _ i.tpos)
  simp only [SM.Q]; omega

theorem shm_inUse_bound {sp : ResourceSpec} {p : Par} (ok : SpecOk sp) {s : SM}
    (h : Reach sp p s) : s.inUse < sp.scale * (sp.maxAvailable + 1) + (s.E - s.aL) := by
  have := Q_ge_inUse ok (reach_inv ok h); have := shm_bound ok h; omega

/-! ## Per DF, without a pool -/

/-- Since the last offer, each read was charged at least `R` per `Dmax - R` of excess, and
what was charged came out of the offers held and in transit at that offer. -/
structure DInv (sp : ResourceSpec) (p : Par) (s : SM) : Prop where
  inv : Inv sp s
  i3 : p.R * ((s.E - s.eL) - (s.oc - s.oL)) ≤ (p.Dmax - p.R) * (s.cons - s.cL)
  i4 : (s.cons - s.cL) + s.held + sp.scale * sumL s.transit ≤ s.qL

theorem dinv_init {sp : ResourceSpec} {p : Par} (ok : SpecOk sp) : DInv sp p (SM.init sp) :=
  ⟨inv_init ok, by simp [SM.init, SM.E], by simp [SM.init, sumL]⟩

theorem read_i3 {R Dmax D c : Int} (hR : 0 ≤ R) (hRD : R ≤ Dmax) (hD : D ≤ Dmax)
    (hc : min D R ≤ c) (hc0 : 0 ≤ c) (hcD : c ≤ D) : R * (D - c) ≤ (Dmax - R) * c := by
  by_cases hDR : D ≤ R
  · have : min D R = D := Int.min_eq_left hDR
    have : D - c = 0 := by omega
    rw [this, Int.mul_zero]
    exact Int.mul_nonneg (by omega) (by omega)
  · have : min D R = R := Int.min_eq_right (by omega)
    have h1 : R * (D - c) ≤ R * (Dmax - R) := Int.mul_le_mul_of_nonneg_left (by omega) hR
    have h2 : (Dmax - R) * R ≤ (Dmax - R) * c := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_comm R (Dmax - R)] at h1; omega

theorem dinv_step {sp : ResourceSpec} {p : Par} (ok : SpecOk sp) (hR : 0 ≤ p.R)
    (hRD : p.R ≤ p.Dmax) (hcl : p.claimR = true) (hsp : p.split = false)
    {s s' : SM} {e : Ev} (h : DInv sp p s) (hs : s.step sp p e = some s') : DInv sp p s' := by
  have i' := inv_step ok h.inv hs
  have h3 := h.i3; have h4 := h.i4; have hh := h.inv.held_nn
  have hde := h.inv.de_le
  simp only [SM.E] at h3
  cases e with
  | deliver a k x d =>
    simp only [SM.step] at hs; split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      refine ⟨i', ?_, ?_⟩
      · unfold SM.callback; dsimp only; split
        · simpa [SM.E] using h3
        · simp [SM.E]
      · unfold SM.callback; dsimp only; split
        · simpa using h4
        · simp only [SM.Q, SM.inUse]; omega
    · exact absurd hs (by simp)
  | recv =>
    simp only [SM.step] at hs; split at hs
    · exact absurd hs (by simp)
    · rename_i q t ht; simp only [Option.some.injEq] at hs; subst hs
      rw [ht] at h4; simp only [sumL, Int.mul_add] at h4
      exact ⟨i', h3, by simp only; omega⟩
  | read D c =>
    simp only [SM.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      obtain ⟨_, h0, hcD, hch, hDm, hmin⟩ := hc
      have := read_i3 hR hRD hDm (hmin hcl) h0 hcD
      refine ⟨i', ?_, by simp only; omega⟩
      simp only [SM.E]
      have e1 : s.rc + D + s.oc - (s.cons + c) - s.eL - (s.oc - s.oL) =
          (s.rc + s.oc - s.cons - s.eL - (s.oc - s.oL)) + (D - c) := by omega
      have e2 : s.cons + c - s.cL = (s.cons - s.cL) + c := by omega
      rw [e1, e2, Int.mul_add, Int.mul_add]; omega
    · exact absurd hs (by simp)
  | expire x =>
    simp only [SM.step] at hs; split at hs
    · rename_i hc; simp only [Option.some.injEq] at hs; subst hs
      exact ⟨i', by simpa [SM.E] using h3, by simp only; omega⟩
    · exact absurd hs (by simp)
  | destroy b =>
    simp only [SM.step] at hs; split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      exact ⟨i', by simpa [SM.E] using h3, h4⟩
    · exact absurd hs (by simp)
  | other b =>
    simp only [SM.step] at hs; split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      refine ⟨i', ?_, h4⟩
      simp only [SM.E]
      have : s.rc + (s.oc + b) - s.cons - s.eL - (s.oc + b - s.oL) =
          s.rc + s.oc - s.cons - s.eL - (s.oc - s.oL) := by omega
      rw [this]; exact h3
    · exact absurd hs (by simp)
  | send D => simp [SM.step, hsp] at hs
  | consume c => simp [SM.step, hsp] at hs

theorem reach_dinv {sp : ResourceSpec} {p : Par} (ok : SpecOk sp) (hR : 0 ≤ p.R)
    (hRD : p.R ≤ p.Dmax) (hcl : p.claimR = true) (hsp : p.split = false) {s : SM}
    (h : Reach sp p s) : DInv sp p s := by
  induction h with
  | init => exact dinv_init ok
  | step e _ hs ih => exact dinv_step ok hR hRD hcl hsp ih hs

/-- **Per DF, without a pool.** With the claim of #16394 (`claimR`) and DFs of at most
`Dmax ≥ R` bytes: `R·Q < Dmax·(s·(L+1) + g) + R·(oc - oL)`, `g = eL - aL` the excess the
driver had not seen at its last offer, `oc - oL` other producers' bytes since. Without
other producers: `Q < (Dmax/R)·(s·(L+1) + g)`. -/
theorem shm_bound_D {sp : ResourceSpec} {p : Par} (ok : SpecOk sp) (hR : 0 < p.R)
    (hRD : p.R ≤ p.Dmax) (hcl : p.claimR = true) (hsp : p.split = false) {s : SM}
    (h : Reach sp p s) :
    p.R * s.Q sp < p.Dmax * (sp.scale * (sp.maxAvailable + 1) + (s.eL - s.aL)) +
      p.R * (s.oc - s.oL) := by
  have d := reach_dinv ok (Int.le_of_lt hR) hRD hcl hsp h
  have i := d.inv
  have h1 := i.i1; have h2 := i.i2; have h3 := d.i3; have h4 := d.i4
  have hh := i.held_nn
  have hT := Int.mul_nonneg (Int.le_of_lt ok.scale_pos) (RS.sumL_nn _ i.tpos)
  simp only [SM.E] at h1 h3
  -- R·Q ≤ R·qL + R·(E - eL)
  have a1 : p.R * s.Q sp ≤ p.R * (s.qL + (s.rc + s.oc - s.cons - s.eL)) :=
    Int.mul_le_mul_of_nonneg_left (by simpa [SM.E] using h1) (Int.le_of_lt hR)
  -- (Dmax - R)·(cons - cL) ≤ (Dmax - R)·qL
  have a2 : (p.Dmax - p.R) * (s.cons - s.cL) ≤ (p.Dmax - p.R) * s.qL :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  -- Dmax·qL < Dmax·(s(L+1) + g)
  have a3 : p.Dmax * s.qL < p.Dmax * (sp.scale * (sp.maxAvailable + 1) + (s.eL - s.aL)) :=
    Int.mul_lt_mul_of_pos_left (by omega) (by omega)
  have e1 : p.R * (s.qL + (s.rc + s.oc - s.cons - s.eL)) =
      p.R * s.qL + p.R * (s.rc + s.oc - s.cons - s.eL - (s.oc - s.oL)) + p.R * (s.oc - s.oL) := by
    rw [← Int.mul_add, ← Int.mul_add]; congr 1; omega
  have e2 : p.Dmax * s.qL = p.R * s.qL + (p.Dmax - p.R) * s.qL := by
    rw [← Int.add_mul]; congr 1; omega
  omega

/-- For DFs no larger than the claim (`Dmax ≤ R`) no read creates excess:
`Q < s·(L+1) + g + (oc - oL)`. -/
theorem shm_bound_small {sp : ResourceSpec} {p : Par} (ok : SpecOk sp) (hR : 0 < p.R)
    (hRD : p.Dmax ≤ p.R) (hcl : p.claimR = true) (hsp : p.split = false) {s : SM}
    (h : Reach sp p s) :
    s.Q sp < sp.scale * (sp.maxAvailable + 1) + (s.eL - s.aL) + (s.oc - s.oL) := by
  -- the same system with `Dmax := R` (every read of `p` is a read of it)
  let p' : Par := { p with Dmax := p.R }
  have hstep : ∀ {s s' : SM} {e : Ev}, s.step sp p e = some s' → s.step sp p' e = some s' := by
    intro s s' e hs
    cases e with
    | read D c =>
      simp only [SM.step] at hs ⊢; split at hs
      · rename_i hc; split
        · exact hs
        · rename_i hn
          exact absurd ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, by simp only [p']; omega, hc.2.2.2.2.2⟩ hn
      · exact absurd hs (by simp)
    | _ => simpa [SM.step, p'] using hs
  have h' : Reach sp p' s := by
    induction h with
    | init => exact Reach.init
    | step e _ hs ih => exact Reach.step e ih (hstep hs)
  have := shm_bound_D (p := p') ok hR (Int.le_refl _) hcl hsp h'
  simp only [p'] at this
  have e : p.R * (sp.scale * (sp.maxAvailable + 1) + (s.eL - s.aL)) + p.R * (s.oc - s.oL) =
      p.R * (sp.scale * (sp.maxAvailable + 1) + (s.eL - s.aL) + (s.oc - s.oL)) := by
    rw [← Int.mul_add]
  rw [e] at this
  exact Int.lt_of_mul_lt_mul_left this (Int.le_of_lt hR)

/-! ## The excess: not "L plus one DF"

`--aod-memory-rate-limit 200000000` (L = 200 MB), DFs of 350 MB, `R` = 100 MB. The driver
offers 100 MB twice (no reader metric yet), the reader reads one DF on each, and in between
the driver processes the reader's fresh metrics (350 MB created, 100 MB consumed: budget
200 - 350 - 100 < 0, no offer). Every callback saw every metric there was (`g = 0`). -/

def par350 : Par := { R := 100000000, Dmax := 350000000, claimR := true, split := false }

def overshootTrace : List Ev :=
  [.deliver 0 0 0 0, .deliver 0 0 0 0, .recv, .recv,
   .read 350000000 100000000, .deliver 350000000 100000000 0 0,
   .read 350000000 100000000]

def runO : Option SM := (SM.init (shmSpec 200)).run (shmSpec 200) par350 overshootTrace

/-- 700 MB in use: more than `L + D` = 550 MB, less than `(Dmax/R)·s·(L+1)` = 703.5 MB. -/
theorem overshoot :
    runO.map (fun s => (s.inUse, s.held, s.transit, s.rs.offered, s.eL - s.aL)) =
      some (700000000, 0, [], 200, 0) ∧
    runO.map (fun s => decide (200000000 + 350000000 < s.inUse ∧
      par350.R * s.Q (shmSpec 200) < par350.Dmax * (1000000 * 201))) = some true := by
  decide

/-- The fresh callback in the middle offers nothing (the budget is -250 MB). -/
theorem overshoot_no_third_offer :
    ((SM.init (shmSpec 200)).run (shmSpec 200) par350 (overshootTrace.take 6)).map
      (fun s => (s.rs.offered, s.transit, budget (shmSpec 200) s.rs.offered ⟨100000000, 0, 350000000, 0⟩)) =
      some (200, [], -250) := by
  decide

/-- **Agreement with `QuotaClaim`** (#16394, dev's evaluator, one stream 0, bytes as in
the evaluator: WSDriverClient.cxx:116): the two 100 MB offers and two timeslices, two
selects and two completions of 350 MB charge 100 MB each and leave nothing held, as
`read 350000000 100000000` does here. -/
def qcTrace : List QuotaClaim.SEv :=
  [.offers [Quota.shmOffer 100000000, Quota.tsOffer 1, Quota.shmOffer 100000000, Quota.tsOffer 1],
   .select 0 [], .complete 0 350000000, .select 0 [], .complete 0 350000000]

theorem agree_overshoot :
    ((QuotaClaim.S.init 4).run QuotaClaim.Var.current 100000000 qcTrace).map
      (fun q => (q.reads, q.consShm, q.heldShm)) =
    runO.map (fun s => ((2 : Int), s.cons, s.held)) := by
  decide

end DPL.RSM
