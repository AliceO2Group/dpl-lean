import DplLean.Basic

/-!
# Stop reading while complete slots wait: memory and liveness (O2 dev 10e621402a6d)

With `DPL_THREADPOOL_SIZE > 0` the run loop keeps calling `doPrepare` while a computation
runs on the pool (DataProcessingDevice.cxx:1396), so a device relays into up to
`pipelineLength` = 64 slots (DefaultsHelpers.cxx:37); the relayer pushes back only when no
slot is free (`replaceLRUWith` returns `Wait`, DataRelayer.cxx:710-722, and `handleData`
keeps the part, DataProcessingDevice.cxx:2165). FairMQ's backpressure, which without a pool
blocks the AOD reader in its send, never reaches it, and the shared memory in flight grows to
the reader's quota (`RateShm.shm_bound`). The fix being written ("readpress") stops reading
input — leaves it in the socket — while the relayer holds `≥ K` complete slots not yet
dispatched. This module models that policy and its variants and answers: does it bound the
memory, and can it deadlock?

## The model

One device with `C` input channels and timeslices `0 … N-1`.

* Producer `c` sends the timeslices in the order `ord c` (each once; an upstream with a pool
  may send them out of order) into a FIFO socket of capacity `cap`; it blocks while the
  socket is full (`send c`). Producers are otherwise always ready (finite: `N` messages).
* `read c` receives the head of socket `c` and relays it: into the slot of its timeslice if
  one is open, else into a free slot (`occupied < slots`), else not at all (the relayer's
  `Wait`: the part stays at the head, as `handleData` keeps it; DataProcessingDevice.cxx:2140
  keeps the parts behind it too). One read is one timeslice's part.
* A slot is *complete* when every channel delivered its timeslice. It is *ready* when the
  completion policy dispatches it: complete, and with `ordered`
  (`consumeWhenAllOrdered`, CompletionPolicyHelpers.cxx:177-200) every earlier timeslice is
  dispatched (otherwise the policy says `Retry`).
* `dispatch t` starts a ready slot on one of `S` streams; `finish t` ends it (a downstream
  that eventually accepts every output; see "not modelled").

The gate (`Var`), checked before each read of channel `c` whose head is timeslice `t`:

* `dev`: none (dev today);
* `stopAll` (variant a): read only while fewer than `K` slots are counted;
* `stopMatch` (variant b): as `stopAll`, but always read a head whose slot is already open;
* `perChan` (variant c): channel `c` reads only while fewer than `K` undispatched slots hold
  its data (each channel at most `K` ahead);
* `perChanMatch`: `perChan` plus the exemption of `stopMatch`.

What `stopAll`/`stopMatch` count is a parameter: `Cfg.ready = true` counts ready slots
(those `getReadyToProcess` would dispatch: `Consume`/`Process`), `false` counts complete
slots (every input present, including the ones an ordered policy answers `Retry`).

## Results

Liveness. Every step strictly decreases `measure` (sends, reads, dispatches and finishes
are each bounded), so a run that does not stop while a step is enabled (`Progress`; no
other fairness) reaches a state with no enabled step. Liveness is therefore exactly "no
reachable dead state other than the end" (`live_of_no_deadlock`).

* **`stop_dead_dev`**: for `stopAll` and `stopMatch` with `K ≥ 1`, `S ≥ 1`, counting ready
  slots (or complete ones under an unordered policy), a reachable dead state of the gated
  device is a reachable dead state of `dev`. The gate is closed only while a ready slot
  exists, and a ready slot is always dispatched or a stream finishes. So variants (a) and
  (b) deadlock exactly when dev does, for any channel orders, fan-in, socket capacity and
  slot count (`stop_live_of_dev`).
* **`mono_no_deadlock`, `mono_live`**: when every channel delivers the timeslices in the
  same (increasing) order, e.g. one producer simply ahead of the other, no variant
  deadlocks (any `K ≥ 1`, `S ≥ 1`, `slots ≥ 1`, `cap ≥ 1`, ordered or not, either count):
  every run dispatches and finishes every timeslice.
* Counterexamples (kernel-checked: reachable, dead, not finished):
  - `ce_perChan` (variant c): two channels delivering 1,0 and 0,1, `K = 1`: each channel
    read one part and stops; each open slot needs the other channel's unread head. `dev`,
    `stopAll` and `perChanMatch` all move on from that state (`ce_perChan_others`), and
    `stopAll` finishes (`ce_perChan_stopAll_final`).
  - `ce_perChanMatch`: orders 0,1,2 and 2,1,0, `K = 1`, `cap = 1`: both heads are 1, which
    has no slot, and both channels are at their limit. `stopAll` finishes from there.
  - `ce_ordered` (variant a or b counting complete slots): one channel delivering 1,0 to a
    `consumeWhenAllOrdered` device, `K = 1`: timeslice 1 is complete but `Retry`, it fills
    the count, and 0 stays unread. Counting ready slots, the read goes ahead
    (`ce_ordered_ready`).
  - `ce_dev_slots` (pre-existing, not the gate's): with fewer slots than the reordering
    needs, dev itself deadlocks; the gated variants inherit exactly this and nothing more.

Memory (unordered policy, the AOD consumers' `consumeWhenAll`):

* **`stopAll_complete_le`**: with `stopAll`, at most `K` complete undispatched slots, so
  occupied slots `≤ K + incomplete` (`stopAll_slots_le`), i.e. at most
  `(K + incomplete)` DFs of data in the relayer, whatever the pool. With one input channel
  there is no incomplete slot, and the DFs on the edge not yet finished — socket, slots,
  streams — are at most `cap + K + S` (`single_bound`). Without a pool the device reads
  only between computations, so such an edge holds about `cap` plus one slot and one
  computation (not modelled here); `K = S = 1` gives the same `cap + 2`.
* `stopMatch` loses the bound: `mem_stopMatch` reaches 3 complete slots with `K = 1` (a
  channel ahead opens slots, the other completes them through the exemption); `dev` too
  (`mem_dev`: up to `pipelineLength`).
* **`perChan_le`**: with `perChan` every channel has at most `K` parts in undispatched
  slots, so at most `K` DFs (`C·K` parts) in the relayer — the tightest bound, but see
  `ce_perChan`.

Relation to `RateShm`: `RateShm.shm_bound` bounds the reader's Arrow bytes in use by the
quota, `s·(L+1)` plus the unseen excess, independently of the topology; it is what binds
today with a pool. `single_bound` bounds the same bytes on a reader → consumer edge by
`(cap + K + S)·Dmax` (sockets on both sides in `cap`), independently of `L`; the bytes in use
are below the smaller of the two. The quota stays the bound for fan-out (each consumer of
a DF holds it until its `postDispatching`) and for whatever the gate does not see.

## Recommendation (for readpress)

Variant (a), `stopAll`, counting **ready** slots: stop receiving on every input channel
while the relayer holds `≥ K` slots that the completion policy would dispatch now
(`Consume`/`Process`) and that no stream has picked, `K ≥ 1` (`K = numStreams` keeps every
stream fed). It is as live as dev (`stop_dead_dev`) and bounds the complete slots by `K`
(`stopAll_complete_le`). Counting slots with every input present is equally safe for
`consumeWhenAll` but deadlocks with `consumeWhenAllOrdered` and a reordering upstream
(`ce_ordered`). Variant (b) buys nothing in liveness, loses the memory bound and needs to
look at unread input; per-channel stops deadlock as soon as two producers deliver in
different orders (`ce_perChan`, `ce_perChanMatch`).

"Stop reading" must stop the `Receive` (DataProcessingDevice.cxx:1708 receives while
`info.parts` has fewer than 64 parts, even when the relayer pushes back), not only the
relay; otherwise each channel buffers up to 64 more parts outside the socket and the
producer is not held back.

## Assumptions and not modelled

* One read relays one timeslice's part and the gate is checked before each; a `Receive`
  whose multipart carries several timeslices can overshoot the count by those.
* The downstream eventually accepts every output (`finish` is always possible). In a DAG
  this follows from the sinks upward when every device's gate is closed only while it has
  a ready slot (the argument of `stop_dead_dev`); not mechanised. The rate limiter is not
  part of this model (the reader has no input channel, so the gate does not apply to it).
* Not modelled: end of stream and oldest-possible-timeslice messages (they travel in the
  same sockets and wait behind the gate like data), `DropAncient`/`DropRecent`
  backpressure, timers and conditions, the `balancingInputs` suspension of channels ahead
  (DataProcessingDevice.cxx:1626-1650, a per-channel stop by timeslice distance).
-/

namespace DPL.RP
open DPL

/-! ## Counting -/

/-- The number of `i < n` with `p i`. -/
def cnt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt p n + (if p n then 1 else 0)

theorem cnt_le_self (p : Nat → Bool) : ∀ n, cnt p n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by have := cnt_le_self p n; simp only [cnt]; split <;> omega

theorem cnt_mono {p q : Nat → Bool} :
    ∀ n, (∀ i < n, p i = true → q i = true) → cnt p n ≤ cnt q n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    have ih := cnt_mono n (fun i hi => h i (by omega))
    simp only [cnt]
    by_cases hp : p n = true
    · have := h n (by omega) hp; simp only [hp, this, ite_true]; omega
    · simp only [Bool.not_eq_true] at hp; simp only [hp]; cases q n <;> simp <;> omega

theorem cnt_congr {p q : Nat → Bool} (n : Nat) (h : ∀ i < n, p i = q i) : cnt p n = cnt q n :=
  Nat.le_antisymm (cnt_mono n fun i hi hp => (h i hi) ▸ hp)
    (cnt_mono n fun i hi hq => (h i hi).symm ▸ hq)

theorem cnt_zero_of {p : Nat → Bool} : ∀ n, (∀ i < n, p i = false) → cnt p n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [cnt, h n (by omega), cnt_zero_of n (fun i hi => h i (by omega))]; rfl

theorem cnt_pos {p : Nat → Bool} : ∀ n, 0 < cnt p n → ∃ i < n, p i = true
  | 0, h => absurd h (Nat.lt_irrefl _)
  | n + 1, h => by
    simp only [cnt] at h
    by_cases hp : p n = true
    · exact ⟨n, by omega, hp⟩
    · simp only [Bool.not_eq_true] at hp; simp only [hp] at h
      obtain ⟨i, hi, hpi⟩ := cnt_pos n (by simpa using h)
      exact ⟨i, by omega, hpi⟩

/-- Changing `p` at one point adds at most one. -/
theorem cnt_one_more {p q : Nat → Bool} (t : Nat) :
    ∀ n, (∀ i < n, i ≠ t → q i = true → p i = true) → cnt q n ≤ cnt p n + 1
  | 0, _ => by simp [cnt]
  | n + 1, h => by
    simp only [cnt]
    by_cases hn : n = t
    · have := cnt_mono (p := q) (q := p) n (fun i hi hq => h i (by omega) (by omega) hq)
      have h1 : (if q n = true then 1 else 0) ≤ 1 := by split <;> omega
      omega
    · have ih := cnt_one_more t n (fun i hi => h i (by omega))
      by_cases hq : q n = true
      · have := h n (by omega) hn hq; simp only [hq, this, ite_true]; omega
      · simp only [Bool.not_eq_true] at hq; simp only [hq]; cases p n <;> simp <;> omega

/-- Setting `p` at one point adds exactly one. -/
theorem cnt_set {p q : Nat → Bool} {t : Nat} (hpt : p t = false) (hqt : q t = true) :
    ∀ n, t < n → (∀ i < n, i ≠ t → q i = p i) → cnt q n = cnt p n + 1
  | 0, ht, _ => absurd ht (Nat.not_lt_zero _)
  | n + 1, ht, h => by
    simp only [cnt]
    by_cases hn : n = t
    · subst hn
      rw [cnt_congr n (fun i hi => h i (by omega) (by omega)), hpt, hqt]; simp
    · have e := cnt_set hpt hqt n (by omega) (fun i hi => h i (by omega))
      rw [h n (by omega) hn]; omega

/-- Splitting a count by a finer predicate. -/
theorem cnt_split {p q : Nat → Bool} :
    ∀ n, (∀ i < n, q i = true → p i = true) → cnt p n = cnt q n + cnt (fun i => p i && !q i) n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := cnt_split n (fun i hi => h i (by omega))
    simp only [cnt]
    by_cases hq : q n = true
    · have := h n (by omega) hq; simp only [hq, this, ite_true]; simp; omega
    · simp only [Bool.not_eq_true] at hq
      by_cases hp : p n = true
      · simp only [hp, hq, ite_true]; simp; omega
      · simp only [Bool.not_eq_true] at hp; simp only [hp, hq]; simp; omega

/-- The sum of `f i` over `i < n`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_dec {f g : Nat → Nat} {c : Nat} (hc : f c = g c + 1) :
    ∀ n, c < n → (∀ i < n, i ≠ c → g i = f i) → sumTo g n + 1 = sumTo f n
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, hg => by
    simp only [sumTo]
    by_cases hn : n = c
    · subst hn
      have : sumTo g n = sumTo f n := by
        clear hc h
        induction n with
        | zero => rfl
        | succ m ih =>
          simp only [sumTo]
          rw [ih (fun i hi hne => hg i (by omega) (by omega)), hg m (by omega) (by omega)]
      omega
    · have := sumTo_dec hc n (by omega) (fun i hi => hg i (by omega))
      rw [hg n (by omega) hn]; omega

/-! ## The device -/

/-- `C` input channels, timeslices `0 … N-1`, the producers' orders, the socket capacity,
the relayer's slots (`pipelineLength`), the streams, the gate's `K`, the completion policy
(`ordered`: `consumeWhenAllOrdered`) and what `stopAll`/`stopMatch` count (`ready`: ready
slots; otherwise complete ones). -/
structure Cfg where
  C : Nat
  N : Nat
  ord : Nat → List Nat
  cap : Nat
  slots : Nat
  S : Nat
  K : Nat
  ordered : Bool
  ready : Bool

inductive Var
  | dev
  | stopAll
  | stopMatch
  | perChan
  | perChanMatch
deriving DecidableEq, Repr

/-- Per channel the messages sent and read (positions in `ord c`); per timeslice dispatched
and running. -/
structure St where
  sent : Nat → Nat
  rd : Nat → Nat
  disp : Nat → Bool
  run : Nat → Bool

def St.init : St := ⟨fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩

variable (cf : Cfg)

/-- Channel `c` has delivered timeslice `t` to the relayer. -/
def recv (s : St) (c t : Nat) : Bool := ((cf.ord c).take (s.rd c)).contains t

/-- A slot is open for `t`. -/
def inSlot (s : St) (t : Nat) : Bool := (List.range cf.C).any (fun c => recv cf s c t) && !s.disp t

def complete (s : St) (t : Nat) : Bool := (List.range cf.C).all (fun c => recv cf s c t) && !s.disp t

def ready (s : St) (t : Nat) : Bool :=
  complete cf s t && (!cf.ordered || (List.range t).all s.disp)

def nComplete (s : St) : Nat := cnt (complete cf s) cf.N
def nReady (s : St) : Nat := cnt (ready cf s) cf.N
def gateCnt (s : St) : Nat := if cf.ready then nReady cf s else nComplete cf s
def occupied (s : St) : Nat := cnt (inSlot cf s) cf.N
def nIncomplete (s : St) : Nat := cnt (fun t => inSlot cf s t && !complete cf s t) cf.N
/-- Parts of channel `c` in undispatched slots. -/
def chanCnt (s : St) (c : Nat) : Nat := cnt (fun t => recv cf s c t && !s.disp t) cf.N
def nRun (s : St) : Nat := cnt s.run cf.N
def nDisp (s : St) : Nat := cnt s.disp cf.N

def gate (v : Var) (s : St) (c t : Nat) : Bool :=
  match v with
  | .dev => true
  | .stopAll => decide (gateCnt cf s < cf.K)
  | .stopMatch => decide (gateCnt cf s < cf.K) || inSlot cf s t
  | .perChan => decide (chanCnt cf s c < cf.K)
  | .perChanMatch => decide (chanCnt cf s c < cf.K) || inSlot cf s t

inductive Move
  | send (c : Nat)
  | read (c : Nat)
  | dispatch (t : Nat)
  | finish (t : Nat)
deriving DecidableEq, Repr

def exec (v : Var) : Move → St → Option St
  | .send c, s =>
    if c < cf.C ∧ s.sent c < (cf.ord c).length ∧ s.sent c < s.rd c + cf.cap then
      some { s with sent := upd s.sent c (s.sent c + 1) }
    else none
  | .read c, s =>
    if c < cf.C ∧ s.rd c < s.sent c then
      match (cf.ord c)[s.rd c]? with
      | none => none
      | some t =>
        if (inSlot cf s t || decide (occupied cf s < cf.slots)) && gate cf v s c t then
          some { s with rd := upd s.rd c (s.rd c + 1) }
        else none
    else none
  | .dispatch t, s =>
    if t < cf.N ∧ ready cf s t = true ∧ nRun cf s < cf.S then
      some { s with disp := upd s.disp t true, run := upd s.run t true }
    else none
  | .finish t, s =>
    if t < cf.N ∧ s.run t = true then some { s with run := upd s.run t false } else none

def Step (v : Var) (s s' : St) : Prop := ∃ m, exec cf v m s = some s'

inductive Reach (v : Var) : St → Prop
  | init : Reach v St.init
  | step {s s' : St} (m : Move) : Reach v s → exec cf v m s = some s' → Reach v s'

def Dead (v : Var) (s : St) : Prop := ∀ m, exec cf v m s = none

def finalB (s : St) : Bool := (List.range cf.N).all (fun t => s.disp t && !s.run t)

/-- Every timeslice dispatched, nothing running. -/
def Final (s : St) : Prop := finalB cf s = true

instance (s : St) : Decidable (Final cf s) := inferInstanceAs (Decidable (finalB cf s = true))

def runMoves (v : Var) : List Move → St → Option St
  | [], s => some s
  | m :: ms, s => (exec cf v m s).bind (runMoves v ms)

theorem runMoves_reach (v : Var) :
    ∀ (ms : List Move) (s s' : St), Reach cf v s → runMoves cf v ms s = some s' → Reach cf v s'
  | [], s, s', hr, h => by cases h; exact hr
  | m :: ms, s, s', hr, h => by
    simp only [runMoves] at h
    cases he : exec cf v m s with
    | none => rw [he] at h; cases h
    | some u => rw [he] at h; exact runMoves_reach v ms u s' (.step m hr he) h

def allMoves : List Move :=
  (List.range cf.C).map .send ++ (List.range cf.C).map .read ++
    (List.range cf.N).map .dispatch ++ (List.range cf.N).map .finish

def deadB (v : Var) (s : St) : Bool := (allMoves cf).all (fun m => (exec cf v m s).isNone)

theorem dead_of_deadB {v : Var} {s : St} (h : deadB cf v s = true) : Dead cf v s := by
  intro m
  simp only [deadB, List.all_eq_true] at h
  cases m with
  | send c =>
    by_cases hc : c < cf.C
    · exact Option.isNone_iff_eq_none.mp (h _ (by simp [allMoves, hc]))
    · simp [exec, hc]
  | read c =>
    by_cases hc : c < cf.C
    · exact Option.isNone_iff_eq_none.mp (h _ (by simp [allMoves, hc]))
    · simp [exec, hc]
  | dispatch t =>
    by_cases ht : t < cf.N
    · exact Option.isNone_iff_eq_none.mp (h _ (by simp [allMoves, ht]))
    · simp [exec, ht]
  | finish t =>
    by_cases ht : t < cf.N
    · exact Option.isNone_iff_eq_none.mp (h _ (by simp [allMoves, ht]))
    · simp [exec, ht]

/-! ## Basic facts -/

theorem complete_spec {s : St} {t : Nat} (h : complete cf s t = true) :
    (∀ c < cf.C, recv cf s c t = true) ∧ s.disp t = false := by
  simp only [complete, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  exact h

theorem ready_complete {s : St} {t : Nat} (h : ready cf s t = true) : complete cf s t = true := by
  simp only [ready, Bool.and_eq_true] at h; exact h.1

theorem ready_unordered {s : St} (ho : cf.ordered = false) (t : Nat) :
    ready cf s t = complete cf s t := by simp [ready, ho]

theorem complete_of {s : St} {t : Nat} (h : ∀ c < cf.C, recv cf s c t = true)
    (hd : s.disp t = false) : complete cf s t = true := by
  simp only [complete, Bool.and_eq_true, List.all_eq_true, List.mem_range, hd]
  exact ⟨h, rfl⟩

theorem inSlot_of {s : St} {t c : Nat} (hc : c < cf.C) (h : recv cf s c t = true)
    (hd : s.disp t = false) : inSlot cf s t = true := by
  simp only [inSlot, Bool.and_eq_true, List.any_eq_true, List.mem_range, hd]
  exact ⟨⟨c, hc, h⟩, rfl⟩

theorem inSlot_spec {s : St} {t : Nat} (h : inSlot cf s t = true) :
    (∃ c < cf.C, recv cf s c t = true) ∧ s.disp t = false := by
  simp only [inSlot, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨c, hc, h1⟩, h2⟩ := h
  exact ⟨⟨c, hc, h1⟩, h2⟩

/-- A read moves channel `c`'s read position by one; the other channels keep theirs. -/
theorem recv_read_ne {s : St} {c c' : Nat} (h : c' ≠ c) (u : Nat) :
    recv cf { s with rd := upd s.rd c (s.rd c + 1) } c' u = recv cf s c' u := by
  simp [recv, upd, h]

theorem recv_read_same {s : St} {c t : Nat} (ht : (cf.ord c)[s.rd c]? = some t) {u : Nat}
    (hu : u ≠ t) : recv cf { s with rd := upd s.rd c (s.rd c + 1) } c u = recv cf s c u := by
  simp only [recv, upd, ite_true, List.take_add_one, ht, Option.toList_some, List.contains_append]
  have : ([t] : List Nat).contains u = false := by
    simp; omega
  rw [this, Bool.or_false]

theorem recv_read_mono {s : St} {c : Nat} {c' u : Nat} (h : recv cf s c' u = true) :
    recv cf { s with rd := upd s.rd c (s.rd c + 1) } c' u = true := by
  by_cases hc : c' = c
  · subst hc
    simp only [recv] at h ⊢
    simp only [upd, ite_true, List.take_add_one, List.contains_append, h, Bool.true_or]
  · rw [recv_read_ne cf hc]; exact h

/-! ## The invariant -/

structure Inv (s : St) : Prop where
  rd_le : ∀ c, s.rd c ≤ s.sent c
  sent_le : ∀ c, s.sent c ≤ (cf.ord c).length
  sock : ∀ c, s.sent c ≤ s.rd c + cf.cap
  disp_lt : ∀ t, s.disp t = true → t < cf.N
  disp_recv : ∀ t, s.disp t = true → ∀ c < cf.C, recv cf s c t = true
  run_disp : ∀ t, s.run t = true → s.disp t = true
  run_le : nRun cf s ≤ cf.S

theorem inv_init : Inv cf St.init :=
  ⟨fun _ => Nat.le_refl _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _,
    (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
    by simp [nRun, St.init, cnt_zero_of]⟩

theorem inv_step {v : Var} {m : Move} {s s' : St} (hi : Inv cf s) (h : exec cf v m s = some s') :
    Inv cf s' := by
  cases m with
  | send c =>
    simp only [exec] at h; split at h
    · rename_i hc; cases h
      refine ⟨fun c' => ?_, fun c' => ?_, fun c' => ?_, hi.disp_lt, hi.disp_recv, hi.run_disp,
        hi.run_le⟩ <;> simp only [upd] <;> split <;> rename_i he
      · subst he; have := hi.rd_le c'; omega
      · exact hi.rd_le c'
      · subst he; omega
      · exact hi.sent_le c'
      · subst he; omega
      · exact hi.sock c'
    · cases h
  | read c =>
    simp only [exec] at h; split at h
    · rename_i hc
      split at h
      · cases h
      · rename_i t ht
        split at h
        · cases h
          refine ⟨fun c' => ?_, hi.sent_le, fun c' => ?_, hi.disp_lt,
            fun u hu c' hc' => recv_read_mono cf (hi.disp_recv u hu c' hc'), hi.run_disp,
            hi.run_le⟩ <;> simp only [upd] <;> split <;> rename_i he
          · subst he; omega
          · exact hi.rd_le c'
          · subst he; have := hi.sock c'; omega
          · exact hi.sock c'
        · cases h
    · cases h
  | dispatch t =>
    simp only [exec] at h; split at h
    · rename_i hc; cases h
      obtain ⟨ht, hr, hn⟩ := hc
      obtain ⟨hrecv, hd⟩ := complete_spec cf (ready_complete cf hr)
      have hrun : s.run t = false := by
        cases hx : s.run t
        · rfl
        · rw [hi.run_disp t hx] at hd; cases hd
      refine ⟨hi.rd_le, hi.sent_le, hi.sock, fun u hu => ?_, fun u hu c' hc' => ?_,
        fun u hu => ?_, ?_⟩
      · simp only [upd] at hu; split at hu
        · rename_i he; subst he; exact ht
        · exact hi.disp_lt u hu
      · simp only [upd] at hu; split at hu
        · rename_i he; subst he; exact hrecv c' hc'
        · exact hi.disp_recv u hu c' hc'
      · simp only [upd] at hu ⊢
        by_cases he : u = t
        · simp [he]
        · simp only [he, ite_false] at hu ⊢; exact hi.run_disp u hu
      · have := cnt_set (p := s.run) (q := upd s.run t true) hrun (by simp) cf.N ht
          (fun i _ hne => by simp [upd, hne])
        simp only [nRun] at this hn ⊢; omega
    · cases h
  | finish t =>
    simp only [exec] at h; split at h
    · rename_i hc; cases h
      refine ⟨hi.rd_le, hi.sent_le, hi.sock, hi.disp_lt, hi.disp_recv, fun u hu => ?_, ?_⟩
      · simp only [upd] at hu; split at hu
        · cases hu
        · exact hi.run_disp u hu
      · have := cnt_mono (p := upd s.run t false) (q := s.run) cf.N (fun i _ hp => by
          simp only [upd] at hp; split at hp
          · cases hp
          · exact hp)
        have := hi.run_le; simp only [nRun] at *; omega
    · cases h

theorem reach_inv {v : Var} {s : St} (h : Reach cf v s) : Inv cf s := by
  induction h with
  | init => exact inv_init cf
  | step m _ he ih => exact inv_step cf ih he

/-! ## Enabled moves -/

theorem send_en {v : Var} {s : St} {c : Nat} (hc : c < cf.C) (h1 : s.sent c < (cf.ord c).length)
    (h2 : s.sent c < s.rd c + cf.cap) : exec cf v (.send c) s ≠ none := by
  simp [exec, hc, h1, h2]

theorem read_en {v : Var} {s : St} {c t : Nat} (hc : c < cf.C) (h1 : s.rd c < s.sent c)
    (ht : (cf.ord c)[s.rd c]? = some t)
    (hroom : (inSlot cf s t || decide (occupied cf s < cf.slots)) = true)
    (hg : gate cf v s c t = true) : exec cf v (.read c) s ≠ none := by
  simp only [exec, hc, h1, and_self, ite_true, ht, hroom, hg, Bool.and_self]
  simp

theorem dispatch_en {v : Var} {s : St} {t : Nat} (ht : t < cf.N) (hr : ready cf s t = true)
    (hn : nRun cf s < cf.S) : exec cf v (.dispatch t) s ≠ none := by
  simp [exec, ht, hr, hn]

theorem finish_en {v : Var} {s : St} {t : Nat} (ht : t < cf.N) (hr : s.run t = true) :
    exec cf v (.finish t) s ≠ none := by
  simp [exec, ht, hr]

/-! ## Liveness reduces to "no dead state but the end" -/

/-- Messages to send and to read, timeslices to dispatch (twice) and to finish. -/
def measure (s : St) : Nat :=
  sumTo (fun c => ((cf.ord c).length - s.sent c) + ((cf.ord c).length - s.rd c)) cf.C +
    2 * (cf.N - nDisp cf s) + nRun cf s

theorem step_dec {v : Var} {m : Move} {s s' : St} (hi : Inv cf s) (h : exec cf v m s = some s') :
    measure cf s' < measure cf s := by
  cases m with
  | send c =>
    simp only [exec] at h; split at h
    · rename_i hc; cases h
      obtain ⟨hc, h1, _⟩ := hc
      have := sumTo_dec (c := c)
        (f := fun c => ((cf.ord c).length - s.sent c) + ((cf.ord c).length - s.rd c))
        (g := fun c' => ((cf.ord c').length - upd s.sent c (s.sent c + 1) c') +
          ((cf.ord c').length - s.rd c')) (by simp only [upd_same]; omega) cf.C hc
        (fun i _ hne => by simp [upd, hne])
      simp only [measure, nDisp, nRun] at this ⊢; omega
    · cases h
  | read c =>
    simp only [exec] at h; split at h
    · rename_i hc
      split at h
      · cases h
      · split at h
        · cases h
          obtain ⟨hc, h1⟩ := hc
          have := hi.sent_le c
          have := sumTo_dec (c := c)
            (f := fun c => ((cf.ord c).length - s.sent c) + ((cf.ord c).length - s.rd c))
            (g := fun c' => ((cf.ord c').length - s.sent c') +
              ((cf.ord c').length - upd s.rd c (s.rd c + 1) c')) (by simp only [upd_same]; omega)
            cf.C hc (fun i _ hne => by simp [upd, hne])
          simp only [measure, nDisp, nRun] at this ⊢; omega
        · cases h
    · cases h
  | dispatch t =>
    simp only [exec] at h; split at h
    · rename_i hc; cases h
      obtain ⟨ht, hr, _⟩ := hc
      have hd := (complete_spec cf (ready_complete cf hr)).2
      have hrun : s.run t = false := by
        cases hx : s.run t
        · rfl
        · rw [hi.run_disp t hx] at hd; cases hd
      have e1 := cnt_set (p := s.disp) (q := upd s.disp t true) hd (by simp) cf.N ht
        (fun i _ hne => by simp [upd, hne])
      have e2 := cnt_set (p := s.run) (q := upd s.run t true) hrun (by simp) cf.N ht
        (fun i _ hne => by simp [upd, hne])
      have := cnt_le_self (upd s.disp t true) cf.N
      simp only [measure, nDisp, nRun] at e1 e2 this ⊢; omega
    · cases h
  | finish t =>
    simp only [exec] at h; split at h
    · rename_i hc; cases h
      obtain ⟨ht, hr⟩ := hc
      have e := cnt_set (p := upd s.run t false) (q := s.run) (by simp) hr cf.N ht
        (fun i _ hne => by simp [upd, hne])
      simp only [measure, nDisp, nRun] at e ⊢; omega
    · cases h

/-- A run: each move is a step or a stutter. -/
def Run (v : Var) (r : Nat → St) : Prop := ∀ n, Step cf v (r n) (r (n + 1)) ∨ r (n + 1) = r n

/-- The run does not stop while a step is enabled (implied by weak fairness of each move). -/
def Progress (v : Var) (r : Nat → St) : Prop :=
  ∀ n, (∃ s', Step cf v (r n) s') → ∃ m, n ≤ m ∧ Step cf v (r m) (r (m + 1))

theorem first_step {v : Var} {r : Nat → St} (hr : Run cf v r) :
    ∀ (d k : Nat), Step cf v (r (k + d)) (r (k + d + 1)) →
      ∃ m, k ≤ m ∧ r m = r k ∧ Step cf v (r m) (r (m + 1))
  | 0, k, h => ⟨k, Nat.le_refl _, rfl, h⟩
  | d + 1, k, h => by
    rcases hr k with hs | he
    · exact ⟨k, Nat.le_refl _, rfl, hs⟩
    · obtain ⟨m, hm, hmr, hms⟩ := first_step hr d (k + 1) (by
        have e1 : k + 1 + d = k + (d + 1) := by omega
        rw [e1]; exact h)
      exact ⟨m, by omega, hmr.trans he, hms⟩

theorem reach_run {v : Var} {r : Nat → St} (h0 : r 0 = St.init) (hr : Run cf v r) :
    ∀ n, Reach cf v (r n)
  | 0 => h0 ▸ .init
  | n + 1 => by
    rcases hr n with ⟨m, hm⟩ | he
    · exact .step m (reach_run h0 hr n) hm
    · rw [he]; exact reach_run h0 hr n

/-- **Liveness from deadlock freedom**: if no reachable state but the end is dead, every
run from the start that does not stop while a move is enabled ends with every timeslice
dispatched and finished. -/
theorem live_of_no_deadlock {v : Var} (hnd : ∀ s, Reach cf v s → Dead cf v s → Final cf s)
    (r : Nat → St) (h0 : r 0 = St.init) (hr : Run cf v r) (hp : Progress cf v r) :
    ∃ n, Final cf (r n) := by
  have hreach := reach_run cf h0 hr
  have key : ∀ k n, measure cf (r n) = k → ∃ j, Final cf (r j) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro n hk
      by_cases hd : Dead cf v (r n)
      · exact ⟨n, hnd _ (hreach n) hd⟩
      · have hex : ∃ s', Step cf v (r n) s' := by
          apply Classical.byContradiction; intro hn
          apply hd; intro m
          cases he : exec cf v m (r n) with
          | none => rfl
          | some s' => exact absurd ⟨s', m, he⟩ hn
        obtain ⟨m₀, hm₀, hs₀⟩ := hp n hex
        obtain ⟨m, _, hmr, ⟨mv, hms⟩⟩ := first_step cf hr (m₀ - n) n
          (by rw [Nat.add_sub_cancel' hm₀]; exact hs₀)
        have hlt := step_dec cf (reach_inv cf (hreach m)) hms
        rw [hmr, hk] at hlt
        exact ih _ hlt (m + 1) rfl
  exact key _ 0 rfl

/-! ## Variants (a) and (b) deadlock exactly when dev does -/

/-- Every gated step is a step of dev. -/
theorem exec_dev {v : Var} {m : Move} {s s' : St} (h : exec cf v m s = some s') :
    exec cf .dev m s = some s' := by
  cases m with
  | read c =>
    simp only [exec] at h ⊢
    split at h
    · rename_i hc; simp only [hc, and_self, ite_true]
      revert h
      cases (cf.ord c)[s.rd c]? with
      | none => intro h; exact h
      | some t =>
        intro h; simp only at h ⊢
        split at h
        · rename_i hg; simp only [Bool.and_eq_true] at hg; simpa [gate, hg.1] using h
        · cases h
    · cases h
  | _ => exact h

theorem reach_dev {v : Var} {s : St} (h : Reach cf v s) : Reach cf .dev s := by
  induction h with
  | init => exact .init
  | step m _ he ih => exact .step m ih (exec_dev cf he)

/-- With the gate open, a gated device moves as dev. -/
theorem exec_open {v : Var} {s : St} (hg : ∀ c t, gate cf v s c t = true) (m : Move) :
    exec cf v m s = exec cf .dev m s := by
  cases m with
  | read c =>
    simp only [exec]
    split
    · cases (cf.ord c)[s.rd c]? with
      | none => rfl
      | some t => simp only; rw [hg c t]; rfl
    · rfl
  | _ => rfl

/-- **Variants (a) and (b)**: counting ready slots (or complete ones under an unordered
policy), with `K ≥ 1` and `S ≥ 1`, a dead state of `stopAll` or `stopMatch` is a dead state
of dev, reachable in dev. -/
theorem stop_dead_dev {v : Var} (hv : v = .stopAll ∨ v = .stopMatch) (hK : 1 ≤ cf.K)
    (hS : 1 ≤ cf.S) (hcnt : cf.ready = true ∨ cf.ordered = false) {s : St}
    (hr : Reach cf v s) (hd : Dead cf v s) : Reach cf .dev s ∧ Dead cf .dev s := by
  have hi := reach_inv cf hr
  refine ⟨reach_dev cf hr, ?_⟩
  have hlt : gateCnt cf s < cf.K := by
    apply Classical.byContradiction; intro hge
    have hpos : 0 < gateCnt cf s := by omega
    have : ∃ t < cf.N, ready cf s t = true := by
      unfold gateCnt at hpos
      rcases hcnt with hc | hc
      · simp only [hc, ite_true, nReady] at hpos; exact cnt_pos _ hpos
      · split at hpos
        · exact cnt_pos _ hpos
        · obtain ⟨t, ht, h⟩ := cnt_pos _ hpos
          exact ⟨t, ht, by rw [ready_unordered cf hc]; exact h⟩
    obtain ⟨t, ht, hrt⟩ := this
    by_cases hn : nRun cf s < cf.S
    · exact dispatch_en cf ht hrt hn (hd _)
    · obtain ⟨u, hu, hru⟩ := cnt_pos (p := s.run) cf.N (by simp only [nRun] at hn; omega)
      exact finish_en cf hu hru (hd _)
  have hg : ∀ c t, gate cf v s c t = true := by
    intro c t; rcases hv with rfl | rfl <;> simp [gate, hlt]
  intro m; rw [← exec_open cf hg]; exact hd m

theorem stop_live_of_dev {v : Var} (hv : v = .stopAll ∨ v = .stopMatch) (hK : 1 ≤ cf.K)
    (hS : 1 ≤ cf.S) (hcnt : cf.ready = true ∨ cf.ordered = false)
    (hdev : ∀ s, Reach cf .dev s → Dead cf .dev s → Final cf s) :
    ∀ s, Reach cf v s → Dead cf v s → Final cf s := fun s hr hd =>
  let h := stop_dead_dev cf hv hK hS hcnt hr hd
  hdev s h.1 h.2

/-! ## Channels in the same order: no variant deadlocks -/

theorem recv_mono_iff (hmono : ∀ c < cf.C, cf.ord c = List.range cf.N) {s : St} {c : Nat}
    (hc : c < cf.C) (hle : s.rd c ≤ cf.N) (t : Nat) : recv cf s c t = true ↔ t < s.rd c := by
  unfold recv
  rw [hmono c hc, List.take_range, List.contains_iff_mem, List.mem_range, Nat.min_eq_left hle]

/-- **No deadlock with channels in the same order**, for every variant and either count. -/
theorem mono_no_deadlock (v : Var) (hmono : ∀ c < cf.C, cf.ord c = List.range cf.N)
    (hK : 1 ≤ cf.K) (hS : 1 ≤ cf.S) (hslots : 1 ≤ cf.slots) (hcap : 1 ≤ cf.cap)
    {s : St} (hi : Inv cf s) (hd : Dead cf v s) : Final cf s := by
  have hlen : ∀ c < cf.C, (cf.ord c).length = cf.N := fun c hc => by
    rw [hmono c hc, List.length_range]
  have hrdN : ∀ c < cf.C, s.rd c ≤ cf.N := fun c hc => by
    have := hi.rd_le c; have := hi.sent_le c; rw [hlen c hc] at this; omega
  have hrecv : ∀ c < cf.C, ∀ t, recv cf s c t = true ↔ t < s.rd c := fun c hc t =>
    recv_mono_iff cf hmono hc (hrdN c hc) t
  have hhead : ∀ c < cf.C, s.rd c < s.sent c → (cf.ord c)[s.rd c]? = some (s.rd c) := by
    intro c hc h
    have := hi.sent_le c; rw [hlen c hc] at this
    rw [hmono c hc, List.getElem?_range (by omega)]
  -- nothing runs
  have hnorun : ∀ t, s.run t = false := by
    intro t; cases h : s.run t
    · rfl
    · exact absurd (hd (.finish t)) (finish_en cf (hi.disp_lt t (hi.run_disp t h)) h)
  have hnRun : nRun cf s = 0 := cnt_zero_of _ (fun i _ => hnorun i)
  -- nothing ready
  have hnoready : ∀ t, t < cf.N → ready cf s t = false := by
    intro t ht; cases h : ready cf s t
    · rfl
    · exact absurd (hd (.dispatch t)) (dispatch_en cf ht h (by omega))
  -- nothing complete: the least complete timeslice is ready
  have hnocomp : ∀ t, t < cf.N → complete cf s t = false := by
    intro t
    induction t using Nat.strongRecOn with
    | _ t ih =>
      intro ht
      cases hc : complete cf s t
      · rfl
      · exfalso
        obtain ⟨hall, hdt⟩ := complete_spec cf hc
        cases ho : cf.ordered
        · have := hnoready t ht; rw [ready_unordered cf ho, hc] at this; cases this
        · by_cases hprev : (List.range t).all s.disp = true
          · have := hnoready t ht; simp [ready, hc, ho, hprev] at this
          · have : ∃ u, u < t ∧ s.disp u = false := by
              apply Classical.byContradiction; intro hn; apply hprev
              simp only [List.all_eq_true, List.mem_range]; intro u hu
              cases h : s.disp u
              · exact absurd ⟨u, hu, h⟩ hn
              · rfl
            obtain ⟨u, hu, hdu⟩ := this
            have hcu : complete cf s u = true := by
              refine complete_of cf (fun c hc' => ?_) (by simpa using hdu)
              have := (hrecv c hc' t).mp (hall c hc'); exact (hrecv c hc' u).mpr (by omega)
            rw [ih u hu (by omega)] at hcu; cases hcu
  have hgc : gateCnt cf s = 0 := by
    unfold gateCnt nReady nComplete
    split
    · exact cnt_zero_of _ (fun i hi => hnoready i hi)
    · exact cnt_zero_of _ (fun i hi => hnocomp i hi)
  -- no slot open: the least open slot misses a channel whose head is that timeslice
  have hnoslot : ∀ t, inSlot cf s t = false := by
    intro t
    induction t using Nat.strongRecOn with
    | _ t ih =>
      cases hin : inSlot cf s t
      · rfl
      · exfalso
        obtain ⟨⟨c', hc', hr'⟩, hdt⟩ := inSlot_spec cf hin
        have ht' := (hrecv c' hc' t).mp hr'
        have htN : t < cf.N := by have := hrdN c' hc'; omega
        have : ∃ c < cf.C, recv cf s c t = false := by
          apply Classical.byContradiction; intro hn
          have : complete cf s t = true := complete_of cf (fun c hc => by
            cases h : recv cf s c t
            · exact absurd ⟨c, hc, h⟩ hn
            · rfl) hdt
          rw [hnocomp t htN] at this; cases this
        obtain ⟨c, hc, hrc⟩ := this
        have hle : s.rd c ≤ t := by
          apply Classical.byContradiction; intro h
          have := (hrecv c hc t).mpr (by omega); rw [hrc] at this; cases this
        -- the channel's next timeslice is `t` itself
        have heq : s.rd c = t := by
          apply Classical.byContradiction; intro hne
          have hlt : s.rd c < t := by omega
          have hdh : s.disp (s.rd c) = false := by
            cases h : s.disp (s.rd c)
            · rfl
            · have := (hrecv c hc _).mp (hi.disp_recv _ h c hc); omega
          have := inSlot_of cf hc' ((hrecv c' hc' _).mpr (by omega)) hdh
          rw [ih _ hlt] at this; cases this
        have hcc : chanCnt cf s c = 0 := cnt_zero_of _ (fun u _ => by
          cases hu : recv cf s c u
          · rfl
          · have hlt := (hrecv c hc u).mp hu
            cases hdu : s.disp u
            · have := inSlot_of cf hc hu hdu; rw [ih u (by omega)] at this; cases this
            · rfl)
        by_cases hrs : s.rd c < s.sent c
        · apply read_en (v := v) cf hc hrs (hhead c hc hrs) (by rw [heq, hin]; rfl) ?_ (hd _)
          cases v <;> simp [gate, hgc, hcc, heq, hin] <;> omega
        · have := hi.rd_le c
          exact send_en (v := v) cf hc (by rw [hlen c hc]; omega) (by omega) (hd _)
  have hocc : occupied cf s = 0 := cnt_zero_of _ (fun i _ => hnoslot i)
  -- every channel drained
  have hdrained : ∀ c < cf.C, s.rd c = cf.N := by
    intro c hc
    have hcc : chanCnt cf s c = 0 := cnt_zero_of _ (fun u _ => by
      cases hu : recv cf s c u
      · rfl
      · cases hdu : s.disp u
        · have := inSlot_of cf hc hu hdu; rw [hnoslot u] at this; cases this
        · rfl)
    have hrs : s.rd c = s.sent c := by
      apply Classical.byContradiction; intro hne
      have hrs : s.rd c < s.sent c := by have := hi.rd_le c; omega
      apply read_en (v := v) cf hc hrs (hhead c hc hrs) (by simp [hocc]; omega) ?_ (hd _)
      cases v <;> simp [gate, hgc, hcc] <;> omega
    apply Classical.byContradiction; intro hne
    have := hi.sent_le c; rw [hlen c hc] at this
    exact send_en (v := v) cf hc (by rw [hlen c hc]; omega) (by omega) (hd _)
  -- so every timeslice is dispatched
  simp only [Final, finalB, List.all_eq_true, List.mem_range]
  intro t ht
  cases hdt : s.disp t
  · have := complete_of cf (fun c hc => (hrecv c hc t).mpr (by rw [hdrained c hc]; exact ht)) hdt
    rw [hnocomp t ht] at this; cases this
  · simp [hnorun t]

theorem mono_live (v : Var) (hmono : ∀ c < cf.C, cf.ord c = List.range cf.N)
    (hK : 1 ≤ cf.K) (hS : 1 ≤ cf.S) (hslots : 1 ≤ cf.slots) (hcap : 1 ≤ cf.cap)
    (r : Nat → St) (h0 : r 0 = St.init) (hr : Run cf v r) (hp : Progress cf v r) :
    ∃ n, Final cf (r n) :=
  live_of_no_deadlock cf (fun _ hs hd =>
    mono_no_deadlock cf v hmono hK hS hslots hcap (reach_inv cf hs) hd) r h0 hr hp

/-! ## Memory -/

/-- After a read of `c` with head `t`, completeness changes at `t` only. -/
theorem complete_read {s : St} {c t : Nat} (ht : (cf.ord c)[s.rd c]? = some t) {u : Nat}
    (hu : u ≠ t) : complete cf { s with rd := upd s.rd c (s.rd c + 1) } u = complete cf s u := by
  have : (fun c' => recv cf { s with rd := upd s.rd c (s.rd c + 1) } c' u) =
      (fun c' => recv cf s c' u) := by
    funext c'
    by_cases hc : c' = c
    · subst hc; exact recv_read_same cf ht hu
    · exact recv_read_ne cf hc u
  simp only [complete]; rw [this]

/-- **Variant (a) bounds the complete slots** (unordered policy, either count): at most `K`
complete slots wait for a stream. -/
theorem stopAll_complete_le (ho : cf.ordered = false) (hC : 1 ≤ cf.C) {s : St}
    (h : Reach cf .stopAll s) : nComplete cf s ≤ cf.K := by
  induction h with
  | init =>
    have : nComplete cf St.init = 0 := cnt_zero_of _ (fun i _ => by
      simp only [complete, Bool.and_eq_false_iff]; left
      simp only [List.all_eq_false, List.mem_range]
      exact ⟨0, hC, by simp [recv, St.init]⟩)
    omega
  | @step s s' m _ he ih =>
    cases m with
    | send c =>
      simp only [exec] at he; split at he
      · cases he; exact ih
      · cases he
    | read c =>
      simp only [exec] at he; split at he
      · split at he
        · cases he
        · rename_i t ht
          split at he
          · rename_i hg; cases he
            simp only [Bool.and_eq_true, gate, decide_eq_true_eq] at hg
            have hgc : gateCnt cf s = nComplete cf s := by
              unfold gateCnt nReady; split
              · exact cnt_congr _ (fun i _ => ready_unordered cf ho i)
              · rfl
            have := cnt_one_more (p := complete cf s)
              (q := complete cf { s with rd := upd s.rd c (s.rd c + 1) }) t cf.N
              (fun i _ hne hq => by rw [complete_read cf ht hne] at hq; exact hq)
            simp only [nComplete] at this hgc ⊢; omega
          · cases he
      · cases he
    | dispatch t =>
      simp only [exec] at he; split at he
      · cases he
        have := cnt_mono (p := complete cf { s with disp := upd s.disp t true, run := upd s.run t true })
          (q := complete cf s) cf.N (fun i _ hp => by
            simp only [complete, Bool.and_eq_true, Bool.not_eq_true'] at hp ⊢
            refine ⟨hp.1, ?_⟩
            have := hp.2; simp only [upd] at this; split at this
            · cases this
            · exact this)
        simp only [nComplete] at this ih ⊢; omega
      · cases he
    | finish t =>
      simp only [exec] at he; split at he
      · cases he; exact ih
      · cases he

/-- Occupied slots are the complete ones plus the incomplete ones. -/
theorem occupied_split (hC : 1 ≤ cf.C) (s : St) :
    occupied cf s = nComplete cf s + nIncomplete cf s :=
  cnt_split cf.N (fun i _ hc => by
    obtain ⟨h1, h2⟩ := complete_spec cf hc; exact inSlot_of cf hC (h1 0 hC) h2)

theorem stopAll_slots_le (ho : cf.ordered = false) (hC : 1 ≤ cf.C) {s : St}
    (h : Reach cf .stopAll s) : occupied cf s ≤ cf.K + nIncomplete cf s := by
  have := stopAll_complete_le cf ho hC h; have := occupied_split cf hC s; omega

/-- **One input channel** (reader → consumer): the DFs of the edge not yet finished — in the
socket, in slots, on streams — are at most `cap + K + S`, whatever the pool. -/
theorem single_bound (ho : cf.ordered = false) (hC : cf.C = 1) {s : St}
    (h : Reach cf .stopAll s) :
    (s.sent 0 - s.rd 0) + occupied cf s + nRun cf s ≤ cf.cap + cf.K + cf.S := by
  have hi := reach_inv cf h
  have hocc : occupied cf s = nComplete cf s := cnt_congr _ (fun i _ => by
    simp [inSlot, complete, hC])
  have := stopAll_complete_le cf ho (by omega) h
  have := hi.sock 0; have := hi.run_le
  omega

/-- **Variant (c) bounds every channel**: at most `K` of its parts in undispatched slots. -/
theorem perChan_le {s : St} (h : Reach cf .perChan s) : ∀ c, chanCnt cf s c ≤ cf.K := by
  induction h with
  | init =>
    intro c
    have : chanCnt cf St.init c = 0 := cnt_zero_of _ (fun i _ => by simp [recv, St.init])
    omega
  | @step s s' m _ he ih =>
    intro c0
    cases m with
    | send c =>
      simp only [exec] at he; split at he
      · cases he; exact ih c0
      · cases he
    | read c =>
      simp only [exec] at he; split at he
      · split at he
        · cases he
        · rename_i t ht
          split at he
          · rename_i hg; cases he
            simp only [Bool.and_eq_true, gate, decide_eq_true_eq] at hg
            by_cases hc : c0 = c
            · subst hc
              have := cnt_one_more (p := fun u => recv cf s c0 u && !s.disp u)
                (q := fun u => recv cf { s with rd := upd s.rd c0 (s.rd c0 + 1) } c0 u && !s.disp u)
                t cf.N (fun i _ hne hq => by rw [recv_read_same cf ht hne] at hq; exact hq)
              simp only [chanCnt] at this hg ⊢; omega
            · have : chanCnt cf { s with rd := upd s.rd c (s.rd c + 1) } c0 = chanCnt cf s c0 :=
                cnt_congr _ (fun i _ => by simp only [recv_read_ne cf hc])
              rw [this]; exact ih c0
          · cases he
      · cases he
    | dispatch t =>
      simp only [exec] at he; split at he
      · cases he
        have := cnt_mono
          (p := fun u => recv cf { s with disp := upd s.disp t true, run := upd s.run t true } c0 u &&
            !(upd s.disp t true u))
          (q := fun u => recv cf s c0 u && !s.disp u) cf.N (fun i _ hp => by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp ⊢
            refine ⟨hp.1, ?_⟩
            have := hp.2; simp only [upd] at this; split at this
            · cases this
            · exact this)
        have := ih c0
        simp only [chanCnt] at *; omega
      · cases he
    | finish t =>
      simp only [exec] at he; split at he
      · cases he; exact ih c0
      · cases he

/-! ## Counterexamples -/

theorem reach_of_runMoves {v : Var} {ms : List Move} (h : (runMoves cf v ms St.init).isSome = true) :
    Reach cf v ((runMoves cf v ms St.init).getD St.init) := by
  cases hr : runMoves cf v ms St.init with
  | none => rw [hr] at h; cases h
  | some s => exact runMoves_reach cf v ms St.init s .init hr

/-! ### Variant (c): two producers in different orders -/

/-- Channel 0 delivers 1, 0; channel 1 delivers 0, 1 (e.g. two producers with pools). -/
def cfPC : Cfg :=
  { C := 2, N := 2, ord := fun c => if c = 0 then [1, 0] else [0, 1], cap := 2, slots := 2,
    S := 1, K := 1, ordered := false, ready := false }

def msPC : List Move := [.send 0, .send 0, .send 1, .send 1, .read 0, .read 1]

def stPC : St := (runMoves cfPC .perChan msPC St.init).getD St.init

/-- **Variant (c) deadlocks**: each channel holds one part (its limit `K = 1`) in a slot that
needs the other channel's head. -/
theorem ce_perChan : Reach cfPC .perChan stPC ∧ Dead cfPC .perChan stPC ∧ ¬ Final cfPC stPC :=
  ⟨reach_of_runMoves cfPC (by decide), dead_of_deadB cfPC (by decide), by decide⟩

/-- From that state dev, variant (a) and `perChanMatch` all move. -/
theorem ce_perChan_others :
    deadB cfPC .dev stPC = false ∧ deadB cfPC .stopAll stPC = false ∧
      deadB cfPC .perChanMatch stPC = false := by decide

/-- Variant (a) takes the same moves and then finishes. -/
theorem ce_perChan_stopAll_final :
    ((runMoves cfPC .stopAll (msPC ++ [.read 0, .dispatch 0, .finish 0, .read 1, .dispatch 1,
      .finish 1]) St.init).map (finalB cfPC)) = some true := by decide

/-! ### `perChanMatch`: the exemption does not save it -/

def cfPCM : Cfg :=
  { C := 2, N := 3, ord := fun c => if c = 0 then [0, 1, 2] else [2, 1, 0], cap := 1, slots := 3,
    S := 1, K := 1, ordered := false, ready := false }

def msPCM : List Move := [.send 0, .send 1, .read 0, .read 1, .send 0, .send 1]

def stPCM : St := (runMoves cfPCM .perChanMatch msPCM St.init).getD St.init

/-- Both heads are timeslice 1, which has no slot, and both channels are at their limit. -/
theorem ce_perChanMatch :
    Reach cfPCM .perChanMatch stPCM ∧ Dead cfPCM .perChanMatch stPCM ∧ ¬ Final cfPCM stPCM :=
  ⟨reach_of_runMoves cfPCM (by decide), dead_of_deadB cfPCM (by decide), by decide⟩

theorem ce_perChanMatch_stopAll_final :
    ((runMoves cfPCM .stopAll (msPCM ++ [.read 0, .read 1, .dispatch 1, .finish 1, .send 0,
      .send 1, .read 0, .dispatch 2, .finish 2, .read 1, .dispatch 0, .finish 0])
      St.init).map (finalB cfPCM)) = some true := by decide

/-! ### Counting complete slots under an ordered policy -/

/-- One channel delivering 1, 0 to a `consumeWhenAllOrdered` device; the gate counts
complete slots. -/
def cfOrd : Cfg :=
  { C := 1, N := 2, ord := fun _ => [1, 0], cap := 1, slots := 2, S := 1, K := 1,
    ordered := true, ready := false }

def msOrd : List Move := [.send 0, .read 0, .send 0]

def stOrd (v : Var) : St := (runMoves cfOrd v msOrd St.init).getD St.init

/-- **Counting complete slots deadlocks** variants (a) and (b): timeslice 1 is complete but
`Retry`, it fills the count, and 0 is never read. -/
theorem ce_ordered (v : Var) (hv : v = .stopAll ∨ v = .stopMatch) :
    Reach cfOrd v (stOrd v) ∧ Dead cfOrd v (stOrd v) ∧ ¬ Final cfOrd (stOrd v) := by
  rcases hv with rfl | rfl
  · exact ⟨reach_of_runMoves cfOrd (by decide), dead_of_deadB cfOrd (by decide), by decide⟩
  · exact ⟨reach_of_runMoves cfOrd (by decide), dead_of_deadB cfOrd (by decide), by decide⟩

/-- Dev moves on from there; so does variant (a) counting ready slots, and it finishes. -/
theorem ce_ordered_ready :
    deadB cfOrd .dev (stOrd .stopAll) = false ∧
      ((runMoves { cfOrd with ready := true } .stopAll
        (msOrd ++ [.read 0, .dispatch 0, .finish 0, .dispatch 1, .finish 1]) St.init).map
        (finalB cfOrd)) = some true := by decide

/-! ### Dev's own requirement: enough slots for the reordering -/

def cfSlots : Cfg :=
  { C := 2, N := 2, ord := fun c => if c = 0 then [0, 1] else [1, 0], cap := 2, slots := 1,
    S := 1, K := 1, ordered := false, ready := false }

def stSlots : St :=
  (runMoves cfSlots .dev [.send 0, .send 0, .send 1, .send 1, .read 0] St.init).getD St.init

/-- Pre-existing (not the gate's): one slot, channel 1 delivers 1 first; dev deadlocks. By
`stop_dead_dev` the gated variants (a) and (b) deadlock only in such states. -/
theorem ce_dev_slots : Reach cfSlots .dev stSlots ∧ Dead cfSlots .dev stSlots ∧ ¬ Final cfSlots stSlots :=
  ⟨reach_of_runMoves cfSlots (by decide), dead_of_deadB cfSlots (by decide), by decide⟩

/-! ### Memory: variant (b) and dev exceed `K` -/

/-- Two channels in the same order; channel 0 runs 3 ahead. -/
def cfMem : Cfg :=
  { C := 2, N := 3, ord := fun _ => [0, 1, 2], cap := 3, slots := 3, S := 1, K := 1,
    ordered := false, ready := false }

def msMem : List Move :=
  [.send 0, .send 0, .send 0, .read 0, .read 0, .read 0, .send 1, .send 1, .send 1,
    .read 1, .read 1, .read 1]

/-- **Variant (b) loses the bound**: 3 complete slots wait with `K = 1`. -/
theorem mem_stopMatch :
    ((runMoves cfMem .stopMatch msMem St.init).map (nComplete cfMem)) = some 3 := by decide

theorem mem_dev : ((runMoves cfMem .dev msMem St.init).map (nComplete cfMem)) = some 3 := by
  decide

/-- Variant (a) stops at the second read of channel 1. -/
theorem mem_stopAll : (runMoves cfMem .stopAll msMem St.init).isNone = true := by decide

end DPL.RP
