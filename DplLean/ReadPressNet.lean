import DplLean.ReadPress

/-!
# Stop reading while K slots wait, in a workflow (O2 dev 10e621402a6d)

`ReadPress` analysed readpress's gate on one device and assumed that the downstream
eventually accepts every output. Here every device of a workflow runs the gate: a finite
DAG of devices connected by FIFO channels of capacity `cap`.

## The model

Nodes `0 … nN-1` in topological order: channel `e` goes from `prod e` to `cons e` with
`prod e < cons e` (`WF`). A node is

* a **source** (`src n = some o`; the AOD reader, or any device without inputs, which is
  not gated): it emits the timeslices in the order `o` into all its output channels, then
  its end of stream;
* a **device**: a relayer of `slots n` slots (`pipelineLength`, DefaultsHelpers.cxx:37)
  fed by its input channels, `S n` streams, and readpress's gate (variant (a) of
  `ReadPress`, counting ready slots, `K n`).

Moves:

* `read e`: the consumer of `e` receives the head of `e`. Data of timeslice `t` goes into
  the slot of `t` if open, else into a free slot, else stays (the relayer's `Wait`,
  DataRelayer.cxx:710-722, kept by `handleData`, DataProcessingDevice.cxx:2165). With the
  gate on (`g = true`) a device receives only while it has fewer than `K` ready slots, on
  every channel (it stops the `Receive`, DataProcessingDevice.cxx:1708). The end-of-stream
  marker is gated too unless `eosGate = false` (a control-message exemption).
* `dispatch n t`: a complete slot starts on a free stream (`CompletionPolicyHelpers::consumeWhenAll`
  without sporadic inputs; unordered: complete = ready).
* `finish n t`: the computation ends and sends its output on **every** output channel at
  once; it **blocks while any output channel is full** (the sends of
  `DataProcessingHelpers::drainOutbound` block on a full FairMQ socket). A sink has no output
  channel and always finishes.
* `emit n`: a source emits its next timeslice on all its outputs, blocking likewise.
* `eos n`: a source that emitted everything, or a device that read the end of stream on
  every input and holds no slot and no computation, sends its end of stream on every
  output (blocking likewise): the drain of `DataProcessingDevice::doHousekeeping` at end of stream,
  then `sendEndOfStream` on every output channel (DataProcessingDevice.cxx:1799-1862),
  queued behind the data in the outbound queue.

Modelling choices (the simplest faithful ones):

* A finish or an emission sends to all output channels **atomically** when all have
  room; FairMQ sends channel after channel and can block half-way (see "not modelled").
* Each timeslice yields one message per output channel; one read relays one message.
* Every source emits every timeslice `< N` (any order); timeslices are global (an output
  of timeslice `t` belongs to timeslice `t` downstream).

## Results

Liveness:

* **`net_dead_final`** (gated, `g = true`, or dev, `g = false`): with `cap ≥ 1`, every
  device `S ≥ 1` and `K ≥ 1`, and a relayer that never has to refuse (`slots n ≥ N`), every
  reachable dead state is the end: every device dispatched every timeslice and sent its
  end of stream, every channel is empty and its end of stream read. Any DAG — chains
  (reader → spawner → task), fan-out (a reader feeding many tasks, blocking while any of
  their channels is full), fan-in, the diamond with branches delivering in different
  orders or one branch far behind — any source orders, end of stream gated or exempt.
  The proof is the reverse topological induction (`drain_down`: in a dead state the
  consumers of a device have empty input channels, so the device can finish, so it runs
  nothing and has no ready slot, so its gate is open and its own input channels are
  empty) followed by the forward one (`done_up`: producers that sent everything leave
  every slot of their consumer complete, so it dispatched everything and sent its end of
  stream).
* **`net_dead_final_noWait`**: the same for the gated network under the weaker hypothesis
  that no state *dev* reaches has a channel head its consumer's relayer refuses
  (`NoWaitAt`). The gate itself never causes a dead state; only the relayer's `Wait` does,
  and dev's reachable states include the gated ones (`reach_dev`).
* **`net_live`**, **`net_live_noWait`**: every move decreases `measure` (`step_dec`), so
  every run from the start that does not stop while a move is enabled (`Progress`) reaches
  the end (`live_of_no_deadlock`).
* Where the relayer must refuse (`slots < N` and channels in different orders) dev
  deadlocks too (`ce_slots`, both variants; `ReadPress.ce_dev_slots`). Whether the gate can
  add a deadlock in a network whose dev only waits transiently is not mechanised; an
  exhaustive search of small networks (see the leandag report) found none.

End of stream: the marker travels behind the data on its channel, so gating it costs
nothing — `net_dead_final` holds with `eosGate` true or false. The gate delays it while a
ready slot waits (`eos_held`; `eos_exempt` without the gate) and lets it through once the
slot is dispatched (`eos_after_dispatch`). No exemption of control messages is needed for
liveness. What is needed is that the gate counts only slots that can be dispatched now
(`ReadPress.ce_ordered`), and that a device sends its end of stream after its last output
on the same channels (FIFO). The same holds for the oldest-possible-timeslice messages,
which are not modelled: `consumeWhenAll` answers `Retry` for a slot whose sporadic input is
missing until the oldest possible timeslice passes it, and that news arrives on the input
channels. Counting such `Retry` slots would hold back the very message that releases them
(the shape of `ReadPress.ce_ordered`); counting only `Consume`/`Process` slots does not.

Memory (`g = true`, unordered policy):

* `MemInv` (`reach_memInv`): at most `cap` messages per channel, `slots` occupied slots
  and `S` computations per device, and at most `K` ready slots per device with inputs.
* **`device_bound`**: what a device holds for its inputs — in its input channels, in its
  slots, on its streams — is at most `|ins|·cap + K + incomplete + S` timeslices, with
  `occupied ≤ slots`. Incomplete slots (a fan-in whose branches are at different points,
  the joiner of the diamond) are bounded only by `slots`: the gate does not count them.
* **`edge_bound`**: a single-input device (reader → consumer, spawner → task) holds at
  most `cap + K + S` (`ReadPress.single_bound` inside the workflow).
* **`fanout_bound`**: a producer's timeslice stays in memory while any consumer holds it
  (channel, slot or stream); with `F` single-input consumers at most `F·(cap + K + S)`
  timeslices are held. The reader's quota (`RateShm.shm_bound`; 64 timeslices and
  2000 MB by default, ArrowSupport.cxx:561-572) is the binding bound once
  `F·(cap + K + S)` timeslices of the reader exceed it: with FairMQ's buffers of 4 on each
  side (`cap ≈ 8`, WorkflowCustomizationHelpers.cxx:74-75) and `K = S = 1`, from about 7
  consumers of the reader on.

Scenarios: `dia_final` (the diamond with one branch reordering and the other lagging
reaches the end, gated), `dia_gate_closed`, `dia_blocks` (the reader blocks on its full
channel to the lagging branch), `chain_dev` / `chain_gated` (dev relays ahead into slots,
the gate leaves the data in the producer's channel).

## Not modelled

* FairMQ sends channel by channel and can block half-way through a fan-out; here a send
  waits until every output channel has room and then goes to all at once. The proof of
  `net_dead_final` goes through for partial sends (a device whose output channels are all
  empty can complete any partial send), but it is not mechanised for them.
* Ordered completion (`consumeWhenAllOrdered`), timers, conditions, sporadic inputs,
  oldest-possible-timeslice messages, `DropAncient`/`DropRecent`, the `balancingInputs`
  suspension; several data processors per device; one output message per timeslice per
  channel (no multi-timeslice multiparts); the rate limiter (sources are always ready).
-/

namespace DPL.RPN
open DPL
open DPL.RP (cnt cnt_le_self cnt_mono cnt_congr cnt_zero_of cnt_pos cnt_one_more cnt_set
  sumTo)

/-! ## The network -/

inductive Msg
  | data (t : Nat)
  | eos
deriving DecidableEq, Repr

/-- Nodes, timeslices, sources and their orders, channels `(producer, consumer)`, socket
capacity, per device slots, streams and `K`, and whether the gate holds back the end of
stream. -/
structure NCfg where
  nN : Nat
  N : Nat
  src : Nat → Option (List Nat)
  edges : List (Nat × Nat)
  cap : Nat
  slots : Nat → Nat
  S : Nat → Nat
  K : Nat → Nat
  eosGate : Bool

/-- Channel contents; per channel the timeslices relayed and whether the end of stream was
read; per node the timeslices dispatched and running, how far a source emitted, and
whether the node sent its end of stream. -/
structure NSt where
  q : Nat → List Msg
  rcv : Nat → Nat → Bool
  eosR : Nat → Bool
  disp : Nat → Nat → Bool
  run : Nat → Nat → Bool
  pos : Nat → Nat
  eosS : Nat → Bool

def NSt.init : NSt :=
  ⟨fun _ => [], fun _ _ => false, fun _ => false, fun _ _ => false, fun _ _ => false,
    fun _ => 0, fun _ => false⟩

def upd2 (f : Nat → Nat → Bool) (i j : Nat) (b : Bool) : Nat → Nat → Bool :=
  upd f i (upd (f i) j b)

theorem upd2_apply (f : Nat → Nat → Bool) (i j : Nat) (b : Bool) (i' j' : Nat) :
    upd2 f i j b i' j' = if i' = i ∧ j' = j then b else f i' j' := by
  by_cases h1 : i' = i <;> by_cases h2 : j' = j <;> simp [upd2, upd, h1, h2]

variable (cf : NCfg)

def nE : Nat := cf.edges.length
def prod (e : Nat) : Nat := (cf.edges.getD e (0, 0)).1
def cons (e : Nat) : Nat := (cf.edges.getD e (0, 0)).2
def outs (n : Nat) : List Nat := (List.range (nE cf)).filter (fun e => prod cf e == n)
def ins (n : Nat) : List Nat := (List.range (nE cf)).filter (fun e => cons cf e == n)

theorem mem_outs {n e : Nat} : e ∈ outs cf n ↔ e < nE cf ∧ prod cf e = n := by
  simp [outs]

theorem mem_ins {n e : Nat} : e ∈ ins cf n ↔ e < nE cf ∧ cons cf e = n := by
  simp [ins]

def inSlot (s : NSt) (n t : Nat) : Bool := (ins cf n).any (fun e => s.rcv e t) && !s.disp n t
def complete (s : NSt) (n t : Nat) : Bool := (ins cf n).all (fun e => s.rcv e t) && !s.disp n t
def nReady (s : NSt) (n : Nat) : Nat := cnt (complete cf s n) cf.N
def occupied (s : NSt) (n : Nat) : Nat := cnt (inSlot cf s n) cf.N
def nIncomplete (s : NSt) (n : Nat) : Nat :=
  cnt (fun t => inSlot cf s n t && !complete cf s n t) cf.N
def nRun (s : NSt) (n : Nat) : Nat := cnt (s.run n) cf.N

/-- readpress's gate, variant (a): with `g`, receive only below `K` ready slots. -/
def gate (g : Bool) (s : NSt) (n : Nat) : Bool := !g || decide (nReady cf s n < cf.K n)

/-- Every output channel has room. -/
def room (s : NSt) (n : Nat) : Bool := (outs cf n).all (fun e => decide ((s.q e).length < cf.cap))

/-- Send `m` on every output channel of `n`. -/
def push (s : NSt) (n : Nat) (m : Msg) : Nat → List Msg :=
  fun e => if (outs cf n).contains e then s.q e ++ [m] else s.q e

/-- Ready to send the end of stream. -/
def drained (s : NSt) (n : Nat) : Bool :=
  match cf.src n with
  | some o => decide (o.length ≤ s.pos n)
  | none => (ins cf n).all s.eosR && decide (occupied cf s n = 0) && decide (nRun cf s n = 0)

inductive NMove
  | emit (n : Nat)
  | eos (n : Nat)
  | read (e : Nat)
  | dispatch (n t : Nat)
  | finish (n t : Nat)
deriving DecidableEq, Repr

def exec (g : Bool) : NMove → NSt → Option NSt
  | .emit n, s =>
    match cf.src n with
    | none => none
    | some o =>
      match o[s.pos n]? with
      | none => none
      | some t =>
        if n < cf.nN ∧ room cf s n = true then
          some { s with q := push cf s n (.data t), pos := upd s.pos n (s.pos n + 1) }
        else none
  | .eos n, s =>
    if n < cf.nN ∧ s.eosS n = false ∧ room cf s n = true ∧ drained cf s n = true then
      some { s with q := push cf s n .eos, eosS := upd s.eosS n true }
    else none
  | .read e, s =>
    if e < nE cf then
      match s.q e with
      | [] => none
      | .data t :: rest =>
        if (inSlot cf s (cons cf e) t || decide (occupied cf s (cons cf e) < cf.slots (cons cf e)))
            && gate cf g s (cons cf e) then
          some { s with q := upd s.q e rest, rcv := upd2 s.rcv e t true }
        else none
      | .eos :: rest =>
        if (!cf.eosGate || gate cf g s (cons cf e)) then
          some { s with q := upd s.q e rest, eosR := upd s.eosR e true }
        else none
    else none
  | .dispatch n t, s =>
    if n < cf.nN ∧ cf.src n = none ∧ t < cf.N ∧ complete cf s n t = true ∧ nRun cf s n < cf.S n then
      some { s with disp := upd2 s.disp n t true, run := upd2 s.run n t true }
    else none
  | .finish n t, s =>
    if n < cf.nN ∧ t < cf.N ∧ s.run n t = true ∧ room cf s n = true then
      some { s with q := push cf s n (.data t), run := upd2 s.run n t false }
    else none

inductive Reach (g : Bool) : NSt → Prop
  | init : Reach g NSt.init
  | step {s s' : NSt} (m : NMove) : Reach g s → exec cf g m s = some s' → Reach g s'

def Dead (g : Bool) (s : NSt) : Prop := ∀ m, exec cf g m s = none

/-- A node is done: it sent its end of stream, and a device dispatched every timeslice
and runs nothing. -/
def doneB (s : NSt) (n : Nat) : Bool :=
  s.eosS n && (match cf.src n with
    | some _ => true
    | none => (List.range cf.N).all (fun t => s.disp n t && !s.run n t))

def finalB (s : NSt) : Bool :=
  (List.range cf.nN).all (doneB cf s) &&
    (List.range (nE cf)).all (fun e => (s.q e).isEmpty && s.eosR e)

def Final (s : NSt) : Prop := finalB cf s = true

instance (s : NSt) : Decidable (Final cf s) := inferInstanceAs (Decidable (finalB cf s = true))

/-- Channels go forward between nodes, into devices. -/
def WF : Prop := ∀ e < nE cf, prod cf e < cons cf e ∧ cons cf e < cf.nN ∧ cf.src (cons cf e) = none

/-- Every source emits every timeslice `< N`, and only those. -/
def SrcOK : Prop := ∀ n o, cf.src n = some o → (∀ t < cf.N, t ∈ o) ∧ (∀ t ∈ o, t < cf.N)

/-! ## The gate only removes moves -/

theorem exec_dev {g : Bool} {m : NMove} {s s' : NSt} (h : exec cf g m s = some s') :
    exec cf false m s = some s' := by
  cases m with
  | read e =>
    simp only [exec] at h ⊢
    split at h
    · rename_i he; simp only [he, ite_true]
      revert h
      cases s.q e with
      | nil => intro h; exact h
      | cons m rest =>
        cases m with
        | data t =>
          intro h; simp only at h ⊢
          split at h
          · rename_i hg; simp only [Bool.and_eq_true] at hg; simpa [gate, hg.1] using h
          · cases h
        | eos => intro h; simp only at h ⊢; split at h
                 · simpa [gate] using h
                 · cases h
    · cases h
  | _ => exact h

theorem reach_dev {g : Bool} {s : NSt} (h : Reach cf g s) : Reach cf false s := by
  induction h with
  | init => exact .init
  | step m _ he ih => exact .step m ih (exec_dev cf he)

/-! ## Helpers -/

theorem mem_push {s : NSt} {n e : Nat} {m m' : Msg} :
    m' ∈ push cf s n m e ↔ m' ∈ s.q e ∨ (e ∈ outs cf n ∧ m' = m) := by
  unfold push
  by_cases h : e ∈ outs cf n
  · simp only [List.contains_iff_mem, h, ite_true, List.mem_append, List.mem_singleton]
    simp
  · have : (outs cf n).contains e = false := by simpa using h
    simp only [this, Bool.false_eq_true, ite_false]
    exact ⟨Or.inl, fun h' => h'.elim id (fun h2 => absurd h2.1 h)⟩

theorem push_sub {s : NSt} {n e : Nat} {m m' : Msg} (h : m' ∈ s.q e) : m' ∈ push cf s n m e :=
  (mem_push cf).2 (Or.inl h)

theorem push_new {s : NSt} {n e : Nat} {m : Msg} (he : e < nE cf) (hp : prod cf e = n) :
    m ∈ push cf s n m e :=
  (mem_push cf).2 (Or.inr ⟨(mem_outs cf).2 ⟨he, hp⟩, rfl⟩)

theorem push_length {s : NSt} {n e : Nat} {m : Msg} :
    (push cf s n m e).length = (s.q e).length + (if e ∈ outs cf n then 1 else 0) := by
  unfold push
  by_cases h : e ∈ outs cf n
  · simp [h]
  · have : (outs cf n).contains e = false := by simpa using h
    simp [h]

theorem cnt_lt_of_false {p : Nat → Bool} {t : Nat} (hp : p t = false) :
    ∀ n, t < n → cnt p n < n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [cnt]
    by_cases hn : t = n
    · subst hn; have := cnt_le_self p t; simp [hp]; omega
    · have := cnt_lt_of_false hp n (by omega); split <;> omega

theorem cnt_pos_of {p : Nat → Bool} {t : Nat} (hp : p t = true) :
    ∀ n, t < n → 0 < cnt p n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [cnt]
    by_cases hn : t = n
    · subst hn; simp [hp]
    · have := cnt_pos_of hp n (by omega); omega

theorem cnt_zero_false {p : Nat → Bool} {n : Nat} (h : cnt p n = 0) {t : Nat} (ht : t < n) :
    p t = false := by
  cases hp : p t
  · rfl
  · have := cnt_pos_of hp n ht; omega

/-- Node `n` has output timeslice `t`: a source emitted it, a device finished it. -/
def out (s : NSt) (n t : Nat) : Bool :=
  match cf.src n with
  | some o => (o.take (s.pos n)).contains t
  | none => s.disp n t && !s.run n t

theorem out_congr {s s' : NSt} {p : Nat} (hpos : s'.pos p = s.pos p) (hd : s'.disp p = s.disp p)
    (hr : s'.run p = s.run p) (t : Nat) : out cf s' p t = out cf s p t := by
  unfold out; rw [hpos, hd, hr]

/-! ## The invariant -/

structure Inv (s : NSt) : Prop where
  chan : ∀ e < nE cf, ∀ t, out cf s (prod cf e) t = true → s.rcv e t = true ∨ Msg.data t ∈ s.q e
  chanEos : ∀ e < nE cf, s.eosS (prod cf e) = true → s.eosR e = true ∨ Msg.eos ∈ s.q e
  run_disp : ∀ n t, s.run n t = true → s.disp n t = true ∧ cf.src n = none
  data_lt : ∀ e t, Msg.data t ∈ s.q e → t < cf.N

theorem inv_init : Inv cf NSt.init where
  chan e _ t h := by
    simp only [out, NSt.init] at h; split at h <;> simp at h
  chanEos e _ h := by simp [NSt.init] at h
  run_disp n t h := by simp [NSt.init] at h
  data_lt e t h := by simp [NSt.init] at h

theorem inv_step (hsrc : SrcOK cf) {g : Bool} {m : NMove} {s s' : NSt} (hi : Inv cf s)
    (h : exec cf g m s = some s') : Inv cf s' := by
  cases m with
  | emit n =>
    simp only [exec] at h
    split at h
    · cases h
    · rename_i o ho
      split at h
      · cases h
      · rename_i t ht
        split at h
        · cases h
          have hto : t ∈ o := List.mem_of_getElem? ht
          refine ⟨fun e he t' hout => ?_, fun e he h' => ?_, hi.run_disp, fun e t' h' => ?_⟩
          · by_cases hp : prod cf e = n
            · have hout' := hout
              simp only [out, hp, ho] at hout'
              simp only [upd_same, List.contains_iff_mem] at hout'
              rw [List.take_add_one, ht] at hout'
              simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hout'
              rcases hout' with h1 | h1
              · have : out cf s (prod cf e) t' = true := by
                  simp only [out, hp, ho, List.contains_iff_mem]; exact h1
                rcases hi.chan e he t' this with h2 | h2
                · exact Or.inl h2
                · exact Or.inr (push_sub cf h2)
              · subst h1; exact Or.inr (push_new cf he hp)
            · have := out_congr cf (s := s) (s' := { s with q := push cf s n (.data t), pos := upd s.pos n (s.pos n + 1) })
                (p := prod cf e) (by simp [upd, hp]) rfl rfl t'
              rw [this] at hout
              rcases hi.chan e he t' hout with h2 | h2
              · exact Or.inl h2
              · exact Or.inr (push_sub cf h2)
          · rcases hi.chanEos e he h' with h2 | h2
            · exact Or.inl h2
            · exact Or.inr (push_sub cf h2)
          · rcases (mem_push cf).1 h' with h2 | ⟨_, h2⟩
            · exact hi.data_lt e t' h2
            · cases h2; exact (hsrc n o ho).2 _ hto
        · cases h
  | eos n =>
    simp only [exec] at h
    split at h
    · cases h
      refine ⟨fun e he t' hout => ?_, fun e he h' => ?_, hi.run_disp, fun e t' h' => ?_⟩
      · rcases hi.chan e he t' hout with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (push_sub cf h2)
      · by_cases hp : prod cf e = n
        · exact Or.inr (push_new cf he hp)
        · simp only [upd, hp, ite_false] at h'
          rcases hi.chanEos e he h' with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (push_sub cf h2)
      · rcases (mem_push cf).1 h' with h2 | ⟨_, h2⟩
        · exact hi.data_lt e t' h2
        · cases h2
    · cases h
  | read e0 =>
    simp only [exec] at h
    split at h
    · split at h
      · cases h
      · rename_i t rest hq
        split at h
        · cases h
          refine ⟨fun e he t' hout => ?_, fun e he h' => ?_, hi.run_disp, fun e t' h' => ?_⟩
          · rcases hi.chan e he t' hout with h2 | h2
            · left; show upd2 s.rcv e0 t true e t' = true; rw [upd2_apply]; split <;> simp_all
            · by_cases he0 : e = e0
              · subst he0; rw [hq] at h2
                rcases List.mem_cons.1 h2 with h3 | h3
                · cases h3; left; simp [upd2_apply]
                · right; simpa [upd] using h3
              · right; simpa [upd, he0] using h2
          · rcases hi.chanEos e he h' with h2 | h2
            · exact Or.inl h2
            · by_cases he0 : e = e0
              · subst he0; rw [hq] at h2
                rcases List.mem_cons.1 h2 with h3 | h3
                · cases h3
                · right; simpa [upd] using h3
              · right; simpa [upd, he0] using h2
          · simp only [upd] at h'; split at h'
            · rename_i he0; subst he0; exact hi.data_lt _ t' (by rw [hq]; exact List.mem_cons_of_mem _ h')
            · exact hi.data_lt e t' h'
        · cases h
      · rename_i rest hq
        split at h
        · cases h
          refine ⟨fun e he t' hout => ?_, fun e he h' => ?_, hi.run_disp, fun e t' h' => ?_⟩
          · rcases hi.chan e he t' hout with h2 | h2
            · exact Or.inl h2
            · by_cases he0 : e = e0
              · subst he0; rw [hq] at h2
                rcases List.mem_cons.1 h2 with h3 | h3
                · cases h3
                · right; simpa [upd] using h3
              · right; simpa [upd, he0] using h2
          · by_cases he0 : e = e0
            · subst he0; left; simp
            · rcases hi.chanEos e he h' with h2 | h2
              · left; simpa [upd, he0] using h2
              · right; simpa [upd, he0] using h2
          · simp only [upd] at h'; split at h'
            · rename_i he0; subst he0; exact hi.data_lt _ t' (by rw [hq]; exact List.mem_cons_of_mem _ h')
            · exact hi.data_lt e t' h'
        · cases h
    · cases h
  | dispatch n t =>
    simp only [exec] at h
    split at h
    · rename_i hc; cases h
      obtain ⟨_, hsn, _, _, _⟩ := hc
      refine ⟨fun e he t' hout => ?_, hi.chanEos, fun n' t' h' => ?_, hi.data_lt⟩
      · by_cases hnt : prod cf e = n ∧ t' = t
        · obtain ⟨hp, rfl⟩ := hnt
          simp [out, hp, hsn, upd2_apply] at hout
        · have : out cf { s with disp := upd2 s.disp n t true, run := upd2 s.run n t true }
              (prod cf e) t' = out cf s (prod cf e) t' := by
            unfold out; split
            · rfl
            · simp only [upd2_apply, hnt, ite_false]
          rw [this] at hout; exact hi.chan e he t' hout
      · simp only [upd2_apply] at h' ⊢
        split at h'
        · rename_i hh; obtain ⟨rfl, rfl⟩ := hh; simp [hsn]
        · rename_i hh; simp only [hh, ite_false]; exact hi.run_disp n' t' h'
    · cases h
  | finish n t =>
    simp only [exec] at h
    split at h
    · rename_i hc; cases h
      obtain ⟨_, _, hr, _⟩ := hc
      obtain ⟨hdn, hsn⟩ := hi.run_disp n t hr
      refine ⟨fun e he t' hout => ?_, fun e he h' => ?_, fun n' t' h' => ?_, fun e t' h' => ?_⟩
      · by_cases hnt : prod cf e = n ∧ t' = t
        · obtain ⟨hp, rfl⟩ := hnt
          exact Or.inr (push_new cf he hp)
        · have : out cf { s with q := push cf s n (.data t), run := upd2 s.run n t false }
              (prod cf e) t' = out cf s (prod cf e) t' := by
            unfold out; split
            · rfl
            · simp only [upd2_apply, hnt, ite_false]
          rw [this] at hout
          rcases hi.chan e he t' hout with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (push_sub cf h2)
      · rcases hi.chanEos e he h' with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (push_sub cf h2)
      · simp only [upd2_apply] at h'
        split at h'
        · cases h'
        · exact hi.run_disp n' t' h'
      · rcases (mem_push cf).1 h' with h2 | ⟨_, h2⟩
        · exact hi.data_lt e t' h2
        · cases h2; assumption
    · cases h

theorem reach_inv (hsrc : SrcOK cf) {g : Bool} {s : NSt} (h : Reach cf g s) : Inv cf s := by
  induction h with
  | init => exact inv_init cf
  | step m _ he ih => exact inv_step cf hsrc ih he

/-- What the forward induction shows: the node sent its end of stream, a source emitted
everything and a device dispatched and finished every timeslice. -/
def Done (cf : NCfg) (s : NSt) (n : Nat) : Prop :=
  s.eosS n = true ∧ (∀ o, cf.src n = some o → o.length ≤ s.pos n) ∧
    (cf.src n = none → ∀ t < cf.N, s.disp n t = true ∧ s.run n t = false)

theorem out_of_done {cf : NCfg} {s : NSt} (hsrc : SrcOK cf) {p : Nat} (h : Done cf s p) {t : Nat} (ht : t < cf.N) :
    out cf s p t = true := by
  unfold out
  split
  · rename_i o ho
    rw [List.take_of_length_le (h.2.1 o ho)]
    simpa using (hsrc p o ho).1 t ht
  · rename_i ho
    obtain ⟨h1, h2⟩ := h.2.2 ho t ht
    simp [h1, h2]

/-! ## Dead states: the reverse topological induction -/

/-- The relayer of the consumer of every channel accepts its head: the head's slot is
open or a slot is free (no `Wait`). -/
def NoWaitAt (s : NSt) : Prop :=
  ∀ e < nE cf, ∀ t rest, s.q e = .data t :: rest →
    (inSlot cf s (cons cf e) t || decide (occupied cf s (cons cf e) < cf.slots (cons cf e))) = true

/-- With `slots ≥ N` the relayer never waits. -/
theorem noWait_of_slots (hslots : ∀ n, cf.N ≤ cf.slots n) {s : NSt} (hi : Inv cf s) :
    NoWaitAt cf s := by
  intro e _ t rest hq
  have htN := hi.data_lt e t (by rw [hq]; exact List.mem_cons_self ..)
  cases hin : inSlot cf s (cons cf e) t
  · have := cnt_lt_of_false hin cf.N htN; have := hslots (cons cf e)
    simp only [Bool.false_or]; exact decide_eq_true (by unfold occupied; omega)
  · rfl

section Dead
variable {cf}
variable {g : Bool} {s : NSt} (hwf : WF cf) (hcap : 1 ≤ cf.cap)
  (hS : ∀ n, cf.src n = none → 1 ≤ cf.S n) (hK : ∀ n, 1 ≤ cf.K n)
  (hslots : NoWaitAt cf s) (hd : Dead cf g s)
include hwf hcap hS hK hslots hd

/-- What the reverse induction shows for node `n`: its input channels are empty, it runs
nothing and (a device) has no ready slot. -/
def Drained (cf : NCfg) (s : NSt) (n : Nat) : Prop :=
  (∀ e ∈ ins cf n, s.q e = []) ∧ nRun cf s n = 0 ∧ (cf.src n = none → nReady cf s n = 0)

theorem drain_step (n : Nat) (hn : n < cf.nN)
    (ih : ∀ m, n < m → m < cf.nN → Drained cf s m) : Drained cf s n := by
  have hroom : room cf s n = true := by
    simp only [room, List.all_eq_true, decide_eq_true_eq]
    intro e he
    obtain ⟨he1, hp⟩ := (mem_outs cf).1 he
    obtain ⟨h1, h2, _⟩ := hwf e he1
    have := (ih (cons cf e) (by omega) h2).1 e ((mem_ins cf).2 ⟨he1, rfl⟩)
    rw [this]; simp; omega
  have hrun : nRun cf s n = 0 := cnt_zero_of _ (fun t ht => by
    cases hr : s.run n t
    · rfl
    · exfalso; have := hd (.finish n t); simp [exec, hn, ht, hr, hroom] at this)
  have hready : cf.src n = none → nReady cf s n = 0 := fun hsn => cnt_zero_of _ (fun t ht => by
    cases hc : complete cf s n t
    · rfl
    · exfalso; have := hd (.dispatch n t)
      have h1 := hS n hsn
      simp [exec, hn, hsn, ht, hc, hrun] at this; omega)
  refine ⟨fun e he => ?_, hrun, hready⟩
  obtain ⟨he1, hc⟩ := (mem_ins cf).1 he
  obtain ⟨_, _, hsn⟩ := hwf e he1
  rw [hc] at hsn
  have hgate : gate cf g s n = true := by
    have := hready hsn; have := hK n; simp [gate]; omega
  have hd' := hd (.read e)
  cases hq : s.q e with
  | nil => rfl
  | cons m rest =>
    exfalso
    cases m with
    | data t =>
      have hroom' : (inSlot cf s n t || decide (occupied cf s n < cf.slots n)) = true := by
        have := hslots e he1 t rest hq; rwa [hc] at this
      simp only [exec, he1, ite_true, hq, hc, hroom', hgate, Bool.and_self] at hd'
      simp at hd'
    | eos =>
      simp only [exec, he1, ite_true, hq, hc, hgate, Bool.or_true] at hd'
      simp at hd'

theorem drain_down : ∀ n, n < cf.nN → Drained cf s n := by
  have key : ∀ k n, n < cf.nN → cf.nN - n ≤ k → Drained cf s n := by
    intro k
    induction k with
    | zero => intro n hn hk; omega
    | succ k ih =>
      intro n hn hk
      exact drain_step hwf hcap hS hK hslots hd n hn
        (fun m hm hm' => ih m hm' (by omega))
  exact fun n hn => key _ n hn (Nat.le_refl _)

theorem done_step (hi : Inv cf s) (hsrc : SrcOK cf) (n : Nat) (hn : n < cf.nN)
    (ih : ∀ m, m < n → Done cf s m) : Done cf s n := by
  obtain ⟨hempty, hrun, hready⟩ := drain_down hwf hcap hS hK hslots hd n hn
  have hroom : room cf s n = true := by
    simp only [room, List.all_eq_true, decide_eq_true_eq]
    intro e he
    obtain ⟨he1, hp⟩ := (mem_outs cf).1 he
    obtain ⟨h1, h2, _⟩ := hwf e he1
    have := (drain_down hwf hcap hS hK hslots hd (cons cf e) h2).1 e
      ((mem_ins cf).2 ⟨he1, rfl⟩)
    rw [this]; simp; omega
  cases hsn : cf.src n with
  | some o =>
    have hpos : o.length ≤ s.pos n := by
      apply Classical.byContradiction; intro hlt
      have hlt' : s.pos n < o.length := by omega
      have := hd (.emit n)
      simp only [exec, hsn] at this
      rw [List.getElem?_eq_getElem hlt'] at this
      simp [hn, hroom] at this
    refine ⟨?_, (fun o' ho' => by rw [hsn] at ho'; cases ho'; exact hpos), fun h => by rw [hsn] at h; cases h⟩
    cases he : s.eosS n
    · exfalso; have := hd (.eos n)
      simp [exec, hn, he, hroom, drained, hsn, hpos] at this
    · rfl
  | none =>
    -- every input channel delivered every timeslice and its end of stream
    have hrcv : ∀ e ∈ ins cf n, ∀ t < cf.N, s.rcv e t = true := by
      intro e he t ht
      obtain ⟨he1, hc⟩ := (mem_ins cf).1 he
      obtain ⟨h1, _, _⟩ := hwf e he1
      rw [hc] at h1
      rcases hi.chan e he1 t (out_of_done hsrc (ih _ h1) ht) with h | h
      · exact h
      · rw [hempty e he] at h; cases h
    have heos : ∀ e ∈ ins cf n, s.eosR e = true := by
      intro e he
      obtain ⟨he1, hc⟩ := (mem_ins cf).1 he
      obtain ⟨h1, _, _⟩ := hwf e he1
      rw [hc] at h1
      rcases hi.chanEos e he1 (ih _ h1).1 with h | h
      · exact h
      · rw [hempty e he] at h; cases h
    have hdisp : ∀ t < cf.N, s.disp n t = true := by
      intro t ht
      have := cnt_zero_false (hready hsn) ht
      simp only [complete, Bool.and_eq_false_iff, List.all_eq_false, Bool.not_eq_false'] at this
      rcases this with ⟨e, he, h⟩ | h
      · rw [hrcv e he t ht] at h; exact absurd rfl h
      · exact h
    have hrun' : ∀ t < cf.N, s.run n t = false := fun t ht => cnt_zero_false hrun ht
    have hocc : occupied cf s n = 0 := cnt_zero_of _ (fun t ht => by simp [inSlot, hdisp t ht])
    refine ⟨?_, (fun o ho => by rw [hsn] at ho; cases ho), fun _ t ht => ⟨hdisp t ht, hrun' t ht⟩⟩
    cases he : s.eosS n
    · exfalso; have := hd (.eos n)
      have hall : (ins cf n).all s.eosR = true := List.all_eq_true.2 heos
      simp [exec, hn, he, hroom, drained, hsn, hall, hocc, hrun] at this
    · rfl

theorem done_up (hi : Inv cf s) (hsrc : SrcOK cf) : ∀ n, n < cf.nN → Done cf s n := by
  have key : ∀ k n, n < k → n < cf.nN → Done cf s n := by
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ k ih =>
      intro n hn hnN
      exact done_step hwf hcap hS hK hslots hd hi hsrc n hnN
        (fun m hm => ih m (by omega) (by omega))
  exact fun n hn => key _ n (Nat.lt_succ_self n) hn

end Dead

/-- **Liveness of the workflow** (gated, `g = true`, or dev, `g = false`; end of stream
gated or not): with `cap ≥ 1`, every device `S ≥ 1`, `K ≥ 1` and `slots ≥ N`, every
reachable dead state is the end — every device dispatched every timeslice and sent its end
of stream, every channel is empty and its end of stream read. -/
theorem dead_final_of_noWait (hwf : WF cf) (hsrc : SrcOK cf) (hcap : 1 ≤ cf.cap)
    (hS : ∀ n, cf.src n = none → 1 ≤ cf.S n) (hK : ∀ n, 1 ≤ cf.K n)
    {g : Bool} {s : NSt} (hi : Inv cf s) (hslots : NoWaitAt cf s)
    (hd : Dead cf g s) : Final cf s := by
  have hdone := done_up hwf hcap hS hK hslots hd hi hsrc
  have hdrain := drain_down hwf hcap hS hK hslots hd
  simp only [Final, finalB, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun n hn => ?_, fun e he => ?_⟩
  · obtain ⟨h1, _, h3⟩ := hdone n hn
    simp only [doneB, h1, Bool.true_and]
    split
    · rfl
    · rename_i hsn
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
      exact fun t ht => h3 hsn t ht
  · obtain ⟨h1, h2, _⟩ := hwf e he
    have hq := (hdrain (cons cf e) h2).1 e ((mem_ins cf).2 ⟨he, rfl⟩)
    have heos : s.eosR e = true := by
      rcases hi.chanEos e he (hdone (prod cf e) (by omega)).1 with h | h
      · exact h
      · rw [hq] at h; cases h
    simp [hq, heos]

theorem net_dead_final (hwf : WF cf) (hsrc : SrcOK cf) (hcap : 1 ≤ cf.cap)
    (hS : ∀ n, cf.src n = none → 1 ≤ cf.S n) (hK : ∀ n, 1 ≤ cf.K n)
    (hslots : ∀ n, cf.N ≤ cf.slots n) {g : Bool} {s : NSt} (hr : Reach cf g s)
    (hd : Dead cf g s) : Final cf s :=
  have hi := reach_inv cf hsrc hr
  dead_final_of_noWait cf hwf hsrc hcap hS hK hi (noWait_of_slots cf hslots hi) hd

/-- **The gate adds no deadlock where dev's relayer never waits**: if no state dev reaches
has a channel head its consumer's relayer refuses, every dead state of the gated network
is the end. -/
theorem net_dead_final_noWait (hwf : WF cf) (hsrc : SrcOK cf) (hcap : 1 ≤ cf.cap)
    (hS : ∀ n, cf.src n = none → 1 ≤ cf.S n) (hK : ∀ n, 1 ≤ cf.K n)
    (hW : ∀ s, Reach cf false s → NoWaitAt cf s) {g : Bool} {s : NSt} (hr : Reach cf g s)
    (hd : Dead cf g s) : Final cf s :=
  dead_final_of_noWait cf hwf hsrc hcap hS hK (reach_inv cf hsrc hr) (hW s (reach_dev cf hr)) hd

/-! ## Every step decreases a measure -/

theorem sumTo_le {f g : Nat → Nat} : ∀ n, (∀ i < n, f i ≤ g i) → sumTo f n ≤ sumTo g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    have := sumTo_le n (fun i hi => h i (by omega)); have := h n (by omega)
    simp only [sumTo]; omega

theorem sumTo_lt {f g : Nat → Nat} {j : Nat} (hj : f j < g j) :
    ∀ n, j < n → (∀ i < n, f i ≤ g i) → sumTo f n < sumTo g n
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, hn, h => by
    simp only [sumTo]
    by_cases hjn : j = n
    · subst hjn; have := sumTo_le j (fun i hi => h i (by omega)); omega
    · have := sumTo_lt hj n (by omega) (fun i hi => h i (by omega)); have := h n (by omega)
      omega

/-- What node `n` still has to send: timeslices, and its end of stream. -/
def pending (s : NSt) (n : Nat) : Nat :=
  (match cf.src n with
    | some o => o.length - s.pos n
    | none => cf.N - cnt (fun t => s.disp n t && !s.run n t) cf.N) +
  (if s.eosS n then 0 else 1)

def devW (s : NSt) (n : Nat) : Nat :=
  match cf.src n with
  | some _ => 0
  | none => 2 * (cf.N - cnt (s.disp n) cf.N) + nRun cf s n

def nodeW (s : NSt) (n : Nat) : Nat := pending cf s n + devW cf s n

theorem devW_congr {s s' : NSt} {n : Nat} (hd : s'.disp n = s.disp n) (hr : s'.run n = s.run n) :
    devW cf s' n = devW cf s n := by
  unfold devW nRun; rw [hd, hr]

def chanW (s : NSt) (e : Nat) : Nat := 2 * pending cf s (prod cf e) + (s.q e).length

/-- Messages still to send (counted twice: sent and read) and to read, timeslices to
dispatch (twice) and to finish. -/
def measure (s : NSt) : Nat := sumTo (nodeW cf s) cf.nN + sumTo (chanW cf s) (nE cf)

/-- A move that sends on the outputs of `n` and lowers its `pending` by one leaves no
channel heavier. -/
theorem chanW_push {s s' : NSt} {n : Nat} {m : Msg} (hq : s'.q = push cf s n m)
    (hp : pending cf s' n + 1 = pending cf s n) (ho : ∀ n', n' ≠ n → pending cf s' n' = pending cf s n')
    (e : Nat) (he : e < nE cf) : chanW cf s' e ≤ chanW cf s e := by
  unfold chanW; rw [hq, push_length]
  by_cases hpe : prod cf e = n
  · have : e ∈ outs cf n := (mem_outs cf).2 ⟨he, hpe⟩
    simp only [this, ite_true]; rw [hpe]; omega
  · have : e ∉ outs cf n := fun h => hpe ((mem_outs cf).1 h).2
    simp only [this, ite_false]; rw [ho _ hpe]; omega

theorem step_dec {g : Bool} {m : NMove} {s s' : NSt} (hi : Inv cf s)
    (h : exec cf g m s = some s') : measure cf s' < measure cf s := by
  unfold measure
  cases m with
  | emit n =>
    simp only [exec] at h
    split at h
    · cases h
    · rename_i o ho
      split at h
      · cases h
      · rename_i t ht
        split at h
        · rename_i hc; cases h
          have hlt : s.pos n < o.length := (List.getElem?_eq_some_iff.1 ht).1
          let s' : NSt := { s with q := push cf s n (.data t), pos := upd s.pos n (s.pos n + 1) }
          have hp : ∀ n', pending cf s' n' + (if n' = n then 1 else 0) = pending cf s n' := by
            intro n'
            unfold pending
            by_cases hn : n' = n
            · subst hn
              have e1 : o.length - s.pos n' = (o.length - (s.pos n' + 1)) + 1 := by omega
              simp only [s', ho, upd_same, ite_true, e1]; rw [Nat.add_right_comm]
            · simp [s', hn, upd]
          have hnode : ∀ n', nodeW cf s' n' + (if n' = n then 1 else 0) = nodeW cf s n' := by
            intro n'; have := hp n'; unfold nodeW; rw [devW_congr cf (s := s) (s' := s') rfl rfl]; omega
          have h1 := sumTo_lt (f := nodeW cf s') (g := nodeW cf s) (j := n)
            (by have := hnode n; simp at this; omega) cf.nN hc.1
            (fun i _ => by have := hnode i; omega)
          have h2 := sumTo_le (f := chanW cf s') (g := chanW cf s) (nE cf)
            (fun e he => chanW_push cf rfl (by have := hp n; simp at this; omega)
              (fun n' hn' => by have := hp n'; simp [hn'] at this; omega) e he)
          show sumTo (nodeW cf s') cf.nN + sumTo (chanW cf s') (nE cf) < _
          omega
        · cases h
  | eos n =>
    simp only [exec] at h
    split at h
    · rename_i hc; cases h
      obtain ⟨hn, he, _, _⟩ := hc
      let s' : NSt := { s with q := push cf s n .eos, eosS := upd s.eosS n true }
      have hp : ∀ n', pending cf s' n' + (if n' = n then 1 else 0) = pending cf s n' := by
        intro n'
        unfold pending
        by_cases hn' : n' = n
        · subst hn'; simp [s', he]
        · simp [s', hn', upd]
      have hnode : ∀ n', nodeW cf s' n' + (if n' = n then 1 else 0) = nodeW cf s n' := by
        intro n'; have := hp n'; unfold nodeW; rw [devW_congr cf (s := s) (s' := s') rfl rfl]; omega
      have h1 := sumTo_lt (f := nodeW cf s') (g := nodeW cf s) (j := n)
        (by have := hnode n; simp at this; omega) cf.nN hn
        (fun i _ => by have := hnode i; omega)
      have h2 := sumTo_le (f := chanW cf s') (g := chanW cf s) (nE cf)
        (fun e he => chanW_push cf rfl (by have := hp n; simp at this; omega)
          (fun n' hn' => by have := hp n'; simp [hn'] at this; omega) e he)
      show sumTo (nodeW cf s') cf.nN + sumTo (chanW cf s') (nE cf) < _
      omega
    · cases h
  | read e0 =>
    simp only [exec] at h
    split at h
    · rename_i he0
      split at h
      · cases h
      · rename_i t rest hq
        split at h
        · cases h
          have h1 : sumTo (nodeW cf { s with q := upd s.q e0 rest, rcv := upd2 s.rcv e0 t true }) cf.nN =
              sumTo (nodeW cf s) cf.nN := rfl
          have h2 := sumTo_lt (f := chanW cf { s with q := upd s.q e0 rest, rcv := upd2 s.rcv e0 t true })
            (g := chanW cf s) (j := e0) (by simp [chanW, pending, hq]) (nE cf) he0
            (fun i _ => by
              by_cases hie : i = e0
              · subst hie; simp [chanW, pending, hq]
              · simp [chanW, pending, upd, hie])
          omega
        · cases h
      · rename_i rest hq
        split at h
        · cases h
          have h1 : sumTo (nodeW cf { s with q := upd s.q e0 rest, eosR := upd s.eosR e0 true }) cf.nN =
              sumTo (nodeW cf s) cf.nN := rfl
          have h2 := sumTo_lt (f := chanW cf { s with q := upd s.q e0 rest, eosR := upd s.eosR e0 true })
            (g := chanW cf s) (j := e0) (by simp [chanW, pending, hq]) (nE cf) he0
            (fun i _ => by
              by_cases hie : i = e0
              · subst hie; simp [chanW, pending, hq]
              · simp [chanW, pending, upd, hie])
          omega
        · cases h
    · cases h
  | dispatch n t =>
    simp only [exec] at h
    split at h
    · rename_i hc; cases h
      obtain ⟨hn, hsn, ht, hcomp, _⟩ := hc
      have hd : s.disp n t = false := by
        simp only [complete, Bool.and_eq_true, Bool.not_eq_true'] at hcomp; exact hcomp.2
      have hr : s.run n t = false := by
        cases hx : s.run n t
        · rfl
        · rw [(hi.run_disp n t hx).1] at hd; cases hd
      let s' : NSt := { s with disp := upd2 s.disp n t true, run := upd2 s.run n t true }
      have hpend : ∀ n', pending cf s' n' = pending cf s n' := by
        intro n'; unfold pending; congr 1; split
        · rfl
        · congr 1; exact cnt_congr _ (fun i _ => by
            simp only [s', upd2_apply]; split
            · rename_i hh; obtain ⟨rfl, rfl⟩ := hh; simp [hd, hr]
            · rfl)
      have e1 := cnt_set (p := s.disp n) (q := s'.disp n) hd (by simp [s', upd2_apply]) cf.N ht
        (fun i _ hne => by simp [s', upd2_apply, hne])
      have e2 := cnt_set (p := s.run n) (q := s'.run n) hr (by simp [s', upd2_apply]) cf.N ht
        (fun i _ hne => by simp [s', upd2_apply, hne])
      have e3 := cnt_le_self (s'.disp n) cf.N
      have hnode : ∀ n', n' ≠ n → nodeW cf s' n' = nodeW cf s n' := by
        intro n' hn'
        unfold nodeW; rw [hpend n']
        have : s'.disp n' = s.disp n' := by funext i; simp [s', upd2_apply, hn']
        have h2 : s'.run n' = s.run n' := by funext i; simp [s', upd2_apply, hn']
        rw [devW_congr cf this h2]
      have hlt : nodeW cf s' n < nodeW cf s n := by
        unfold nodeW devW nRun; rw [hpend n, hsn]; simp only; omega
      have h1 := sumTo_lt (f := nodeW cf s') (g := nodeW cf s) hlt cf.nN hn (fun i _ => by
        by_cases hin : i = n
        · subst hin; omega
        · rw [hnode i hin]; exact Nat.le_refl _)
      have h2 : sumTo (chanW cf s') (nE cf) = sumTo (chanW cf s) (nE cf) := by
        have : chanW cf s' = chanW cf s := by funext e; simp only [chanW, hpend]; rfl
        rw [this]
      show sumTo (nodeW cf s') cf.nN + sumTo (chanW cf s') (nE cf) < _
      omega
    · cases h
  | finish n t =>
    simp only [exec] at h
    split at h
    · rename_i hc; cases h
      obtain ⟨hn, ht, hr, _⟩ := hc
      obtain ⟨hd, hsn⟩ := hi.run_disp n t hr
      let s' : NSt := { s with q := push cf s n (.data t), run := upd2 s.run n t false }
      have ec := cnt_set (p := fun i => s.disp n i && !s.run n i)
        (q := fun i => s'.disp n i && !s'.run n i) (t := t) (by simp [hr])
        (by simp [s', upd2_apply, hd]) cf.N ht (fun i _ hne => by simp [s', upd2_apply, hne])
      have ecl := cnt_le_self (fun i => s'.disp n i && !s'.run n i) cf.N
      have er := cnt_set (p := s'.run n) (q := s.run n) (t := t) (by simp [s', upd2_apply]) hr
        cf.N ht (fun i _ hne => by simp [s', upd2_apply, hne])
      have hpn : pending cf s' n + 1 = pending cf s n := by
        unfold pending; rw [hsn]; simp only; simp only [s'] at ec ecl ⊢; omega
      have hpo : ∀ n', n' ≠ n → pending cf s' n' = pending cf s n' := by
        intro n' hn'; unfold pending
        have h2 : s'.run n' = s.run n' := by funext i; simp [s', upd2_apply, hn']
        simp only [s'] at h2 ⊢; rw [h2]
      have hnode : ∀ n', n' ≠ n → nodeW cf s' n' = nodeW cf s n' := by
        intro n' hn'
        unfold nodeW; rw [hpo n' hn']
        have h2 : s'.run n' = s.run n' := by funext i; simp [s', upd2_apply, hn']
        rw [devW_congr cf (s := s) (s' := s') rfl h2]
      have hlt : nodeW cf s' n < nodeW cf s n := by
        have := hpn; unfold nodeW devW nRun; rw [hsn]; simp only; simp only [s'] at er this ⊢; omega
      have h1 := sumTo_lt (f := nodeW cf s') (g := nodeW cf s) hlt cf.nN hn (fun i _ => by
        by_cases hin : i = n
        · subst hin; omega
        · rw [hnode i hin]; exact Nat.le_refl _)
      have h2 := sumTo_le (f := chanW cf s') (g := chanW cf s) (nE cf)
        (fun e he => chanW_push cf rfl hpn hpo e he)
      show sumTo (nodeW cf s') cf.nN + sumTo (chanW cf s') (nE cf) < _
      omega
    · cases h

/-! ## Liveness -/

def Step (g : Bool) (s s' : NSt) : Prop := ∃ m, exec cf g m s = some s'

/-- A run: each move is a step or a stutter. -/
def Run (g : Bool) (r : Nat → NSt) : Prop := ∀ n, Step cf g (r n) (r (n + 1)) ∨ r (n + 1) = r n

/-- The run does not stop while a step is enabled. -/
def Progress (g : Bool) (r : Nat → NSt) : Prop :=
  ∀ n, (∃ s', Step cf g (r n) s') → ∃ m, n ≤ m ∧ Step cf g (r m) (r (m + 1))

theorem first_step {g : Bool} {r : Nat → NSt} (hr : Run cf g r) :
    ∀ (d k : Nat), Step cf g (r (k + d)) (r (k + d + 1)) →
      ∃ m, k ≤ m ∧ r m = r k ∧ Step cf g (r m) (r (m + 1))
  | 0, k, h => ⟨k, Nat.le_refl _, rfl, h⟩
  | d + 1, k, h => by
    rcases hr k with hs | he
    · exact ⟨k, Nat.le_refl _, rfl, hs⟩
    · obtain ⟨m, hm, hmr, hms⟩ := first_step hr d (k + 1) (by
        have e1 : k + 1 + d = k + (d + 1) := by omega
        rw [e1]; exact h)
      exact ⟨m, by omega, hmr.trans he, hms⟩

theorem reach_run {g : Bool} {r : Nat → NSt} (h0 : r 0 = NSt.init) (hr : Run cf g r) :
    ∀ n, Reach cf g (r n)
  | 0 => h0 ▸ .init
  | n + 1 => by
    rcases hr n with ⟨m, hm⟩ | he
    · exact .step m (reach_run h0 hr n) hm
    · rw [he]; exact reach_run h0 hr n

/-- **Liveness from deadlock freedom**: if no reachable state but the end is dead, every
run from the start that does not stop while a move is enabled reaches the end. -/
theorem live_of_no_deadlock (hsrc : SrcOK cf) {g : Bool}
    (hnd : ∀ s, Reach cf g s → Dead cf g s → Final cf s)
    (r : Nat → NSt) (h0 : r 0 = NSt.init) (hr : Run cf g r) (hp : Progress cf g r) :
    ∃ n, Final cf (r n) := by
  have hreach := reach_run cf h0 hr
  have key : ∀ k n, measure cf (r n) = k → ∃ j, Final cf (r j) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro n hk
      by_cases hd : Dead cf g (r n)
      · exact ⟨n, hnd _ (hreach n) hd⟩
      · have hex : ∃ s', Step cf g (r n) s' := by
          apply Classical.byContradiction; intro hn
          apply hd; intro m
          cases he : exec cf g m (r n) with
          | none => rfl
          | some s' => exact absurd ⟨s', m, he⟩ hn
        obtain ⟨m₀, hm₀, hs₀⟩ := hp n hex
        obtain ⟨m, _, hmr, ⟨mv, hms⟩⟩ := first_step cf hr (m₀ - n) n
          (by rw [Nat.add_sub_cancel' hm₀]; exact hs₀)
        have hlt := step_dec cf (reach_inv cf hsrc (hreach m)) hms
        rw [hmr, hk] at hlt
        exact ih _ hlt (m + 1) rfl
  exact key _ 0 rfl

/-- **The workflow finishes**, gated or not: every run from the start that does not stop
while a move is enabled reaches the end (`slots ≥ N`). -/
theorem net_live (hwf : WF cf) (hsrc : SrcOK cf) (hcap : 1 ≤ cf.cap)
    (hS : ∀ n, cf.src n = none → 1 ≤ cf.S n) (hK : ∀ n, 1 ≤ cf.K n)
    (hslots : ∀ n, cf.N ≤ cf.slots n) (g : Bool) (r : Nat → NSt) (h0 : r 0 = NSt.init)
    (hr : Run cf g r) (hp : Progress cf g r) : ∃ n, Final cf (r n) :=
  live_of_no_deadlock cf hsrc (fun _ hs hd => net_dead_final cf hwf hsrc hcap hS hK hslots hs hd)
    r h0 hr hp

/-- **The gated workflow finishes wherever dev's relayer never waits.** -/
theorem net_live_noWait (hwf : WF cf) (hsrc : SrcOK cf) (hcap : 1 ≤ cf.cap)
    (hS : ∀ n, cf.src n = none → 1 ≤ cf.S n) (hK : ∀ n, 1 ≤ cf.K n)
    (hW : ∀ s, Reach cf false s → NoWaitAt cf s) (g : Bool) (r : Nat → NSt)
    (h0 : r 0 = NSt.init) (hr : Run cf g r) (hp : Progress cf g r) : ∃ n, Final cf (r n) :=
  live_of_no_deadlock cf hsrc (fun _ hs hd => net_dead_final_noWait cf hwf hsrc hcap hS hK hW hs hd)
    r h0 hr hp

/-! ## Memory -/

theorem cnt_or_le (a b : Nat → Bool) : ∀ n, cnt (fun t => a t || b t) n ≤ cnt a n + cnt b n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := cnt_or_le a b n
    simp only [cnt]
    by_cases ha : a n = true <;> by_cases hb : b n = true <;> simp [ha, hb] <;> omega

theorem cnt_le_of_imp {p a b : Nat → Bool} (h : ∀ t, p t = true → a t = true ∨ b t = true) :
    ∀ n, cnt p n ≤ cnt a n + cnt b n := fun n =>
  Nat.le_trans (cnt_mono n (fun t _ hp => by
    rcases h t hp with h1 | h1 <;> simp [h1])) (cnt_or_le a b n)

/-- Distinct timeslices with data in a list: at most its length. -/
theorem cnt_contains_le (N : Nat) : ∀ l : List Msg, cnt (fun t => l.contains (.data t)) N ≤ l.length
  | [] => by simp [cnt_zero_of]
  | m :: l => by
    have ih := cnt_contains_le N l
    cases m with
    | eos =>
      have : (fun t => (Msg.eos :: l).contains (.data t)) = (fun t => l.contains (.data t)) := by
        funext t; simp
      rw [this]; simp only [List.length_cons]; omega
    | data u =>
      have := cnt_one_more (p := fun t => l.contains (.data t))
        (q := fun t => (Msg.data u :: l).contains (.data t)) u N (fun i _ hne hq => by
          simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, Msg.data.injEq] at hq
          rcases hq with h | h
          · exact absurd h hne
          · exact h)
      simp only [List.length_cons]; omega

theorem sum_le_mul {f : Nat → Nat} {c : Nat} :
    ∀ l : List Nat, (∀ x ∈ l, f x ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | x :: l, h => by
    have := sum_le_mul l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

theorem cnt_any_le (h : Nat → Nat → Bool) (N : Nat) :
    ∀ l : List Nat, cnt (fun t => l.any (fun e => h e t)) N ≤ (l.map (fun e => cnt (h e) N)).sum
  | [] => by simp [cnt_zero_of]
  | x :: l => by
    have ih := cnt_any_le h N l
    have := cnt_or_le (h x) (fun t => l.any (fun e => h e t)) N
    simp only [List.any_cons, List.map_cons, List.sum_cons]; omega

/-- After the read of a data message of timeslice `t` on `e0`, completeness changes at
`(cons e0, t)` only. -/
theorem complete_read {s : NSt} {e0 t : Nat} {qq : Nat → List Msg} {n u : Nat}
    (h : n ≠ cons cf e0 ∨ u ≠ t) :
    complete cf { s with q := qq, rcv := upd2 s.rcv e0 t true } n u = complete cf s n u := by
  unfold complete
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true]
  refine ⟨fun h1 e he => ?_, fun h1 e he => ?_⟩
  · have := h1 e he; simp only [upd2_apply] at this; split at this
    · rename_i hh; obtain ⟨rfl, rfl⟩ := hh
      rcases h with h | h
      · exact absurd ((mem_ins cf).1 he).2.symm h
      · exact absurd rfl h
    · exact this
  · simp only [upd2_apply]; split
    · rfl
    · exact h1 e he

theorem inSlot_read {s : NSt} {e0 t : Nat} {qq : Nat → List Msg} {n u : Nat}
    (h : n ≠ cons cf e0 ∨ u ≠ t) :
    inSlot cf { s with q := qq, rcv := upd2 s.rcv e0 t true } n u = inSlot cf s n u := by
  unfold inSlot
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  refine ⟨fun ⟨e, he, h1⟩ => ⟨e, he, ?_⟩, fun ⟨e, he, h1⟩ => ⟨e, he, ?_⟩⟩
  · simp only [upd2_apply] at h1; split at h1
    · rename_i hh; obtain ⟨rfl, rfl⟩ := hh
      rcases h with h | h
      · exact absurd ((mem_ins cf).1 he).2.symm h
      · exact absurd rfl h
    · exact h1
  · simp only [upd2_apply]; split
    · rfl
    · exact h1

theorem inSlot_read_mono {s : NSt} {e0 t : Nat} {qq : Nat → List Msg} {n u : Nat}
    (h : inSlot cf s n u = true) :
    inSlot cf { s with q := qq, rcv := upd2 s.rcv e0 t true } n u = true := by
  simp only [inSlot, Bool.and_eq_true, List.any_eq_true] at h ⊢
  obtain ⟨⟨e, he, h1⟩, h2⟩ := h
  refine ⟨⟨e, he, ?_⟩, h2⟩
  simp only [upd2_apply]; split
  · rfl
  · exact h1

/-- The bounds kept by every reachable state (`g = true` for the `K` bound). -/
structure MemInv (g : Bool) (s : NSt) : Prop where
  sock : ∀ e, (s.q e).length ≤ cf.cap
  occ : ∀ n, occupied cf s n ≤ cf.slots n
  runS : ∀ n, nRun cf s n ≤ cf.S n
  ready : g = true → ∀ n, ins cf n ≠ [] → nReady cf s n ≤ cf.K n

theorem memInv_init (g : Bool) : MemInv cf g NSt.init where
  sock e := by simp [NSt.init]
  occ n := by
    have : occupied cf NSt.init n = 0 := cnt_zero_of _ (fun t _ => by simp [inSlot, NSt.init])
    omega
  runS n := by
    have : nRun cf NSt.init n = 0 := cnt_zero_of _ (fun t _ => by simp [NSt.init])
    omega
  ready _ n hn := by
    have : nReady cf NSt.init n = 0 := cnt_zero_of _ (fun t _ => by
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hn
      simp only [complete, Bool.and_eq_false_iff]; left
      simp only [List.all_eq_false]; exact ⟨e, he, by simp [NSt.init]⟩)
    omega

theorem sock_push {s : NSt} {n : Nat} {m : Msg} (hroom : room cf s n = true)
    (hs : ∀ e, (s.q e).length ≤ cf.cap) (e : Nat) : (push cf s n m e).length ≤ cf.cap := by
  rw [push_length]
  split
  · rename_i he
    simp only [room, List.all_eq_true, decide_eq_true_eq] at hroom
    have := hroom e he; omega
  · have := hs e; omega

theorem memInv_step {g : Bool} {m : NMove} {s s' : NSt} (hi : Inv cf s) (hm : MemInv cf g s)
    (h : exec cf g m s = some s') : MemInv cf g s' := by
  cases m with
  | emit n =>
    simp only [exec] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hc; cases h
          exact ⟨sock_push cf hc.2 hm.sock, hm.occ, hm.runS, hm.ready⟩
        · cases h
  | eos n =>
    simp only [exec] at h
    split at h
    · rename_i hc; cases h
      exact ⟨sock_push cf hc.2.2.1 hm.sock, hm.occ, hm.runS, hm.ready⟩
    · cases h
  | read e0 =>
    simp only [exec] at h
    split at h
    · split at h
      · cases h
      · rename_i t rest hq
        split at h
        · rename_i hc; cases h
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
          obtain ⟨hroom, hg⟩ := hc
          let s' : NSt := { s with q := upd s.q e0 rest, rcv := upd2 s.rcv e0 t true }
          show MemInv cf g s'
          refine ⟨fun e => ?_, fun n => ?_, hm.runS, fun hg' n hn => ?_⟩
          · simp only [s', upd]; split
            · have := hm.sock e0; rw [hq] at this
              simp at this; omega
            · exact hm.sock e
          · by_cases hn : n = cons cf e0
            · subst hn
              rcases hroom with hin | hlt
              · have := cnt_mono (p := inSlot cf s' (cons cf e0)) (q := inSlot cf s (cons cf e0)) cf.N
                  (fun u _ hu => by
                    by_cases hut : u = t
                    · subst hut; exact hin
                    · rw [inSlot_read cf (Or.inr hut)] at hu; exact hu)
                have := hm.occ (cons cf e0); unfold occupied at *; omega
              · have := cnt_one_more (p := inSlot cf s (cons cf e0))
                  (q := inSlot cf s' (cons cf e0)) t cf.N
                  (fun u _ hut hu => by rw [inSlot_read cf (Or.inr hut)] at hu; exact hu)
                unfold occupied at *; omega
            · have : occupied cf s' n = occupied cf s n :=
                cnt_congr _ (fun u _ => inSlot_read cf (Or.inl hn))
              rw [this]; exact hm.occ n
          · by_cases hn' : n = cons cf e0
            · subst hn'
              have hlt : nReady cf s (cons cf e0) < cf.K (cons cf e0) := by
                subst hg'; simpa [gate] using hg
              have := cnt_one_more (p := complete cf s (cons cf e0))
                (q := complete cf s' (cons cf e0)) t cf.N
                (fun u _ hut hu => by rw [complete_read cf (Or.inr hut)] at hu; exact hu)
              unfold nReady at *; omega
            · have : nReady cf s' n = nReady cf s n :=
                cnt_congr _ (fun u _ => complete_read cf (Or.inl hn'))
              rw [this]; exact hm.ready hg' n hn
        · cases h
      · split at h
        · cases h
          refine ⟨fun e => ?_, hm.occ, hm.runS, hm.ready⟩
          simp only [upd]; split
          · rename_i rest hq _ _; have := hm.sock e0; rw [hq] at this
            simp at this; omega
          · exact hm.sock e
        · cases h
    · cases h
  | dispatch n t =>
    simp only [exec] at h
    split at h
    · rename_i hc; cases h
      obtain ⟨_, _, ht, hcomp, hrS⟩ := hc
      have hd : s.disp n t = false := by
        simp only [complete, Bool.and_eq_true, Bool.not_eq_true'] at hcomp; exact hcomp.2
      have hr : s.run n t = false := by
        cases hx : s.run n t
        · rfl
        · rw [(hi.run_disp n t hx).1] at hd; cases hd
      let s' : NSt := { s with disp := upd2 s.disp n t true, run := upd2 s.run n t true }
      have hin : ∀ n' u, inSlot cf s' n' u = true → inSlot cf s n' u = true := by
        intro n' u hu
        simp only [inSlot, Bool.and_eq_true, Bool.not_eq_true'] at hu ⊢
        refine ⟨hu.1, ?_⟩
        have := hu.2; simp only [s', upd2_apply] at this; split at this
        · cases this
        · exact this
      have hco : ∀ n' u, complete cf s' n' u = true → complete cf s n' u = true := by
        intro n' u hu
        simp only [complete, Bool.and_eq_true, Bool.not_eq_true'] at hu ⊢
        refine ⟨hu.1, ?_⟩
        have := hu.2; simp only [s', upd2_apply] at this; split at this
        · cases this
        · exact this
      show MemInv cf g s'
      refine ⟨hm.sock, fun n' => ?_, fun n' => ?_, fun hg n' hn => ?_⟩
      · have := cnt_mono (p := inSlot cf s' n') (q := inSlot cf s n') cf.N (fun u _ => hin n' u)
        have := hm.occ n'; unfold occupied at *; omega
      · by_cases hn : n' = n
        · subst hn
          have := cnt_set (p := s.run n') (q := s'.run n') hr (by simp [s', upd2_apply]) cf.N ht
            (fun i _ hne => by simp [s', upd2_apply, hne])
          unfold nRun at *; omega
        · have : nRun cf s' n' = nRun cf s n' := by
            unfold nRun; congr 1; funext i; simp [s', upd2_apply, hn]
          rw [this]; exact hm.runS n'
      · have := cnt_mono (p := complete cf s' n') (q := complete cf s n') cf.N (fun u _ => hco n' u)
        have := hm.ready hg n' hn; unfold nReady at *; omega
    · cases h
  | finish n t =>
    simp only [exec] at h
    split at h
    · rename_i hc; cases h
      refine ⟨sock_push cf hc.2.2.2 hm.sock, hm.occ, fun n' => ?_, hm.ready⟩
      have := cnt_mono (p := upd2 s.run n t false n') (q := s.run n') cf.N (fun i _ hp => by
        simp only [upd2_apply] at hp; split at hp
        · cases hp
        · exact hp)
      have := hm.runS n'; unfold nRun at *
      show cnt (upd2 s.run n t false n') cf.N ≤ cf.S n'; omega
    · cases h

theorem reach_memInv (hsrc : SrcOK cf) {g : Bool} {s : NSt} (h : Reach cf g s) : MemInv cf g s := by
  induction h with
  | init => exact memInv_init cf g
  | step m hr he ih => exact memInv_step cf (reach_inv cf hsrc hr) ih he

theorem occupied_le_split (s : NSt) (n : Nat) :
    occupied cf s n ≤ nReady cf s n + nIncomplete cf s n :=
  cnt_le_of_imp (fun t h => by
    cases hc : complete cf s n t
    · right; simp [h]
    · left; rfl) cf.N

/-- **Per device** (gated): what it holds for its inputs — in its input channels, in its
slots, on its streams — is at most `|ins|·cap + K + incomplete + S` timeslices (and the
slots at most `slots`). -/
theorem device_bound (hsrc : SrcOK cf) {s : NSt} (h : Reach cf true s) (n : Nat)
    (hn : ins cf n ≠ []) :
    ((ins cf n).map (fun e => (s.q e).length)).sum + occupied cf s n + nRun cf s n ≤
      (ins cf n).length * cf.cap + cf.K n + nIncomplete cf s n + cf.S n ∧
    occupied cf s n ≤ cf.slots n := by
  have hm := reach_memInv cf hsrc h
  have h1 := sum_le_mul (f := fun e => (s.q e).length) (c := cf.cap) (ins cf n)
    (fun e _ => hm.sock e)
  have h2 := occupied_le_split cf s n
  have h3 := hm.ready rfl n hn
  have h4 := hm.runS n
  exact ⟨by omega, hm.occ n⟩

/-- With one input channel a slot is complete as soon as it is open. -/
theorem inSlot_single {s : NSt} {n e : Nat} (h1 : ins cf n = [e]) (t : Nat) :
    inSlot cf s n t = complete cf s n t := by
  simp [inSlot, complete, h1]

/-- **Per edge** into a single-input device (reader → consumer): at most `cap + K + S`
timeslices not yet finished (`ReadPress.single_bound` in the workflow). -/
theorem edge_bound (hsrc : SrcOK cf) {s : NSt} (h : Reach cf true s) {n e : Nat}
    (h1 : ins cf n = [e]) : (s.q e).length + occupied cf s n + nRun cf s n ≤ cf.cap + cf.K n + cf.S n := by
  have hm := reach_memInv cf hsrc h
  have : occupied cf s n = nReady cf s n := cnt_congr _ (fun t _ => inSlot_single cf h1 t)
  have := hm.ready rfl n (by simp [h1]); have := hm.sock e; have := hm.runS n
  omega

/-- A timeslice of the producer of `e` still held downstream on `e`: in the channel, in a
slot or running at the consumer. -/
def held (s : NSt) (e t : Nat) : Bool :=
  (s.q e).contains (.data t) || inSlot cf s (cons cf e) t || s.run (cons cf e) t

/-- **Fan-out** (gated): a producer's timeslice stays in memory while one of its consumers
holds it. With `F` single-input consumers (`K ≤ Kb`, `S ≤ Sb`), at most
`F·(cap + Kb + Sb)` timeslices are held. -/
theorem fanout_bound (hsrc : SrcOK cf) {s : NSt} (h : Reach cf true s) {p Kb Sb : Nat}
    (hc : ∀ e ∈ outs cf p, ins cf (cons cf e) = [e] ∧ cf.K (cons cf e) ≤ Kb ∧ cf.S (cons cf e) ≤ Sb) :
    cnt (fun t => (outs cf p).any (fun e => held cf s e t)) cf.N ≤
      (outs cf p).length * (cf.cap + Kb + Sb) := by
  have h1 := cnt_any_le (held cf s) cf.N (outs cf p)
  have h2 := sum_le_mul (f := fun e => cnt (held cf s e) cf.N) (c := cf.cap + Kb + Sb) (outs cf p)
    (fun e he => by
      obtain ⟨hs, hK, hS⟩ := hc e he
      have b := edge_bound cf hsrc h hs
      have c1 := cnt_or_le (fun t => (s.q e).contains (.data t) || inSlot cf s (cons cf e) t)
        (s.run (cons cf e)) cf.N
      have c2 := cnt_or_le (fun t => (s.q e).contains (.data t)) (inSlot cf s (cons cf e)) cf.N
      have c3 := cnt_contains_le cf.N (s.q e)
      have hh : cnt (held cf s e) cf.N = cnt (fun t => (s.q e).contains (.data t) ||
          inSlot cf s (cons cf e) t || s.run (cons cf e) t) cf.N := rfl
      simp only [occupied, nRun] at b
      omega)
  omega

/-! ## Scenarios (kernel-checked) -/

def runMoves (g : Bool) : List NMove → NSt → Option NSt
  | [], s => some s
  | m :: ms, s => (exec cf g m s).bind (runMoves g ms)

theorem runMoves_reach (g : Bool) :
    ∀ (ms : List NMove) (s s' : NSt), Reach cf g s → runMoves cf g ms s = some s' → Reach cf g s'
  | [], s, s', hr, h => by cases h; exact hr
  | m :: ms, s, s', hr, h => by
    simp only [runMoves] at h
    cases he : exec cf g m s with
    | none => rw [he] at h; cases h
    | some u => rw [he] at h; exact runMoves_reach g ms u s' (.step m hr he) h

theorem reach_of_runMoves {g : Bool} {ms : List NMove}
    (h : (runMoves cf g ms NSt.init).isSome = true) :
    Reach cf g ((runMoves cf g ms NSt.init).getD NSt.init) := by
  cases he : runMoves cf g ms NSt.init with
  | none => rw [he] at h; cases h
  | some s => exact runMoves_reach cf g ms _ s .init he

def allMoves : List NMove :=
  (List.range cf.nN).map .emit ++ (List.range cf.nN).map .eos ++ (List.range (nE cf)).map .read ++
    ((List.range cf.nN).flatMap fun n => (List.range cf.N).map (.dispatch n)) ++
    ((List.range cf.nN).flatMap fun n => (List.range cf.N).map (.finish n))

def deadB (g : Bool) (s : NSt) : Bool := (allMoves cf).all (fun m => (exec cf g m s).isNone)

theorem dead_of_deadB {g : Bool} {s : NSt} (h : deadB cf g s = true) : Dead cf g s := by
  intro m
  simp only [deadB, List.all_eq_true] at h
  have hmem : ∀ m ∈ allMoves cf, exec cf g m s = none := fun m hm =>
    Option.isNone_iff_eq_none.mp (h m hm)
  cases m with
  | emit n =>
    by_cases hn : n < cf.nN
    · exact hmem _ (by simp [allMoves, hn])
    · simp only [exec]; split
      · rfl
      · split
        · rfl
        · simp [hn]
  | eos n =>
    by_cases hn : n < cf.nN
    · exact hmem _ (by simp [allMoves, hn])
    · simp [exec, hn]
  | read e =>
    by_cases he : e < nE cf
    · exact hmem _ (by simp [allMoves, he])
    · simp [exec, he]
  | dispatch n t =>
    by_cases hn : n < cf.nN ∧ t < cf.N
    · exact hmem _ (by simp [allMoves, hn.1, hn.2])
    · simp only [exec]; split
      · rename_i hc; exact absurd ⟨hc.1, hc.2.2.1⟩ hn
      · rfl
  | finish n t =>
    by_cases hn : n < cf.nN ∧ t < cf.N
    · exact hmem _ (by simp [allMoves, hn.1, hn.2])
    · simp only [exec]; split
      · rename_i hc; exact absurd ⟨hc.1, hc.2.1⟩ hn
      · rfl

/-! ### The diamond: one branch reorders, the other lags

`R → A`, `R → B`, `A, B → J`; `A` has two streams and delivers timeslice 1 before 0, `B` is
one timeslice behind with its gate closed; `R` blocks while `B`'s channel is full. Every
device runs the gate (`K = 1`), channels hold one message. The run ends with every
timeslice through `J` and every end of stream propagated. -/

def cfDia : NCfg where
  nN := 4
  N := 3
  src n := if n = 0 then some [0, 1, 2] else none
  edges := [(0, 1), (0, 2), (1, 3), (2, 3)]
  cap := 1
  slots _ := 3
  S n := if n = 1 then 2 else 1
  K _ := 1
  eosGate := true

def msDia : List NMove :=
  [.emit 0, .read 0, .dispatch 1 0, .read 1, .emit 0, .read 0, .dispatch 1 1,
   .finish 1 1, .read 2, .finish 1 0, .read 2,
   .dispatch 2 0, .read 1, .finish 2 0, .read 3, .dispatch 3 0, .finish 3 0,
   .emit 0, .read 0, .dispatch 1 2, .finish 1 2, .read 2,
   .dispatch 2 1, .finish 2 1, .read 3, .dispatch 3 1, .finish 3 1,
   .read 1, .dispatch 2 2, .finish 2 2, .read 3, .dispatch 3 2, .finish 3 2,
   .eos 0, .read 0, .read 1, .eos 1, .eos 2, .read 2, .read 3, .eos 3]

/-- The gated diamond reaches the end along this run. -/
theorem dia_final :
    ((runMoves cfDia true msDia NSt.init).map (finalB cfDia)) = some true := by decide

/-- While `B` holds a ready slot its gate is closed and it does not read timeslice 1. -/
theorem dia_gate_closed :
    (runMoves cfDia true (msDia.take 10 ++ [.read 1]) NSt.init).isNone = true := by decide

/-- `R` blocks while one of its channels is full (`B` has not read timeslice 0). -/
theorem dia_blocks : (runMoves cfDia true [.emit 0, .read 0, .emit 0] NSt.init).isNone = true := by
  decide

/-! ### The gate holds the reader back where dev relays ahead

`R → T`, `T` busy with timeslice 0: dev relays 1 and 2 into slots, the gate stops after one
ready slot and leaves the rest in `R`'s channel. -/

def cfChain : NCfg where
  nN := 2
  N := 4
  src n := if n = 0 then some [0, 1, 2, 3] else none
  edges := [(0, 1)]
  cap := 1
  slots _ := 4
  S _ := 1
  K _ := 1
  eosGate := true

def msChain : List NMove :=
  [.emit 0, .read 0, .dispatch 1 0, .emit 0, .read 0, .emit 0, .read 0, .emit 0]

theorem chain_dev : ((runMoves cfChain false msChain NSt.init).map (fun s => occupied cfChain s 1)) =
    some 2 := by decide

theorem chain_gated : (runMoves cfChain true msChain NSt.init).isNone = true := by decide

/-! ### End of stream behind a closed gate

With the end of stream gated, `T` holding a ready slot does not read the marker; once the
slot is dispatched it does. Exempting it changes nothing for liveness (`net_dead_final`
holds either way). -/

def cfEos (eg : Bool) : NCfg where
  nN := 2
  N := 1
  src n := if n = 0 then some [0] else none
  edges := [(0, 1)]
  cap := 2
  slots _ := 1
  S _ := 1
  K _ := 1
  eosGate := eg

theorem eos_held : (runMoves (cfEos true) true [.emit 0, .eos 0, .read 0, .read 0] NSt.init).isNone =
    true := by decide

theorem eos_exempt :
    (runMoves (cfEos false) true [.emit 0, .eos 0, .read 0, .read 0] NSt.init).isSome = true := by
  decide

theorem eos_after_dispatch :
    ((runMoves (cfEos true) true [.emit 0, .eos 0, .read 0, .dispatch 1 0, .read 0, .finish 1 0, .eos 1]
      NSt.init).map (finalB (cfEos true))) = some true := by decide

/-! ### Too few slots: dev deadlocks, and so does the gate

Two sources deliver `1, 0` and `0, 1` to `J`, which has one slot: `J` opens timeslice 1 on
its first channel and refuses the other channel's 0 (the relayer's `Wait`). This is dev's own
requirement (`ReadPress.ce_dev_slots`); `net_dead_final_noWait` excludes it. -/

def cfSlots : NCfg where
  nN := 3
  N := 2
  src n := if n = 0 then some [1, 0] else if n = 1 then some [0, 1] else none
  edges := [(0, 2), (1, 2)]
  cap := 1
  slots _ := 1
  S _ := 1
  K _ := 1
  eosGate := true

def msSlots : List NMove := [.emit 0, .emit 1, .read 0, .emit 0]

theorem ce_slots (g : Bool) :
    Reach cfSlots g ((runMoves cfSlots g msSlots NSt.init).getD NSt.init) ∧
      Dead cfSlots g ((runMoves cfSlots g msSlots NSt.init).getD NSt.init) ∧
      ¬ Final cfSlots ((runMoves cfSlots g msSlots NSt.init).getD NSt.init) := by
  cases g <;>
  exact ⟨reach_of_runMoves _ (by decide), dead_of_deadB _ (by decide), by decide⟩

end DPL.RPN
