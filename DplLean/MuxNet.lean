import DplLean.ReadPressNet

/-!
# Several data processors in one device, inside a workflow (O2 51eaeadccbbb)

ktf's stack as grafted on remote/dev 6d5fac0a9646 (tip 8c3946c6e9a1, not on `dev`; cited at
8c3946c6e9a1). 51eaeadccbbb "run several data processors in one device (prototype, opt-in)":
`DPL_MUX_PROCESSORS="a,b[;c,d…]"` makes each group one device
(`DeviceSpecHelpers::muxDevices`, DeviceSpecHelpers.cxx:1897-2010). With adf0fc9c0859,
f877ec44e0e7 and 9d4cb517c597 the dispatch rules are:

* each input channel is received by the member whose inputs come from it
  (DataProcessingDevice.cxx:618-626);
* members run one at a time (`sharedDispatchLock`, DataProcessingDevice.cxx:501-511, held from
  after picking, 2753) unless all are labelled `thread-safe` (`serial`);
* an edge between two members is handed over in process (`sendInProcess`,
  DataProcessingHelpers.cxx:263-290): an inbox of `sendBufferSize + recvBufferSize` rounded up
  (238, `icap`), and what does not fit is *parked*, in order, never waiting; the receiver
  takes one message per pass (`receiveInProcess`, 292-318); a member with something parked
  is not run (`inProcessBlocked`, 320-331, checked at DataProcessingDevice.cxx:1555);
* everything else a member sends goes through the device's one outbound queue, drained in
  order under one `outboundMutex` (DataProcessingHelpers.cxx:107-195) as the member which
  queued it (f877ec44e0e7), with FairMQ sends which block when the peer's buffer is full
  (the default sending policy, SendingPolicy.cxx:98-106). The loop drains it too
  (`forwardInputs`, DataProcessingDevice.cxx:748; every oldest-possible announcement,
  `doSendOldestPossibleTimeframe`, DataProcessingHelpers.cxx:333-353).

## The model

`ReadPressNet`'s workflow (`base`: data processors `0 … nN-1` in topological order, FIFO
channels of capacity `cap`, `slots`, `S` streams, without readpress's gate, which is not in
O2) with a device `dev n` per processor. A move is `ReadPressNet`'s move (`exec` with
`g = false`) under `guard` (`mexec`), every channel accepting in `exec` (`big`), so that:

* a channel inside a device (`intern`) never refuses a send (parking);
* a send to another device needs room (`roomX`);
* a device is `stuck` while one of its members runs a timeslice whose send to another device
  has no room: the queue's head blocks the device's sends (`finish` of any member) and,
  with the loop draining or the dispatch on the loop's thread, its reads and dispatches
  (`frozen`); without a thread pool (`inl`) the device is also frozen while anything runs;
* a dispatch needs nothing parked on the sender's edges inside the device (`parkOK`), and
  with `serial` no other member running (`busy`).

## Results

* **Convexity is the exact condition.** `Conv`: every member of a device precedes, in the
  topological order, every consumer outside the device of what the device sends; i.e. no
  path between two members of a device leaves it, and the devices still form a DAG.
  - `mux_dead_final`, `mux_live`: with `Conv`, `cap ≥ 1`, `S ≥ 1` and `slots ≥ N` every
    dead state is the end and every run under `MProgress` reaches it, for any `serial`,
    `inl` and `icap`. The proof is `ReadPressNet`'s two inductions; the new step (`quiet`)
    is that, in a dead state whose later nodes are drained, no member of the device runs:
    its sends to other devices go to drained consumers (by `Conv`), and its sends inside
    never wait.
  - `ce_nonconvex`, `ce_nonconvex_dead`: without it, `P → A → B → C` with `A`, `C` in one
    device and `B` in another (`cap = 1`, 4 timeslices, one stream each, not serial, with a
    pool): `B` blocks sending to `C`'s device, which is stuck on `A`'s send to `B`. Dead,
    not done. `muxDevices` accepts this group (it checks labels, sources, time pipelining
    and policies, not paths; DeviceSpecHelpers.cxx:1914-1939, 1974). `conv_AB`, `ab_final`: the
    convex group `A`, `B` of the same chain finishes.
* **Memory** (`edge_bound`, `MMem`, with `SrcAlone`): a channel between devices holds at most
  `cap` messages; an edge inside a device at most `icap + S + 1` (inbox and parked, its
  sender's running streams, the end of stream). `ab_parked`: two messages on an inbox of
  one, and the sender not dispatched until the receiver takes one. Per device, what waits
  for its members is at most the sum over its input edges of these, plus `slots` per member
  (`ReadPressNet.MemInv`).

## Not modelled

The `info.parts` cap of 64 (one message per pass is modelled as one read); several messages
per send (`--burst`: the inner bound becomes `icap + S·B + 1`); the oldest-possible-timeslice
messages; sources as members (refused by `muxDevices`); a relayer which waits (`slots < N`,
as in `ReadPressNet`). Freezing a stuck device at once is a simplification: with a pool the
loop and the other members block at their next drain or queue push, a few moves later, which
adds only interleavings that end in the same frozen state.
-/

namespace DPL.Mux
open DPL DPL.RPN
open DPL.RP (cnt cnt_le_self cnt_zero_of sumTo)

/-- A workflow of data processors (`base`, as in `ReadPressNet`, without readpress's gate)
grouped into devices (`dev`), the inbox of an edge inside a device (`icap`), and per device
whether its members run one at a time (`serial`) and whether it runs without a thread pool
(`inl`: the dispatch runs on the loop's thread). -/
structure MCfg where
  base : NCfg
  icap : Nat
  dev : Nat → Nat
  serial : Nat → Bool
  inl : Nat → Bool

variable (mc : MCfg)

/-- An edge between two members of one device. -/
def intern (e : Nat) : Bool := mc.dev (prod mc.base e) == mc.dev (cons mc.base e)

/-- Every output channel to another device has room (a FairMQ send). -/
def roomX (s : NSt) (n : Nat) : Bool :=
  (outs mc.base n).all (fun e => intern mc e || decide ((s.q e).length < mc.base.cap))

/-- Nothing parked on the edges inside the device which `n` sends on. -/
def parkOK (s : NSt) (n : Nat) : Bool :=
  (outs mc.base n).all (fun e => !intern mc e || decide ((s.q e).length ≤ mc.icap))

def members (d : Nat) : List Nat := (List.range mc.base.nN).filter (fun m => mc.dev m == d)
def runs (s : NSt) (m : Nat) : Bool := (List.range mc.base.N).any (s.run m)
/-- A member's send to another device is blocked: the device's outbound queue is stuck. -/
def stuck (s : NSt) (d : Nat) : Bool := (members mc d).any (fun m => runs mc s m && !roomX mc s m)
def busy (s : NSt) (d : Nat) : Bool := (members mc d).any (runs mc s)
/-- The device's loop cannot read nor dispatch. -/
def frozen (s : NSt) (d : Nat) : Bool := stuck mc s d || (mc.inl d && busy mc s d)

/-- The extra conditions of a move in a device of several members. -/
def guard : NMove → NSt → Bool
  | .emit n, s => roomX mc s n
  | .eos n, s => roomX mc s n && !frozen mc s (mc.dev n)
  | .read e, s => !frozen mc s (mc.dev (cons mc.base e))
  | .dispatch n _, s => !frozen mc s (mc.dev n) && parkOK mc s n && (!mc.serial (mc.dev n) || !busy mc s (mc.dev n))
  | .finish n _, s => !stuck mc s (mc.dev n)

/-- Larger than every channel: the sockets' room is `roomX`, the inboxes never refuse. -/
def bigCap (s : NSt) : Nat := mc.base.cap + 1 + sumTo (fun e => (s.q e).length) (nE mc.base)

def big (s : NSt) : NCfg := { mc.base with cap := bigCap mc s }

/-- A move: `ReadPressNet`'s (dev, no gate), with every channel accepting, under `guard`. -/
def mexec (m : NMove) (s : NSt) : Option NSt :=
  if guard mc m s then exec (big mc s) false m s else none

inductive MReach : NSt → Prop
  | init : MReach NSt.init
  | step {s s' : NSt} (m : NMove) : MReach s → mexec mc m s = some s' → MReach s'

def MDead (s : NSt) : Prop := ∀ m, mexec mc m s = none

def mrun : List NMove → NSt → Option NSt
  | [], s => some s
  | m :: ms, s => (mexec mc m s).bind (mrun ms)

theorem mreach_of_mrun : ∀ {ms : List NMove} {s s' : NSt}, MReach mc s → mrun mc ms s = some s' → MReach mc s'
  | [], s, s', h, he => by simp [mrun] at he; exact he ▸ h
  | m :: ms, s, s', h, he => by
    simp only [mrun, Option.bind_eq_some_iff] at he
    obtain ⟨s1, h1, h2⟩ := he
    exact mreach_of_mrun (.step m h h1) h2

def mdeadB (s : NSt) : Bool := (allMoves mc.base).all (fun m => (mexec mc m s).isNone)

theorem mdead_of_mdeadB {s : NSt} (h : mdeadB mc s = true) : MDead mc s := by
  intro m
  simp only [mdeadB, List.all_eq_true] at h
  have hmem : ∀ m ∈ allMoves mc.base, mexec mc m s = none := fun m hm =>
    Option.isNone_iff_eq_none.mp (h m hm)
  have hex : exec (big mc s) false m s = none → mexec mc m s = none := by
    intro he; unfold mexec; split <;> simp_all
  cases m with
  | emit n =>
    by_cases hn : n < mc.base.nN
    · exact hmem _ (by simp [allMoves, hn])
    · apply hex; simp only [exec]; split
      · rfl
      · split
        · rfl
        · simp [big, hn]
  | eos n =>
    by_cases hn : n < mc.base.nN
    · exact hmem _ (by simp [allMoves, hn])
    · apply hex; simp [exec, big, hn]
  | read e =>
    by_cases he : e < nE mc.base
    · exact hmem _ (by simp [allMoves, he])
    · apply hex; simp [exec, big, nE]; intro h'; exact absurd h' (by simpa [nE] using he)
  | dispatch n t =>
    by_cases hn : n < mc.base.nN ∧ t < mc.base.N
    · exact hmem _ (by simp [allMoves, hn.1, hn.2])
    · apply hex; simp only [exec]; split
      · rename_i hc; exact absurd ⟨hc.1, hc.2.2.1⟩ hn
      · rfl
  | finish n t =>
    by_cases hn : n < mc.base.nN ∧ t < mc.base.N
    · exact hmem _ (by simp [allMoves, hn.1, hn.2])
    · apply hex; simp only [exec]; split
      · rename_i hc; exact absurd ⟨hc.1, hc.2.1⟩ hn
      · rfl

/-! ## Moves are `ReadPressNet`'s moves -/

theorem le_sumTo {f : Nat → Nat} : ∀ {n e : Nat}, e < n → f e ≤ sumTo f n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, h => by
    simp only [sumTo]
    by_cases he : e = n
    · subst he; omega
    · have := le_sumTo (f := f) (show e < n by omega); omega

theorem len_lt_big {s : NSt} {e : Nat} (he : e < nE mc.base) : (s.q e).length < bigCap mc s := by
  have := le_sumTo (f := fun e => (s.q e).length) he; unfold bigCap; omega

theorem room_big (s : NSt) (n : Nat) : room (big mc s) s n = true := by
  simp only [room, List.all_eq_true, decide_eq_true_eq]
  intro e he
  exact len_lt_big mc ((mem_outs mc.base).1 he).1

theorem mexec_exec {m : NMove} {s s' : NSt} (h : mexec mc m s = some s') :
    guard mc m s = true ∧ exec (big mc s) false m s = some s' := by
  unfold mexec at h; split at h
  · exact ⟨‹_›, h⟩
  · cases h

theorem inv_big {s s' : NSt} : Inv (big mc s) s' ↔ Inv mc.base s' :=
  ⟨fun h => ⟨h.chan, h.chanEos, h.run_disp, h.data_lt⟩, fun h => ⟨h.chan, h.chanEos, h.run_disp, h.data_lt⟩⟩

theorem guard_none {m : NMove} {s : NSt} (hg : guard mc m s = true) (h : mexec mc m s = none) :
    exec (big mc s) false m s = none := by
  unfold mexec at h; simpa [hg] using h

section ExecSome
variable (cf : NCfg) {s : NSt}

theorem exec_finish_ne {n t : Nat} (hn : n < cf.nN) (ht : t < cf.N) (hr : s.run n t = true)
    (hroom : room cf s n = true) : exec cf false (.finish n t) s ≠ none := by
  simp [exec, hn, ht, hr, hroom]

theorem exec_dispatch_ne {n t : Nat} (hn : n < cf.nN) (hsn : cf.src n = none) (ht : t < cf.N)
    (hc : complete cf s n t = true) (hrun : nRun cf s n < cf.S n) : exec cf false (.dispatch n t) s ≠ none := by
  simp [exec, hn, hsn, ht, hc, hrun]

theorem exec_read_data_ne {e t : Nat} {rest : List Msg} (he : e < nE cf) (hq : s.q e = .data t :: rest)
    (hw : (inSlot cf s (cons cf e) t || decide (occupied cf s (cons cf e) < cf.slots (cons cf e))) = true) :
    exec cf false (.read e) s ≠ none := by
  simp only [exec, he, ite_true, hq, gate, Bool.not_false, Bool.true_or, Bool.and_true, hw]; simp

theorem exec_read_eos_ne {e : Nat} {rest : List Msg} (he : e < nE cf) (hq : s.q e = .eos :: rest) :
    exec cf false (.read e) s ≠ none := by
  simp [exec, he, hq, gate]

theorem exec_eos_ne {n : Nat} (hn : n < cf.nN) (he : s.eosS n = false) (hroom : room cf s n = true)
    (hdr : drained cf s n = true) : exec cf false (.eos n) s ≠ none := by
  simp [exec, hn, he, hroom, hdr]

theorem exec_emit_ne {n : Nat} {o : List Nat} (hsn : cf.src n = some o) (hp : s.pos n < o.length)
    (hn : n < cf.nN) (hroom : room cf s n = true) : exec cf false (.emit n) s ≠ none := by
  simp only [exec, hsn]
  rw [List.getElem?_eq_getElem hp]
  simp [hn, hroom]

end ExecSome

theorem mreach_inv (hsrc : SrcOK mc.base) {s : NSt} (h : MReach mc s) : Inv mc.base s := by
  induction h with
  | init => exact inv_init mc.base
  | @step s s' m _ he ih =>
    obtain ⟨_, he⟩ := mexec_exec mc he
    exact (inv_big mc (s := s)).1 (inv_step (big mc s) (hsrc : SrcOK (big mc s)) ((inv_big mc).2 ih) he)

theorem mstep_dec {m : NMove} {s s' : NSt} (hi : Inv mc.base s)
    (h : mexec mc m s = some s') : measure mc.base s' < measure mc.base s := by
  obtain ⟨_, he⟩ := mexec_exec mc h
  exact step_dec (big mc s) ((inv_big mc).2 hi) he

/-! ## When processors may share a device -/

/-- **Convexity**: every member of a device precedes, in the topological order, every
consumer outside the device of what the device sends; equivalently (renumbering), no path
between two members of a device leaves it, and the devices form a DAG. -/
def Conv : Prop :=
  ∀ e < nE mc.base, intern mc e = false → ∀ k < mc.base.nN, mc.dev k = mc.dev (prod mc.base e) → k < cons mc.base e

theorem mem_members {d m : Nat} : m ∈ members mc d ↔ m < mc.base.nN ∧ mc.dev m = d := by
  simp [members]

section Dead
variable {mc}
variable {s : NSt} (hwf : WF mc.base) (hconv : Conv mc) (hcap : 1 ≤ mc.base.cap) (hd : MDead mc s)
include hwf hconv hcap hd

/-- In a dead state, once every node after `n` is drained, no member of `n`'s device runs. -/
theorem quiet (n : Nat) (hn : n < mc.base.nN)
    (ih : ∀ m, n < m → m < mc.base.nN → Drained mc.base s m) :
    ∀ m ∈ members mc (mc.dev n), runs mc s m = false ∧ roomX mc s m = true := by
  have hX : ∀ m ∈ members mc (mc.dev n), roomX mc s m = true := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := (mem_members mc).1 hm
    simp only [roomX, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    intro e he
    obtain ⟨he1, hp⟩ := (mem_outs mc.base).1 he
    cases hi : intern mc e
    · right
      have h1 := hconv e he1 hi n hn (by rw [hp, hm2])
      obtain ⟨_, h2, _⟩ := hwf e he1
      have := (ih (cons mc.base e) h1 h2).1 e ((mem_ins mc.base).2 ⟨he1, rfl⟩)
      rw [this]; simp; omega
    · left; rfl
  have hst : stuck mc s (mc.dev n) = false := by
    simp only [stuck, List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and]
    intro m hm _; simp [hX m hm]
  intro m hm
  refine ⟨?_, hX m hm⟩
  obtain ⟨hm1, hm2⟩ := (mem_members mc).1 hm
  simp only [runs, List.any_eq_false, List.mem_range]
  intro t ht hr
  exact exec_finish_ne (big mc s) hm1 ht hr (room_big mc s m)
    (guard_none mc (by simp [guard, hm2, hst]) (hd (.finish m t)))

theorem mdrain_step (hS : ∀ n, mc.base.src n = none → 1 ≤ mc.base.S n)
    (hslots : NoWaitAt mc.base s) (n : Nat) (hn : n < mc.base.nN)
    (ih : ∀ m, n < m → m < mc.base.nN → Drained mc.base s m) : Drained mc.base s n := by
  have hq := quiet hwf hconv hcap hd n hn ih
  have hmem : n ∈ members mc (mc.dev n) := by simp [members, hn]
  have hst : stuck mc s (mc.dev n) = false := by
    simp only [stuck, List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and]
    intro m hm _; simp [(hq m hm).2]
  have hbu : busy mc s (mc.dev n) = false := by
    simp only [busy, List.any_eq_false]; intro m hm; simp [(hq m hm).1]
  have hfr : frozen mc s (mc.dev n) = false := by simp [frozen, hst, hbu]
  have hrun : nRun mc.base s n = 0 := cnt_zero_of _ (fun t ht => by
    have := (hq n hmem).1
    simp only [runs, List.any_eq_false, List.mem_range] at this
    cases h : s.run n t
    · rfl
    · exact absurd h (this t ht))
  have hpark : parkOK mc s n = true := by
    simp only [parkOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    intro e he
    obtain ⟨he1, hp⟩ := (mem_outs mc.base).1 he
    obtain ⟨h1, h2, _⟩ := hwf e he1
    have := (ih (cons mc.base e) (by omega) h2).1 e ((mem_ins mc.base).2 ⟨he1, rfl⟩)
    right; rw [this]; simp
  have hready : mc.base.src n = none → nReady mc.base s n = 0 := fun hsn => cnt_zero_of _ (fun t ht => by
    cases hc : complete mc.base s n t
    · rfl
    · exfalso
      have h1 := hS n hsn
      exact exec_dispatch_ne (big mc s) hn hsn ht hc (show nRun mc.base s n < mc.base.S n by omega)
        (guard_none mc (by simp [guard, hfr, hpark, hbu]) (hd (.dispatch n t))))
  refine ⟨fun e he => ?_, hrun, hready⟩
  obtain ⟨he1, hc⟩ := (mem_ins mc.base).1 he
  have hd' := guard_none mc (by simp [guard, hc, hfr]) (hd (.read e))
  cases hqe : s.q e with
  | nil => rfl
  | cons m rest =>
    exfalso
    cases m with
    | data t => exact exec_read_data_ne (big mc s) he1 hqe (hslots e he1 t rest hqe) hd'
    | eos => exact exec_read_eos_ne (big mc s) he1 hqe hd'

theorem mdrain_down (hS : ∀ n, mc.base.src n = none → 1 ≤ mc.base.S n)
    (hslots : NoWaitAt mc.base s) : ∀ n, n < mc.base.nN → Drained mc.base s n := by
  have key : ∀ k n, n < mc.base.nN → mc.base.nN - n ≤ k → Drained mc.base s n := by
    intro k
    induction k with
    | zero => intro n hn hk; omega
    | succ k ih =>
      intro n hn hk
      exact mdrain_step hwf hconv hcap hd hS hslots n hn (fun m hm hm' => ih m hm' (by omega))
  exact fun n hn => key _ n hn (Nat.le_refl _)

theorem nothing_runs (hS : ∀ n, mc.base.src n = none → 1 ≤ mc.base.S n)
    (hslots : NoWaitAt mc.base s) (d : Nat) : stuck mc s d = false ∧ busy mc s d = false := by
  have hall := mdrain_down hwf hconv hcap hd hS hslots
  have hr : ∀ m ∈ members mc d, runs mc s m = false := by
    intro m hm
    obtain ⟨hm1, _⟩ := (mem_members mc).1 hm
    simp only [runs, List.any_eq_false, List.mem_range]
    intro t ht
    have := cnt_zero_false (hall m hm1).2.1 ht
    simp [this]
  constructor
  · simp only [stuck, List.any_eq_false]; intro m hm; simp [hr m hm]
  · simp only [busy, List.any_eq_false]; intro m hm; simp [hr m hm]

theorem mdone_step (hS : ∀ n, mc.base.src n = none → 1 ≤ mc.base.S n)
    (hslots : NoWaitAt mc.base s) (hi : Inv mc.base s) (hsrc : SrcOK mc.base) (n : Nat) (hn : n < mc.base.nN)
    (ih : ∀ m, m < n → Done mc.base s m) : Done mc.base s n := by
  have hall := mdrain_down hwf hconv hcap hd hS hslots
  obtain ⟨hempty, hrun, hready⟩ := hall n hn
  obtain ⟨hst, hbu⟩ := nothing_runs hwf hconv hcap hd hS hslots (mc.dev n)
  have hfr : frozen mc s (mc.dev n) = false := by simp [frozen, hst, hbu]
  have hX : roomX mc s n = true := by
    simp only [roomX, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    intro e he
    obtain ⟨he1, _⟩ := (mem_outs mc.base).1 he
    obtain ⟨_, h2, _⟩ := hwf e he1
    have := (hall (cons mc.base e) h2).1 e ((mem_ins mc.base).2 ⟨he1, rfl⟩)
    right; rw [this]; simp; omega
  cases hsn : mc.base.src n with
  | some o =>
    have hpos : o.length ≤ s.pos n := by
      apply Classical.byContradiction; intro hlt
      exact exec_emit_ne (big mc s) hsn (by omega) hn (room_big mc s n)
        (guard_none mc (by simp [guard, hX]) (hd (.emit n)))
    refine ⟨?_, (fun o' ho' => by rw [hsn] at ho'; cases ho'; exact hpos), fun h => by rw [hsn] at h; cases h⟩
    cases he : s.eosS n
    · exfalso
      have hdr : drained mc.base s n = true := by simp [drained, hsn, hpos]
      exact exec_eos_ne (big mc s) hn he (room_big mc s n) hdr
        (guard_none mc (by simp [guard, hX, hfr]) (hd (.eos n)))
    · rfl
  | none =>
    have hrcv : ∀ e ∈ ins mc.base n, ∀ t < mc.base.N, s.rcv e t = true := by
      intro e he t ht
      obtain ⟨he1, hc⟩ := (mem_ins mc.base).1 he
      obtain ⟨h1, _, _⟩ := hwf e he1
      rw [hc] at h1
      rcases hi.chan e he1 t (out_of_done hsrc (ih _ h1) ht) with h | h
      · exact h
      · rw [hempty e he] at h; cases h
    have heos : ∀ e ∈ ins mc.base n, s.eosR e = true := by
      intro e he
      obtain ⟨he1, hc⟩ := (mem_ins mc.base).1 he
      obtain ⟨h1, _, _⟩ := hwf e he1
      rw [hc] at h1
      rcases hi.chanEos e he1 (ih _ h1).1 with h | h
      · exact h
      · rw [hempty e he] at h; cases h
    have hdisp : ∀ t < mc.base.N, s.disp n t = true := by
      intro t ht
      have := cnt_zero_false (hready hsn) ht
      simp only [complete, Bool.and_eq_false_iff, List.all_eq_false, Bool.not_eq_false'] at this
      rcases this with ⟨e, he, h⟩ | h
      · rw [hrcv e he t ht] at h; exact absurd rfl h
      · exact h
    have hrun' : ∀ t < mc.base.N, s.run n t = false := fun t ht => cnt_zero_false hrun ht
    have hocc : occupied mc.base s n = 0 := cnt_zero_of _ (fun t ht => by simp [inSlot, hdisp t ht])
    refine ⟨?_, (fun o ho => by rw [hsn] at ho; cases ho), fun _ t ht => ⟨hdisp t ht, hrun' t ht⟩⟩
    cases he : s.eosS n
    · exfalso
      have hall' : (ins mc.base n).all s.eosR = true := List.all_eq_true.2 heos
      have hdr : drained mc.base s n = true := by simp [drained, hsn, hall', hocc, hrun]
      exact exec_eos_ne (big mc s) hn he (room_big mc s n) hdr
        (guard_none mc (by simp [guard, hX, hfr]) (hd (.eos n)))
    · rfl

theorem mdone_up (hS : ∀ n, mc.base.src n = none → 1 ≤ mc.base.S n)
    (hslots : NoWaitAt mc.base s) (hi : Inv mc.base s) (hsrc : SrcOK mc.base) :
    ∀ n, n < mc.base.nN → Done mc.base s n := by
  have key : ∀ k n, n < k → n < mc.base.nN → Done mc.base s n := by
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ k ih =>
      intro n hn hnN
      exact mdone_step hwf hconv hcap hd hS hslots hi hsrc n hnN (fun m hm => ih m (by omega) (by omega))
  exact fun n hn => key _ n (Nat.lt_succ_self n) hn

end Dead

/-- **Liveness with several data processors per device**: if every group is convex
(`Conv`), with `cap ≥ 1`, `S ≥ 1` and a relayer which never waits, every dead state is the
end — for any `serial`, `inl` and `icap`. -/
theorem mdead_final_of_noWait (hwf : WF mc.base) (hconv : Conv mc) (hsrc : SrcOK mc.base)
    (hcap : 1 ≤ mc.base.cap) (hS : ∀ n, mc.base.src n = none → 1 ≤ mc.base.S n)
    {s : NSt} (hi : Inv mc.base s) (hslots : NoWaitAt mc.base s) (hd : MDead mc s) : Final mc.base s := by
  have hdone := mdone_up hwf hconv hcap hd hS hslots hi hsrc
  have hdrain := mdrain_down hwf hconv hcap hd hS hslots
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
    have hq := (hdrain (cons mc.base e) h2).1 e ((mem_ins mc.base).2 ⟨he, rfl⟩)
    have heos : s.eosR e = true := by
      rcases hi.chanEos e he (hdone (prod mc.base e) (by omega)).1 with h | h
      · exact h
      · rw [hq] at h; cases h
    simp [hq, heos]

theorem mux_dead_final (hwf : WF mc.base) (hconv : Conv mc) (hsrc : SrcOK mc.base)
    (hcap : 1 ≤ mc.base.cap) (hS : ∀ n, mc.base.src n = none → 1 ≤ mc.base.S n)
    (hslots : ∀ n, mc.base.N ≤ mc.base.slots n) {s : NSt} (hr : MReach mc s) (hd : MDead mc s) :
    Final mc.base s :=
  have hi := mreach_inv mc hsrc hr
  mdead_final_of_noWait mc hwf hconv hsrc hcap hS hi (noWait_of_slots mc.base hslots hi) hd

/-! ## Liveness -/

def MStep (s s' : NSt) : Prop := ∃ m, mexec mc m s = some s'
def MRun (r : Nat → NSt) : Prop := ∀ n, MStep mc (r n) (r (n + 1)) ∨ r (n + 1) = r n
def MProgress (r : Nat → NSt) : Prop :=
  ∀ n, (∃ s', MStep mc (r n) s') → ∃ m, n ≤ m ∧ MStep mc (r m) (r (m + 1))

theorem mfirst_step {r : Nat → NSt} (hr : MRun mc r) :
    ∀ (d k : Nat), MStep mc (r (k + d)) (r (k + d + 1)) →
      ∃ m, k ≤ m ∧ r m = r k ∧ MStep mc (r m) (r (m + 1))
  | 0, k, h => ⟨k, Nat.le_refl _, rfl, h⟩
  | d + 1, k, h => by
    rcases hr k with hs | he
    · exact ⟨k, Nat.le_refl _, rfl, hs⟩
    · obtain ⟨m, hm, hmr, hms⟩ := mfirst_step hr d (k + 1) (by
        have e1 : k + 1 + d = k + (d + 1) := by omega
        rw [e1]; exact h)
      exact ⟨m, by omega, hmr.trans he, hms⟩

theorem mreach_run {r : Nat → NSt} (h0 : r 0 = NSt.init) (hr : MRun mc r) : ∀ n, MReach mc (r n)
  | 0 => h0 ▸ .init
  | n + 1 => by
    rcases hr n with ⟨m, hm⟩ | he
    · exact .step m (mreach_run h0 hr n) hm
    · rw [he]; exact mreach_run h0 hr n

/-- **The workflow finishes** when every group is convex: every run from the start which does
not stop while a move is enabled reaches the end (`slots ≥ N`). -/
theorem mux_live (hwf : WF mc.base) (hconv : Conv mc) (hsrc : SrcOK mc.base)
    (hcap : 1 ≤ mc.base.cap) (hS : ∀ n, mc.base.src n = none → 1 ≤ mc.base.S n)
    (hslots : ∀ n, mc.base.N ≤ mc.base.slots n)
    (r : Nat → NSt) (h0 : r 0 = NSt.init) (hr : MRun mc r) (hp : MProgress mc r) :
    ∃ n, Final mc.base (r n) := by
  have hreach := mreach_run mc h0 hr
  have key : ∀ k n, measure mc.base (r n) = k → ∃ j, Final mc.base (r j) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro n hk
      by_cases hd : MDead mc (r n)
      · exact ⟨n, mux_dead_final mc hwf hconv hsrc hcap hS hslots (hreach n) hd⟩
      · have hex : ∃ s', MStep mc (r n) s' := by
          apply Classical.byContradiction; intro hn
          apply hd; intro m
          cases he : mexec mc m (r n) with
          | none => rfl
          | some s' => exact absurd ⟨s', m, he⟩ hn
        obtain ⟨m₀, hm₀, hs₀⟩ := hp n hex
        obtain ⟨m, _, hmr, ⟨mv, hms⟩⟩ := mfirst_step mc hr (m₀ - n) n
          (by rw [Nat.add_sub_cancel' hm₀]; exact hs₀)
        have hlt := mstep_dec mc (mreach_inv mc hsrc (hreach m)) hms
        rw [hmr, hk] at hlt
        exact ih _ hlt (m + 1) rfl
  exact key _ 0 rfl

/-! ## Memory -/

/-- Sources are not members of a shared device (`muxDevices` refuses them). -/
def SrcAlone : Prop := ∀ e < nE mc.base, intern mc e = true → mc.base.src (prod mc.base e) = none

/-- At most `cap` messages on a channel between devices; on an edge inside a device, what is
in the inbox and parked plus what its sender still computes is at most `icap + S` (`+ 1`
for the end of stream). -/
structure MMem (s : NSt) : Prop where
  ext : ∀ e < nE mc.base, intern mc e = false → (s.q e).length ≤ mc.base.cap
  int : ∀ e < nE mc.base, intern mc e = true →
    (s.q e).length + nRun mc.base s (prod mc.base e) ≤
      mc.icap + mc.base.S (prod mc.base e) + (if s.eosS (prod mc.base e) then 1 else 0)

theorem nRun_other (cf : NCfg) {s : NSt} {n n' t : Nat} {b : Bool} (h : n' ≠ n) :
    nRun cf { s with run := upd2 s.run n t b } n' = nRun cf s n' :=
  RP.cnt_congr _ (fun u _ => by simp [upd2_apply, h])

theorem nRun_set (cf : NCfg) {s : NSt} {n t : Nat} (hr : s.run n t = false) (ht : t < cf.N) :
    nRun cf { s with run := upd2 s.run n t true } n = nRun cf s n + 1 :=
  RP.cnt_set (by exact hr) (by simp [upd2_apply]) cf.N ht (fun u _ hu => by simp [upd2_apply, hu])

theorem nRun_clear (cf : NCfg) {s : NSt} {n t : Nat} (hr : s.run n t = true) (ht : t < cf.N) :
    nRun cf { s with run := upd2 s.run n t false } n + 1 = nRun cf s n :=
  (RP.cnt_set (p := fun u => upd2 s.run n t false n u) (q := s.run n) (by simp [upd2_apply]) hr cf.N ht
    (fun u _ hu => by simp [upd2_apply, hu])).symm

theorem roomX_lt {s : NSt} {n e : Nat} (h : roomX mc s n = true) (he : e ∈ outs mc.base n)
    (hi : intern mc e = false) : (s.q e).length < mc.base.cap := by
  simp only [roomX, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h e he with h | h
  · rw [hi] at h; cases h
  · exact h

theorem roomX_of_stuck {s : NSt} {n t : Nat} (h : stuck mc s (mc.dev n) = false) (hn : n < mc.base.nN)
    (ht : t < mc.base.N) (hr : s.run n t = true) : roomX mc s n = true := by
  simp only [stuck, List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and] at h
  have hrun : runs mc s n = true := by simp only [runs, List.any_eq_true, List.mem_range]; exact ⟨t, ht, hr⟩
  have := h n ((mem_members mc).2 ⟨hn, rfl⟩) hrun
  cases hx : roomX mc s n
  · rw [hx] at this; exact absurd rfl this
  · rfl

theorem parkOK_le {s : NSt} {n e : Nat} (h : parkOK mc s n = true) (he : e ∈ outs mc.base n)
    (hi : intern mc e = true) : (s.q e).length ≤ mc.icap := by
  simp only [parkOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h e he with h | h
  · rw [hi] at h; cases h
  · exact h

theorem mmem_init : MMem mc NSt.init where
  ext _ _ _ := by simp [NSt.init]
  int _ _ _ := by
    have : nRun mc.base NSt.init 0 = 0 := cnt_zero_of _ (fun _ _ => rfl)
    simp [NSt.init, nRun, cnt_zero_of _ (fun _ _ => rfl)]

theorem read_shrinks {cf : NCfg} {g : Bool} {e0 : Nat} {s s' : NSt} (h : exec cf g (.read e0) s = some s') :
    (∀ e, (s'.q e).length ≤ (s.q e).length) ∧ s'.run = s.run ∧ s'.eosS = s.eosS := by
  simp only [exec] at h
  split at h
  · cases hq : s.q e0 with
    | nil => rw [hq] at h; cases h
    | cons mm rest =>
      have hle : ∀ e, ((upd s.q e0 rest) e).length ≤ (s.q e).length := by
        intro e; simp only [upd]; split
        · subst_vars; rw [hq]; simp
        · exact Nat.le_refl _
      rw [hq] at h
      cases mm with
      | data t =>
        simp only at h; split at h
        · cases h; exact ⟨hle, rfl, rfl⟩
        · cases h
      | eos =>
        simp only at h; split at h
        · cases h; exact ⟨hle, rfl, rfl⟩
        · cases h
  · cases h

theorem mmem_step (hsa : SrcAlone mc) {m : NMove} {s s' : NSt} (hi : Inv mc.base s) (hm : MMem mc s)
    (h : mexec mc m s = some s') : MMem mc s' := by
  obtain ⟨hg, h⟩ := mexec_exec mc h
  -- channels pushed by `n` (`outs n`) and the others
  have hpush : ∀ {n : Nat} {mm : Msg} {e : Nat},
      (push (big mc s) s n mm e).length = (s.q e).length + (if prod mc.base e = n ∧ e < nE mc.base then 1 else 0) := by
    intro n mm e
    rw [push_length]
    by_cases h1 : e < nE mc.base ∧ prod mc.base e = n
    · have : e ∈ outs (big mc s) n := (mem_outs (big mc s)).2 h1
      simp [this, h1.1, h1.2]
    · have : e ∉ outs (big mc s) n := fun h2 => h1 ((mem_outs (big mc s)).1 h2)
      simp only [this, ite_false]
      split
      · rename_i h3; exact absurd ⟨h3.2, h3.1⟩ h1
      · rfl
  cases m with
  | emit n =>
    simp only [exec] at h
    split at h
    · cases h
    · rename_i o hso
      split at h
      · cases h
      · split at h
        · rename_i hc; cases h
          refine ⟨fun e he hie => ?_, fun e he hie => ?_⟩
          · show (push (big mc s) s n _ e).length ≤ _
            rw [hpush]; split
            · rename_i h1
              have := roomX_lt mc hg ((mem_outs mc.base).2 ⟨he, h1.1⟩) hie; omega
            · have := hm.ext e he hie; omega
          · show (push (big mc s) s n _ e).length + _ ≤ _
            rw [hpush]; split
            · rename_i h1
              have hso' : mc.base.src n = some o := hso
              have := hsa e he hie; rw [h1.1, hso'] at this; cases this
            · exact hm.int e he hie
        · cases h
  | eos n =>
    simp only [exec] at h
    split at h
    · rename_i hc; cases h
      simp only [guard, Bool.and_eq_true] at hg
      refine ⟨fun e he hie => ?_, fun e he hie => ?_⟩
      · show (push (big mc s) s n _ e).length ≤ _
        rw [hpush]; split
        · rename_i h1
          have := roomX_lt mc hg.1 ((mem_outs mc.base).2 ⟨he, h1.1⟩) hie; omega
        · have := hm.ext e he hie; omega
      · show (push (big mc s) s n _ e).length + nRun mc.base s (prod mc.base e) ≤
          mc.icap + mc.base.S (prod mc.base e) + (if (upd s.eosS n true) (prod mc.base e) then 1 else 0)
        rw [hpush]
        have h0 := hm.int e he hie
        by_cases h1 : prod mc.base e = n
        · have hsn := hsa e he hie
          rw [h1] at hsn h0 ⊢
          have hdr : drained mc.base s n = true := hc.2.2.2
          simp only [drained, hsn, Bool.and_eq_true, decide_eq_true_eq] at hdr
          have hr0 : nRun mc.base s n = 0 := hdr.2
          simp only [hc.2.1, upd_same, he, and_self, ite_true] at h0 ⊢
          simp at h0; omega
        · simp only [h1, false_and, ite_false, upd_ne _ _ h1]; simpa using h0
    · cases h
  | read e0 =>
    obtain ⟨hle, hrun, hes⟩ := read_shrinks h
    refine ⟨fun e he hie => Nat.le_trans (hle e) (hm.ext e he hie), fun e he hie => ?_⟩
    have : nRun mc.base s' (prod mc.base e) = nRun mc.base s (prod mc.base e) := by unfold nRun; rw [hrun]
    rw [this, hes]; exact Nat.le_trans (Nat.add_le_add_right (hle e) _) (hm.int e he hie)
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
      simp only [guard, Bool.and_eq_true] at hg
      refine ⟨fun e he hie => hm.ext e he hie, fun e he hie => ?_⟩
      show (s.q e).length + nRun mc.base { s with disp := upd2 s.disp n t true, run := upd2 s.run n t true }
        (prod mc.base e) ≤ _
      have hrun' : nRun mc.base { s with disp := upd2 s.disp n t true, run := upd2 s.run n t true } =
          nRun mc.base { s with run := upd2 s.run n t true } := rfl
      rw [hrun']
      by_cases h1 : prod mc.base e = n
      · rw [h1, nRun_set mc.base hr ht]
        have := parkOK_le mc hg.1.2 ((mem_outs mc.base).2 ⟨he, h1⟩) hie
        have hrS' : nRun mc.base s n < mc.base.S n := hrS
        split <;> omega
      · rw [nRun_other mc.base h1]; exact hm.int e he hie
    · cases h
  | finish n t =>
    simp only [exec] at h
    split at h
    · rename_i hc; cases h
      obtain ⟨hn, ht, hr, _⟩ := hc
      simp only [guard, Bool.not_eq_true'] at hg
      have hX := roomX_of_stuck mc hg hn ht hr
      refine ⟨fun e he hie => ?_, fun e he hie => ?_⟩
      · show (push (big mc s) s n _ e).length ≤ _
        rw [hpush]; split
        · rename_i h1
          have := roomX_lt mc hX ((mem_outs mc.base).2 ⟨he, h1.1⟩) hie; omega
        · have := hm.ext e he hie; omega
      · show (push (big mc s) s n _ e).length + nRun mc.base { s with run := upd2 s.run n t false } (prod mc.base e) ≤
          mc.icap + mc.base.S (prod mc.base e) + (if s.eosS (prod mc.base e) then 1 else 0)
        rw [hpush]
        have h0 := hm.int e he hie
        by_cases h1 : prod mc.base e = n
        · rw [h1] at h0 ⊢
          have := nRun_clear mc.base hr ht
          simp only [he, and_self, ite_true]; omega
        · simp only [h1, false_and, ite_false]; rw [nRun_other mc.base h1]; simpa using h0
    · cases h

theorem mreach_mem (hsrc : SrcOK mc.base) (hsa : SrcAlone mc) {s : NSt} (h : MReach mc s) : MMem mc s := by
  induction h with
  | init => exact mmem_init mc
  | @step s s' m hr he ih => exact mmem_step mc hsa (mreach_inv mc hsrc hr) ih he

/-- **Memory per edge**: a channel between devices holds at most `cap` messages, an edge
inside a device at most `icap + S + 1` (inbox, parked, and the end of stream): a sender
with something parked is not run, but its streams already running still hand over. -/
theorem edge_bound (hsrc : SrcOK mc.base) (hsa : SrcAlone mc) {s : NSt} (h : MReach mc s) {e : Nat}
    (he : e < nE mc.base) :
    (s.q e).length ≤ (if intern mc e then mc.icap + mc.base.S (prod mc.base e) + 1 else mc.base.cap) := by
  have hm := mreach_mem mc hsrc hsa h
  cases hie : intern mc e
  · simpa using hm.ext e he hie
  · have := hm.int e he hie
    simp only [ite_true]; split at this <;> omega

/-! ## The counterexample: a group which is not convex

`P → A → B → C`, with `A` and `C` in one device and `B` in another (`DPL_MUX_PROCESSORS="A,C"`,
which `DeviceSpecHelpers::muxDevices` accepts). Channels hold one message. -/

def cfChain (dev : Nat → Nat) : MCfg where
  base := { nN := 4, N := 4, src := fun n => if n = 0 then some [0, 1, 2, 3] else none,
            edges := [(0, 1), (1, 2), (2, 3)], cap := 1, slots := fun _ => 4, S := fun _ => 1,
            K := fun _ => 1, eosGate := false }
  icap := 1
  dev := dev
  serial := fun _ => false
  inl := fun _ => false

/-- `A` (1) and `C` (3) share device 1. -/
def cfAC : MCfg := cfChain (fun n => if n = 3 then 1 else n)

def acMoves : List NMove :=
  [.emit 0, .read 0, .dispatch 1 0, .finish 1 0, .read 1, .dispatch 2 0, .finish 2 0,
   .emit 0, .read 0, .dispatch 1 1, .finish 1 1, .read 1, .dispatch 2 1,
   .emit 0, .read 0, .dispatch 1 2, .finish 1 2,
   .emit 0, .read 0, .dispatch 1 3, .eos 0]

/-- `B` waits for `C`'s device to read, which waits for `A`'s send to `B`: dead, not done. -/
theorem ce_nonconvex :
    (mrun cfAC acMoves NSt.init).map (fun s => (mdeadB cfAC s, finalB cfAC.base s)) = some (true, false) := by
  decide

theorem ce_nonconvex_dead :
    ∃ s, MReach cfAC s ∧ MDead cfAC s ∧ ¬ Final cfAC.base s := by
  cases h : mrun cfAC acMoves NSt.init with
  | none => exact absurd h (by decide)
  | some s =>
    have hd : (mdeadB cfAC s, finalB cfAC.base s) = (true, false) := by
      have := ce_nonconvex; rw [h] at this; simpa using this
    simp only [Prod.mk.injEq] at hd
    exact ⟨s, mreach_of_mrun cfAC .init h, mdead_of_mdeadB cfAC hd.1, by simp [Final, hd.2]⟩

/-- The same workflow with `A` and `B` in one device (convex): `Conv` holds, so it always
finishes (`mux_live`); `A`, `C` is not convex. -/
def cfAB : MCfg := cfChain (fun n => if n = 2 then 1 else n)

theorem conv_AB : Conv cfAB := by unfold Conv; decide

theorem not_conv_AC : ¬ Conv cfAC := by unfold Conv; decide

/-- In `cfAB`, `A`'s sends to `B` are handed over and parked: `A` finishes timeslices while
`B` lags, up to the inbox, and the run reaches the end. -/
def abMoves : List NMove :=
  [.emit 0, .read 0, .dispatch 1 0, .finish 1 0, .emit 0, .read 0, .dispatch 1 1, .finish 1 1,
   .read 1, .dispatch 2 0, .finish 2 0, .read 1, .dispatch 2 1,
   .read 2, .dispatch 3 0, .finish 3 0, .finish 2 1, .read 2, .dispatch 3 1, .finish 3 1,
   .emit 0, .read 0, .dispatch 1 2, .finish 1 2, .read 1, .dispatch 2 2, .finish 2 2,
   .read 2, .dispatch 3 2, .finish 3 2,
   .emit 0, .read 0, .dispatch 1 3, .finish 1 3, .read 1, .dispatch 2 3, .finish 2 3,
   .read 2, .dispatch 3 3, .finish 3 3,
   .eos 0, .read 0, .eos 1, .read 1, .eos 2, .read 2, .eos 3]

theorem ab_final : (mrun cfAB abMoves NSt.init).map (finalB cfAB.base) = some true := by decide

/-- The parked message: after `A` finished two timeslices `B` has not read, the edge holds
two (inbox of 1, one parked) and `A` is not dispatched again until `B` takes one. -/
theorem ab_parked :
    (mrun cfAB (abMoves.take 8) NSt.init).map (fun s => ((s.q 1).length,
      (mexec cfAB (.emit 0) s).bind (mexec cfAB (.read 0)) |>.bind (mexec cfAB (.dispatch 1 2)) |>.isSome)) =
      some (2, false) := by
  decide

end DPL.Mux
