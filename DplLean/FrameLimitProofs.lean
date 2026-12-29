import DplLean.FrameLimit
import DplLean.OutboundFindings

/-!
# A source at its timeframe limit always goes on, with the fixes of O2 #16410

Proofs about the model of FrameLimit.lean (what it stands for, and leaves out, is there), for every
number of timeframes `N`, limit `L` and second source `M`, and for every interleaving of the sources,
the sink's loop and its pool thread. A run is any sequence of enabled steps.

Liveness:

* `terminates`: no run is longer than `400 (N + M) + 440` steps, whatever the flags (`mu_dec`: every step
  decreases `mu`). So no fairness is assumed beyond this: something which can move does, sooner or later.
* **`live_one`**: one channel, both fixes, any `N`, any `L ≥ 1`, with or without a pool: a reachable state where
  nothing moves has everything sent, processed and reported. `reaches_dead`: there is one after any state.
* **`live_two`**: with the second source, any `M`: with a pool the two fixes are enough; without a pool
  `callbackAtEos` is needed as well (`stall_two_inputs` in FrameLimit.lean without it).
  The limited source sends everything, all is processed. What is NOT true is that the last report is always `N`:
  if the limited source ends first it is `M` (`report_other`), as a completed channel no longer counts
  (src/TimesliceIndex.cxx:152-175). No source waits for it any more then.
* `live_hold_two`: without the first fix `L ≥ 2` does not stop, given the second fix or no pool.

In flight (one channel):

* `inflight_le`, `unfinished_le`: never more than `L` sent and not consumed, or not processed.
* `unfinished_reached`: with the first fix `L` is reached, for every `L`, also once a timeframe was counted.
* `unfinished_hold`: with the hold, without the first fix and without a pool, at most `L - 1` once a timeframe was
  counted. Before, `L` are sent at the start (`reach_fill`). With a pool it is false: `hold_pool_reaches`, while
  a timeframe is still being dispatched after the announcement which follows it was counted.

Safety:

* `no_overtake`: on the source's channel nothing older follows an announcement, for any flags, so with
  `releaseFirst`; `reported_finished`: what the sink reports is processed.
* In the model of Outbound.lean the release is `Ev.fin` and the announcement `scan`, `readD`, `ann`. `Ev.fin` is
  possible at any time after the outputs, and an announcement before or after it, so
  `DPL.Outbound.no_overtake` covers both orders as it is. `outbound_release_first` and
  `outbound_release_last` are the two orders of #16410 there. That a run of this model is a run of Outbound's is
  not proved.

`last_reported` (one channel, both fixes): `lastTimeslice` is never ahead of what the sink reported, except between the
loop's announcement and the callback right after it (`last_pending`: the value to report is then in the cache).
-/

namespace DPL.FrameLimit

/-! ## The channels -/

/-- What a source has announced last, after `k` timeframes. -/
def annOf (c : Cfg) (k : Nat) : Nat := if c.hold && !c.releaseFirst then k - 1 else k

theorem annOf_le (c : Cfg) (k : Nat) : annOf c k ≤ k := by unfold annOf; split <;> omega
theorem annOf_mono (c : Cfg) {a b : Nat} (h : a ≤ b) : annOf c a ≤ annOf c b := by
  unfold annOf; split <;> omega

def annd (c : Cfg) (sent : Nat) (mid : Bool) : Nat := annOf c (if mid then sent - 1 else sent)

/-- What may follow what on a channel: after an announcement `v` no data older than `v`. -/
def R (c : Cfg) : Msg → Msg → Prop
  | .ann v, .data t => v ≤ t ∧ (c.hold = true → c.releaseFirst = false → 0 < v → v < t)
  | .ann v, .ann w => v ≤ w
  | .data t, .data u => t < u
  | .data _, .ann _ => True
  | .eos, _ => False
  | _, .eos => True

def Bd (c : Cfg) (sent : Nat) (mid : Bool) : Msg → Prop
  | .ann v => v ≤ annd c sent mid
  | .data t => t < sent
  | .eos => True

/-- The oldest possible input of the channel once `q` is read. -/
def la (o : Nat) (q : List Msg) : Nat := q.foldl (fun o m => match m with | .ann v => v | _ => o) o

structure Ch (c : Cfg) (n sent : Nat) (mid eosS : Bool) (q : List Msg) (old : Nat) (done : Bool) : Prop where
  le : sent ≤ n
  fin : eosS = true → sent = n ∧ mid = false
  dn : done = true → q = [] ∧ eosS = true
  op : eosS = true → done = false → Msg.eos ∈ q
  ne : eosS = false → Msg.eos ∉ q
  last : la old q = annd c sent mid
  pw : (Msg.ann old :: q).Pairwise (R c)
  bd : ∀ e ∈ Msg.ann old :: q, Bd c sent mid e

theorem pw_snoc {c : Cfg} {l : List Msg} {m : Msg} (h : l.Pairwise (R c)) (hm : ∀ e ∈ l, R c e m) :
    (l ++ [m]).Pairwise (R c) := by
  rw [List.pairwise_append]
  exact ⟨h, by simp, by simpa using hm⟩

theorem Ch.send {c n sent q old done} (h : Ch c n sent false false q old done) (hl : sent < n) :
    Ch c n (sent + 1) true false (q ++ [.data sent]) old done := by
  have hd : done = false := by cases hh : done; rfl; have := (h.dn hh).2; cases this
  have ha : annd c (sent + 1) true = annd c sent false := by simp [annd]
  refine ⟨hl, by simp, by simp [hd], by simp, by simpa using h.ne rfl, ?_, ?_, ?_⟩
  · simpa [la, List.foldl_append, ha] using h.last
  · rw [← List.cons_append]
    refine pw_snoc h.pw fun e he => ?_
    have hb := h.bd e he
    have h2 := annOf_le c sent
    cases e with
    | ann v =>
      simp only [Bd, annd] at hb
      refine ⟨by simp at hb; omega, fun h3 h4 h5 => ?_⟩
      simp [annOf, h3, h4] at hb; omega
    | data t => simpa [R, Bd] using hb
    | eos => exact absurd he (by simpa using h.ne rfl)
  · intro e he
    rw [← List.cons_append, List.mem_append] at he
    rcases he with he | he
    · have hb := h.bd e he
      cases e with
      | ann v => simpa [Bd, ha] using hb
      | data t => simp only [Bd] at hb ⊢; omega
      | eos => trivial
    · simp at he; subst he; simp [Bd]

theorem Ch.ann {c n sent q old done} (h : Ch c n sent true false q old done) :
    Ch c n sent false false (q ++ [.ann (annOf c sent)]) old done := by
  have hd : done = false := by cases hh : done; rfl; have := (h.dn hh).2; cases this
  have ha : annd c sent true ≤ annOf c sent := by simp only [annd]; exact annOf_mono c (by simp)
  refine ⟨h.le, by simp, by simp [hd], by simp, by simpa using h.ne rfl, ?_, ?_, ?_⟩
  · simp [la, List.foldl_append, annd]
  · rw [← List.cons_append]
    refine pw_snoc h.pw fun e he => ?_
    have hb := h.bd e he
    cases e with
    | ann v => simp only [Bd] at hb; simp only [R]; omega
    | data t => trivial
    | eos => exact absurd he (by simpa using h.ne rfl)
  · intro e he
    rw [← List.cons_append, List.mem_append] at he
    rcases he with he | he
    · have hb := h.bd e he
      cases e with
      | ann v =>
        have h0 : annd c sent false = annOf c sent := by simp [annd]
        simp only [Bd] at hb ⊢; omega
      | data t => exact hb
      | eos => trivial
    · simp at he; subst he; simp [Bd, annd]

theorem Ch.eos {c n q old done} (h : Ch c n n false false q old done) :
    Ch c n n false true (q ++ [.eos]) old done := by
  have hd : done = false := by cases hh : done; rfl; have := (h.dn hh).2; cases this
  refine ⟨h.le, by simp, by simp [hd], by simp, by simp, ?_, ?_, ?_⟩
  · simpa [la, List.foldl_append] using h.last
  · rw [← List.cons_append]
    refine pw_snoc h.pw fun e he => ?_
    cases e with
    | eos => exact absurd he (by simpa using h.ne rfl)
    | _ => trivial
  · intro e he
    rw [← List.cons_append, List.mem_append] at he
    rcases he with he | he
    · exact h.bd e he
    · simp at he; subst he; trivial

theorem Ch.notDone {c n sent mid eosS m q old done} (h : Ch c n sent mid eosS (m :: q) old done) :
    done = false := by
  cases hh : done; rfl; have := (h.dn hh).1; cases this

theorem Ch.rData {c n sent mid eosS t q old done} (h : Ch c n sent mid eosS (.data t :: q) old done) :
    Ch c n sent mid eosS q old done := by
  have hd := h.notDone
  have hp := h.pw
  simp only [List.pairwise_cons] at hp
  refine ⟨h.le, h.fin, by simp [hd], fun a b => by simpa using h.op a b, fun a => by simpa using h.ne a, ?_, ?_, ?_⟩
  · simpa [la] using h.last
  · simp only [List.pairwise_cons]
    exact ⟨fun e he => hp.1 e (by simp [he]), hp.2.2⟩
  · intro e he; apply h.bd; simp at he ⊢; rcases he with he | he <;> simp [he]

theorem Ch.rAnn {c n sent mid eosS v q old done} (h : Ch c n sent mid eosS (.ann v :: q) old done) :
    Ch c n sent mid eosS q v done := by
  have hd := h.notDone
  have hp := h.pw
  simp only [List.pairwise_cons] at hp
  refine ⟨h.le, h.fin, by simp [hd], fun a b => by simpa using h.op a b, fun a => by simpa using h.ne a, ?_, ?_, ?_⟩
  · simpa [la] using h.last
  · simp only [List.pairwise_cons]; exact hp.2
  · intro e he; apply h.bd; simp at he ⊢; rcases he with he | he <;> simp [he]

theorem Ch.rEos {c n sent mid eosS q old done} (h : Ch c n sent mid eosS (.eos :: q) old done) :
    q = [] ∧ Ch c n sent mid eosS q old true := by
  have hp := h.pw
  simp only [List.pairwise_cons] at hp
  have hq : q = [] := by
    cases q with
    | nil => rfl
    | cons e _ => exact absurd (hp.2.1 e (by simp)) (by cases e <;> simp [R])
  subst hq
  have he : eosS = true := by cases hh : eosS; exact absurd (by simp) (h.ne hh); rfl
  refine ⟨rfl, h.le, h.fin, by simp [he], by simp, by simp, ?_, by simp, ?_⟩
  · simpa [la] using h.last
  · intro e hm; apply h.bd; simp at hm ⊢; exact .inl hm

theorem Ch.oldLe {c n sent mid eosS v q old done} (h : Ch c n sent mid eosS (.ann v :: q) old done) : old ≤ v := by
  have hp := h.pw
  simp only [List.pairwise_cons] at hp
  simpa [R] using hp.1 (.ann v) (by simp)

theorem Ch.dataGe {c n sent mid eosS t q old done} (h : Ch c n sent mid eosS q old done)
    (ht : Msg.data t ∈ q) : old ≤ t := by
  have hp := h.pw
  simp only [List.pairwise_cons] at hp
  exact (hp.1 _ ht).1

/-! ## The steps, one constructor per branch -/

inductive Tr (c : Cfg) (s : St) : St → Prop
  | srcRecv {v r} : s.mid = false → s.sent < c.N → s.consumed + c.L ≤ s.sent → s.fb = v :: r →
      Tr c s { s with consumed := v, fb := r }
  | srcSend : s.mid = false → s.sent < c.N → s.sent < s.consumed + c.L →
      Tr c s { s with q1 := s.q1 ++ [.data s.sent], sent := s.sent + 1, mid := true }
  | srcAnn : s.mid = true → Tr c s { s with q1 := s.q1 ++ [.ann (annOf c s.sent)], mid := false }
  | srcEos : s.mid = false → s.sent = c.N → s.eosS = false →
      Tr c s { s with q1 := s.q1 ++ [.eos], eosS := true }
  | s2Send : s.mid2 = false → s.eosS2 = false → s.sent2 < c.M.getD 0 →
      Tr c s { s with q2 := s.q2 ++ [.data s.sent2], sent2 := s.sent2 + 1, mid2 := true }
  | s2Ann : s.mid2 = true → Tr c s { s with q2 := s.q2 ++ [.ann (annOf c s.sent2)], mid2 := false }
  | s2Eos : s.mid2 = false → s.eosS2 = false → s.sent2 = c.M.getD 0 →
      Tr c s { s with q2 := s.q2 ++ [.eos], eosS2 := true }
  | topAnn : s.pc = .top → c.pool = true → s.last < output c s →
      Tr c s { recompute c s with last := output c s, pc := if c.callbackInLoop then .cb else .async }
  | topNo : s.pc = .top → c.pool = true → output c s ≤ s.last → Tr c s { recompute c s with pc := .async }
  | topNp : s.pc = .top → c.pool = false → Tr c s { s with pc := .async }
  | cb : s.pc = .cb → Tr c s { report s with pc := .async }
  | asyncRun {ts v} : s.pc = .async → s.task = some (ts, v) →
      Tr c s { s with task := none, last := max s.last v, pc := .wait }
  | asyncNo : s.pc = .async → Tr c s { s with pc := .wait }
  | wake : s.pc = .wait → (s.active = true ∨ s.compl = true ∨ s.q1 ≠ [] ∨ s.q2 ≠ []) →
      Tr c s { s with active := false, compl := false, pc := .recv1 }
  | r1nil : s.pc = .recv1 → s.q1 = [] → Tr c s { s with pc := .recv2 }
  | r1data {t q} : s.pc = .recv1 → s.q1 = .data t :: q →
      Tr c s { relay t s with q1 := q, active := true, pc := .recv2 }
  | r1ann {v q} : s.pc = .recv1 → s.q1 = .ann v :: q →
      Tr c s { domain c v { s with old1 := v } with q1 := q, active := true, pc := .cb1 }
  | r1eos {q} : s.pc = .recv1 → s.q1 = .eos :: q →
      Tr c s { domain c s.old1 { s with done1 := true } with
        q1 := q, active := true, pc := if c.callbackAtEos then .cb1 else .recv2 }
  | cb1 : s.pc = .cb1 → Tr c s { report s with pc := .recv2 }
  | r2nil : s.pc = .recv2 → s.q2 = [] → Tr c s { s with pc := .disp }
  | r2data {t q} : s.pc = .recv2 → s.q2 = .data t :: q →
      Tr c s { relay t s with q2 := q, active := true, pc := .disp }
  | r2ann {v q} : s.pc = .recv2 → s.q2 = .ann v :: q →
      Tr c s { domain c v { s with old2 := v } with q2 := q, active := true, pc := .cb2 }
  | r2eos {q} : s.pc = .recv2 → s.q2 = .eos :: q →
      Tr c s { domain c s.old2 { s with done2 := true } with
        q2 := q, active := true, pc := if c.callbackAtEos then .cb2 else .disp }
  | cb2 : s.pc = .cb2 → Tr c s { report s with pc := .disp }
  | dispNone : s.pc = .disp → s.slots = [] → Tr c s { s with pc := .top }
  | dispQ : s.pc = .disp → s.slots ≠ [] → c.pool = true → s.th = .idle →
      Tr c s { s with th := .queued, pc := .top }
  | dispBusy : s.pc = .disp → c.pool = true → s.th ≠ .idle → Tr c s { s with pc := .top }
  | dispInl : s.pc = .disp → s.slots ≠ [] → c.pool = false →
      Tr c s { recompute c s with slots := [], active := true, pc := .top }
  | pick : s.th = .queued → Tr c s { recompute c s with th := .batch s.slots }
  | free {t r} : s.th = .batch (t :: r) →
      Tr c s { s with th := .batch r, mark := some t, slots := s.slots.filter (· != t) }
  | release : s.th = .batch [] → Tr c s { s with th := .idle, mark := none, compl := true, active := true }

theorem tr_loop {c : Cfg} {s s' : St} (hs : loop c s = some s') : Tr c s s' := by
  cases hp : s.pc <;> simp only [loop, hp] at hs
  case top =>
    by_cases h : c.pool = true
    · simp only [h, ite_true] at hs
      split at hs
      · cases hs; exact .topAnn hp h (by assumption)
      · cases hs; exact .topNo hp h (by rename_i hh; exact Nat.not_lt.mp hh)
    · simp only [h] at hs; cases hs; exact .topNp hp (by simpa using h)
  case cb => cases hs; exact .cb hp
  case async =>
    split at hs
    · rename_i ht; split at hs <;> cases hs
      · exact .asyncRun hp ht
      · exact .asyncNo hp
    · cases hs; exact .asyncNo hp
  case wait =>
    split at hs
    · cases hs; rename_i h; exact .wake hp (by simpa [or_assoc] using h)
    · cases hs
  case recv1 =>
    split at hs <;> rename_i h <;> cases hs
    · exact .r1nil hp h
    · exact .r1data hp h
    · exact .r1ann hp h
    · exact .r1eos hp h
  case cb1 => cases hs; exact .cb1 hp
  case recv2 =>
    split at hs <;> rename_i h <;> cases hs
    · exact .r2nil hp h
    · exact .r2data hp h
    · exact .r2ann hp h
    · exact .r2eos hp h
  case cb2 => cases hs; exact .cb2 hp
  case disp =>
    split at hs
    · cases hs; rename_i h; exact .dispNone hp (by simpa using h)
    · rename_i h
      have h : s.slots ≠ [] := by simpa using h
      split at hs
      · rename_i h2; split at hs <;> cases hs
        · exact .dispQ hp h h2 (by assumption)
        · exact .dispBusy hp h2 (by assumption)
      · cases hs; rename_i h2; exact .dispInl hp h (by simpa using h2)

theorem tr_of_step {c : Cfg} {s s' : St} {m : Mv} (hs : step c s m = some s') : Tr c s s' := by
  cases m <;> simp only [step] at hs
  case loop => exact tr_loop hs
  case srcRecv =>
    split at hs
    · rename_i h; split at hs <;> cases hs; exact .srcRecv h.1 h.2.1 h.2.2 (by assumption)
    · cases hs
  case free => split at hs <;> cases hs; exact .free (by assumption)
  case release => split at hs <;> cases hs; exact .release (by assumption)
  all_goals (split at hs <;> cases hs; rename_i h)
  case srcSend => exact .srcSend h.1 h.2.1 h.2.2
  case srcAnn => exact .srcAnn h
  case srcEos => exact .srcEos h.1 h.2.1 h.2.2
  case s2Send => exact .s2Send h.1 h.2.1 h.2.2
  case s2Ann => exact .s2Ann h
  case s2Eos => exact .s2Eos h.1 h.2.1 h.2.2
  case pick => exact .pick h

/-! ## The first part of the invariant: channels, oldest possible input, thread -/

structure Inv1 (c : Cfg) (s : St) : Prop where
  ch1 : Ch c c.N s.sent s.mid s.eosS s.q1 s.old1 s.done1
  ch2 : Ch c (c.M.getD 0) s.sent2 s.mid2 s.eosS2 s.q2 s.old2 s.done2
  oi : if s.done1 then (if s.done2 then s.oldIn = s.old1 ∨ s.oldIn = s.old2 else s.oldIn = s.old2)
       else if s.done2 then s.oldIn = s.old1 else s.oldIn = min s.old1 s.old2
  one : c.M = none → s.oldIn = s.old1 ∧ s.done2 = true

theorem inv1_init (c : Cfg) : Inv1 c (init c) := by
  have ha : annd c 0 false = 0 := by simp [annd, annOf]
  refine ⟨⟨by simp [init], by simp [init], by simp [init], by simp [init], by simp [init], ?_, by simp [init], ?_⟩,
    ⟨by simp [init], ?_, by simp [init], by simp [init], by simp [init], ?_, by simp [init], ?_⟩, ?_, ?_⟩
  · simp [init, la, ha]
  · simp [init, Bd]
  · cases h : c.M <;> simp [init, h]
  · simp [init, la, ha]
  · simp [init, Bd]
  · simp [init]
  · intro h; simp [init, h]

theorem inv1_tr {c : Cfg} {s s' : St} (h : Inv1 c s) (hs : Tr c s s') : Inv1 c s' := by
  obtain ⟨h1, h2, oi, one⟩ := h
  have e1 : ∀ {b}, s.mid = b → s.sent < c.N ∨ b = true → s.eosS = false := by
    intro b hb h; cases hh : s.eosS; rfl; have := h1.fin hh; rcases h with h | h
    · omega
    · simp_all
  cases hs <;> try exact ⟨h1, h2, oi, one⟩
  case srcSend hm hn _ =>
    have he := e1 hm (.inl hn)
    rw [hm, he] at h1
    exact ⟨by simpa [he] using h1.send hn, h2, oi, one⟩
  case srcAnn hm =>
    have he := e1 hm (.inr rfl)
    rw [hm, he] at h1
    exact ⟨by simpa [he] using h1.ann, h2, oi, one⟩
  case srcEos hm hn he =>
    rw [hm, he, hn] at h1
    exact ⟨by simpa [hn, hm] using h1.eos, h2, oi, one⟩
  case s2Send hm he hn =>
    rw [hm, he] at h2
    exact ⟨h1, by simpa [he] using h2.send hn, oi, one⟩
  case s2Ann hm =>
    have he : s.eosS2 = false := by cases hh : s.eosS2; rfl; have := (h2.fin hh).2; simp_all
    rw [hm, he] at h2
    exact ⟨h1, by simpa [he] using h2.ann, oi, one⟩
  case s2Eos hm he hn =>
    rw [hm, he, hn] at h2
    exact ⟨h1, by simpa [hn, hm] using h2.eos, oi, one⟩
  case r1data hp hq => rw [hq] at h1; exact ⟨h1.rData, h2, oi, one⟩
  case r2data hp hq => rw [hq] at h2; exact ⟨h1, h2.rData, oi, one⟩
  case r1ann v q hp hq =>
    rw [hq] at h1
    have hd := h1.notDone
    refine ⟨h1.rAnn, h2, ?_, ?_⟩ <;> simp only [domain, recompute, setIn, hd] at *
    · cases h : s.done2 <;> simp
    · intro hM; have := one hM; simp [this.2]
  case r2ann v q hp hq =>
    rw [hq] at h2
    have hd := h2.notDone
    refine ⟨h1, h2.rAnn, ?_, ?_⟩ <;> simp only [domain, recompute, setIn, hd] at *
    · cases h : s.done1 <;> simp
    · intro hM; have := one hM; simp at this
  case r1eos q hp hq =>
    rw [hq] at h1
    obtain ⟨rfl, h1'⟩ := h1.rEos
    have hd := h1.notDone
    refine ⟨h1', h2, ?_, ?_⟩ <;> simp only [domain, recompute, setIn, hd] at *
    · cases h : s.done2 <;> simp_all
    · intro hM; have := one hM; simp [this]
  case r2eos q hp hq =>
    rw [hq] at h2
    obtain ⟨rfl, h2'⟩ := h2.rEos
    have hd := h2.notDone
    refine ⟨h1, h2', ?_, ?_⟩ <;> simp only [domain, recompute, setIn, hd] at *
    · cases h : s.done1 <;> simp_all
    · intro hM; have := one hM; simp at this

/-! ## The thread and the slots -/

structure Inv2 (c : Cfg) (s : St) : Prop where
  nd : s.slots.Nodup
  mn : (∀ l, s.th ≠ .batch l) → s.mark = none
  qd : s.th = .queued → s.slots ≠ []
  bt : ∀ l, s.th = .batch l → l.Nodup ∧ ∀ x ∈ l, x ∈ s.slots
  np : c.pool = false → s.th = .idle
  sl : s.slots ≠ [] → s.th = .idle → s.active = true ∨ s.compl = true ∨
    s.pc ∈ [.recv1, .cb1, .recv2, .cb2, .disp]

theorem inv2_init (c : Cfg) : Inv2 c (init c) := by
  constructor <;> simp [init]

theorem relay_nodup {t : Nat} {s : St} (h : s.slots.Nodup) : (relay t s).slots.Nodup := by
  simp only [relay]; split
  · exact h
  · rename_i ht; rw [List.nodup_append]; refine ⟨h, by simp, ?_⟩
    intro a ha b hb; simp at hb; subst hb; rintro rfl; exact ht ha

theorem relay_sub {t : Nat} {s : St} {x : Nat} (h : x ∈ s.slots) : x ∈ (relay t s).slots := by
  simp only [relay]; split <;> simp [h]

theorem relay_mem {t : Nat} {s : St} {x : Nat} (h : x ∈ (relay t s).slots) : x ∈ s.slots ∨ x = t := by
  simp only [relay] at h; split at h
  · exact .inl h
  · simpa using h

theorem inv2_tr {c : Cfg} {s s' : St} (h : Inv2 c s) (hs : Tr c s s') : Inv2 c s' := by
  obtain ⟨nd, mk, qd, bt, np, sl⟩ := h
  cases hs <;> try exact ⟨nd, mk, qd, bt, np, sl⟩
  case r1data t q hp hq =>
    exact ⟨relay_nodup nd, mk, fun h h2 => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (qd h)
      have := relay_sub (t := t) hx; simp [show (relay t s).slots = [] from h2] at this,
      fun l h => ⟨(bt l h).1, fun x hx => relay_sub ((bt l h).2 x hx)⟩, np, by simp⟩
  case r2data t q hp hq =>
    exact ⟨relay_nodup nd, mk, fun h h2 => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (qd h)
      have := relay_sub (t := t) hx; simp [show (relay t s).slots = [] from h2] at this,
      fun l h => ⟨(bt l h).1, fun x hx => relay_sub ((bt l h).2 x hx)⟩, np, by simp⟩
  case pick hq =>
    refine ⟨nd, by simp, by simp, fun l h => ?_, ?_, by simp⟩
    · simp at h; subst h; exact ⟨nd, fun x h => h⟩
    · intro h; have := np h; simp_all
  case free t r hq =>
    have hb := bt _ hq
    refine ⟨nd.filter _, by simp, by simp, fun l h => ?_, ?_, by simp⟩
    · simp at h; subst h
      have h1 := List.nodup_cons.mp hb.1
      refine ⟨h1.2, fun x hx => ?_⟩
      simp only [List.mem_filter]
      refine ⟨hb.2 x (by simp [hx]), ?_⟩
      simp; rintro rfl; exact h1.1 hx
    · intro h; have := np h; simp_all
  case release hq =>
    exact ⟨nd, by simp, by simp, by simp, by simp, by simp⟩
  case topAnn hp _ _ =>
    refine ⟨nd, mk, qd, bt, np, fun a b => ?_⟩
    have := sl a b; simp [hp] at this
    rcases this with h | h
    · exact .inl h
    · exact .inr (.inl h)
  case dispQ hp hs hpl ht =>
    exact ⟨nd, fun h => mk (by simp [ht]), fun _ => hs, by simp, by simp [hpl], by simp⟩
  case dispInl hp hs hpl =>
    have := np hpl
    exact ⟨by simp, mk, by simp [this, recompute], by simp [this, recompute], np, by simp⟩
  all_goals
    refine ⟨nd, mk, qd, bt, np, ?_⟩
    simp_all [recompute, report, domain, setIn]

/-! ## Oldest possible output -/

theorem le_minL {x : Nat} : ∀ {l : List Nat} {m : Nat}, x ≤ minL m l ↔ x ≤ m ∧ ∀ t ∈ l, x ≤ t
  | [], m => by simp [minL]
  | a :: l, m => by
    have := @le_minL x l (min m a)
    simp only [minL, List.foldl_cons] at this ⊢
    rw [this]; simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h3⟩

theorem le_output {c : Cfg} {s : St} {x : Nat} : x ≤ output c s ↔
    x ≤ s.oldIn ∧ (∀ t ∈ s.slots, x ≤ t) ∧ (c.hold = true → ∀ t, s.mark = some t → x ≤ t) := by
  simp only [output]
  split
  · rename_i t h
    split
    · rename_i h2; rw [Nat.le_min, le_minL]; simp [h, h2, and_assoc]
    · rename_i h2; rw [le_minL]; simp [h2]
  · rename_i h; rw [le_minL]; simp [h]

theorem output_congr {c : Cfg} {s s' : St} (h1 : s'.oldIn = s.oldIn) (h2 : s'.slots = s.slots)
    (h3 : s'.mark = s.mark) : output c s' = output c s := by simp [output, h1, h2, h3]

theorem output_mono {c : Cfg} {s s' : St} (h1 : s.oldIn ≤ s'.oldIn) (h2 : s'.slots = s.slots)
    (h3 : s'.mark = s.mark) : output c s ≤ output c s' := by
  have h := (le_output (c := c) (s := s)).mp (Nat.le_refl _)
  rw [le_output, h2, h3]; exact ⟨by omega, h.2⟩

/-- The last value the sink reported. -/
def rep (s : St) : Nat := s.fb.getLast?.getD s.consumed

theorem rep_mem (s : St) : rep s ∈ s.consumed :: s.fb := by
  unfold rep
  cases h : s.fb.getLast? with
  | none => simp
  | some v => simp [List.mem_of_getLast? h]

theorem rep_report (s : St) : rep (report s) = s.cache := by simp [rep, report]

/-! ## The values only grow: reported ≤ cached ≤ oldest possible output -/

theorem Inv1.oldIn_le1 {c : Cfg} {s : St} (h : Inv1 c s) (hd : s.done1 = false) : s.oldIn ≤ s.old1 := by
  have := h.oi; rw [hd] at this; cases h2 : s.done2 <;> simp [h2] at this <;> omega
theorem Inv1.oldIn_le2 {c : Cfg} {s : St} (h : Inv1 c s) (hd : s.done2 = false) : s.oldIn ≤ s.old2 := by
  have := h.oi; rw [hd] at this; cases h2 : s.done1 <;> simp [h2] at this <;> omega

theorem ch1_done {c s m q} (h : Inv1 c s) (hq : s.q1 = m :: q) : s.done1 = false := by
  have := h.ch1; rw [hq] at this; exact this.notDone
theorem ch2_done {c s m q} (h : Inv1 c s) (hq : s.q2 = m :: q) : s.done2 = false := by
  have := h.ch2; rw [hq] at this; exact this.notDone

structure Inv3 (c : Cfg) (s : St) : Prop where
  srt : (s.consumed :: s.fb).Pairwise (· ≤ ·)
  fc : ∀ x ∈ s.consumed :: s.fb, x ≤ s.cache
  lc : s.last ≤ s.cache
  tc : ∀ ts v, s.task = some (ts, v) → v ≤ s.cache
  co : s.cache ≤ output c s
  bud : s.sent ≤ s.consumed + c.L

theorem inv3_init (c : Cfg) : Inv3 c (init c) := by constructor <;> simp [init]

theorem Inv3.recompute {c : Cfg} {s : St} (h : Inv3 c s) : Inv3 c (recompute c s) :=
  ⟨h.srt, fun x hx => Nat.le_trans (h.fc x hx) h.co, Nat.le_trans h.lc h.co,
   fun ts v ht => Nat.le_trans (h.tc ts v ht) h.co, Nat.le_refl _, h.bud⟩

theorem Inv3.report {c : Cfg} {s : St} (h : Inv3 c s) : Inv3 c (report s) := by
  refine ⟨?_, ?_, h.lc, h.tc, h.co, h.bud⟩
  · show (s.consumed :: (s.fb ++ [s.cache])).Pairwise _
    rw [← List.cons_append, List.pairwise_append]
    exact ⟨h.srt, by simp, by simpa using h.fc⟩
  · intro x hx
    have hx : x ∈ s.consumed :: (s.fb ++ [s.cache]) := hx
    rw [← List.cons_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h.fc x hx
    · simp at hx; subst hx; exact Nat.le_refl _

theorem Inv3.domain {c : Cfg} {s : St} {v : Nat} (h : Inv3 c s) (hm : s.oldIn ≤ (setIn s).oldIn) :
    Inv3 c (domain c v s) := by
  have ho : s.cache ≤ output c (setIn s) := Nat.le_trans h.co (output_mono hm rfl rfl)
  refine ⟨h.srt, fun x hx => Nat.le_trans (h.fc x hx) ho, Nat.le_trans h.lc ho, ?_, Nat.le_refl _, h.bud⟩
  intro ts w hw
  have hw : (if s.last < output c (setIn s) then some (v, output c (setIn s)) else s.task) = some (ts, w) := hw
  show w ≤ output c (setIn s)
  split at hw
  · cases hw; exact Nat.le_refl _
  · exact Nat.le_trans (h.tc ts w hw) ho

theorem Inv3.relay {c : Cfg} {s : St} {t : Nat} (h : Inv3 c s) (ht : s.oldIn ≤ t) : Inv3 c (relay t s) := by
  refine ⟨h.srt, h.fc, h.lc, h.tc, ?_, h.bud⟩
  have h1 := le_output.mp h.co
  refine le_output.mpr ⟨h1.1, fun x hx => ?_, h1.2.2⟩
  rcases relay_mem hx with hx | rfl
  · exact h1.2.1 x hx
  · exact Nat.le_trans h1.1 ht

theorem inv3_tr {c : Cfg} {s s' : St} (i1 : Inv1 c s) (i2 : Inv2 c s) (h : Inv3 c s) (hs : Tr c s s') :
    Inv3 c s' := by
  have hh := h
  obtain ⟨srt, fc, lc, tc, co, bud⟩ := h
  have out := le_output.mp co
  cases hs <;> try exact ⟨srt, fc, lc, tc, co, bud⟩
  case srcRecv v r hm hn hc hf =>
    rw [hf] at srt fc
    refine ⟨(List.pairwise_cons.mp srt).2, fun x hx => fc x (List.mem_cons_of_mem _ hx), lc, tc, co, ?_⟩
    have := (List.pairwise_cons.mp srt).1 v (by simp)
    simp only; omega
  case srcSend hm hn hc => exact ⟨srt, fc, lc, tc, co, by simp only; omega⟩
  case topAnn hp hpl hl =>
    obtain ⟨a, b, l, d, e, f⟩ := hh.recompute
    exact ⟨a, b, Nat.le_refl _, d, e, f⟩
  case topNo =>
    obtain ⟨a, b, l, d, e, f⟩ := hh.recompute
    exact ⟨a, b, l, d, e, f⟩
  case cb => obtain ⟨a, b, l, d, e, f⟩ := hh.report; exact ⟨a, b, l, d, e, f⟩
  case cb1 => obtain ⟨a, b, l, d, e, f⟩ := hh.report; exact ⟨a, b, l, d, e, f⟩
  case cb2 => obtain ⟨a, b, l, d, e, f⟩ := hh.report; exact ⟨a, b, l, d, e, f⟩
  case asyncRun ts v hp ht =>
    exact ⟨srt, fc, Nat.max_le.mpr ⟨lc, tc ts v ht⟩, by simp, co, bud⟩
  case r1data t q hp hq =>
    have ht : s.old1 ≤ t := i1.ch1.dataGe (by simp [hq])
    have := i1.oldIn_le1 (ch1_done i1 hq)
    obtain ⟨a, b, l, d, e, f⟩ := hh.relay (t := t) (by omega); exact ⟨a, b, l, d, e, f⟩
  case r2data t q hp hq =>
    have ht : s.old2 ≤ t := i1.ch2.dataGe (by simp [hq])
    have := i1.oldIn_le2 (ch2_done i1 hq)
    obtain ⟨a, b, l, d, e, f⟩ := hh.relay (t := t) (by omega); exact ⟨a, b, l, d, e, f⟩
  case r1ann v q hp hq =>
    have hd := ch1_done i1 hq
    have hv : s.old1 ≤ v := by have := i1.ch1; rw [hq] at this; exact this.oldLe
    have h0 : Inv3 c { s with old1 := v } := ⟨srt, fc, lc, tc, co, bud⟩
    obtain ⟨a, b, l, d, e, f⟩ := h0.domain (v := v) (by
      have := i1.oi; simp only [setIn, hd] at this ⊢
      cases h : s.done2 <;> simp [h] at this ⊢ <;> omega)
    exact ⟨a, b, l, d, e, f⟩
  case r2ann v q hp hq =>
    have hd := ch2_done i1 hq
    have hv : s.old2 ≤ v := by have := i1.ch2; rw [hq] at this; exact this.oldLe
    have h0 : Inv3 c { s with old2 := v } := ⟨srt, fc, lc, tc, co, bud⟩
    obtain ⟨a, b, l, d, e, f⟩ := h0.domain (v := v) (by
      have := i1.oi; simp only [setIn, hd] at this ⊢
      cases h : s.done1 <;> simp [h] at this ⊢ <;> omega)
    exact ⟨a, b, l, d, e, f⟩
  case r1eos q hp hq =>
    have hd := ch1_done i1 hq
    have h0 : Inv3 c { s with done1 := true } := ⟨srt, fc, lc, tc, co, bud⟩
    obtain ⟨a, b, l, d, e, f⟩ := h0.domain (v := s.old1) (by
      have := i1.oi; simp only [setIn, hd] at this ⊢
      cases h : s.done2 <;> simp [h] at this ⊢ <;> omega)
    exact ⟨a, b, l, d, e, f⟩
  case r2eos q hp hq =>
    have hd := ch2_done i1 hq
    have h0 : Inv3 c { s with done2 := true } := ⟨srt, fc, lc, tc, co, bud⟩
    obtain ⟨a, b, l, d, e, f⟩ := h0.domain (v := s.old2) (by
      have := i1.oi; simp only [setIn, hd] at this ⊢
      cases h : s.done1 <;> simp [h] at this ⊢ <;> omega)
    exact ⟨a, b, l, d, e, f⟩
  case dispInl hp hsl hpl =>
    obtain ⟨a, b, l, d, e, f⟩ := hh.recompute
    have h1 := le_output.mp e
    exact ⟨a, b, l, d, le_output.mpr ⟨h1.1, by simp, h1.2.2⟩, f⟩
  case pick => obtain ⟨a, b, l, d, e, f⟩ := hh.recompute; exact ⟨a, b, l, d, e, f⟩
  case free t r hq =>
    refine ⟨srt, fc, lc, tc, le_output.mpr ⟨out.1, fun x hx => out.2.1 x (List.mem_filter.mp hx).1, ?_⟩, bud⟩
    intro _ x hx
    simp at hx; subst hx; exact out.2.1 t ((i2.bt _ hq).2 t (by simp))
  case release => exact ⟨srt, fc, lc, tc, le_output.mpr ⟨out.1, out.2.1, by simp⟩, bud⟩

/-! ## What the sink still has to report -/

/-- With a pool and `callbackInLoop`. -/
structure InvP (c : Cfg) (s : St) : Prop where
  lr : s.pc ≠ .cb → s.last ≤ rep s
  tr : ∀ ts v, s.task = some (ts, v) → v ≤ rep s ∨ s.pc ∈ [.cb1, .recv2, .cb2, .disp, .top, .cb]
  up : s.pc ∈ [.cb, .async, .wait] → s.active = true ∨ s.compl = true ∨ s.th ≠ .idle ∨ output c s ≤ s.last

theorem invP_init (c : Cfg) : InvP c (init c) := by constructor <;> simp [init]

theorem domain_last (c : Cfg) (v : Nat) (s : St) : (domain c v s).last = s.last := rfl
theorem domain_rep (c : Cfg) (v : Nat) (s : St) : rep (domain c v s) = rep s := rfl

theorem invP_tr {c : Cfg} {s s' : St} (hc : c.callbackInLoop = true) (hpool : c.pool = true)
    (i3 : Inv3 c s) (h : InvP c s) (hs : Tr c s s') : InvP c s' := by
  obtain ⟨lr, tr, up⟩ := h
  have hrc : rep s ≤ s.cache := i3.fc _ (rep_mem s)
  cases hs <;> try exact ⟨lr, tr, up⟩
  case srcRecv v r hm hn hc hf =>
    have hr : rep { s with consumed := v, fb := r } = rep s := by
      simp only [rep, hf]; cases r <;> simp [List.getLast?_cons]
    exact ⟨by rw [hr]; exact lr, by rw [hr]; exact tr, up⟩
  case topAnn hp hpl hl => simp only [hc]; exact ⟨by simp, by simp, fun _ => .inr (.inr (.inr (Nat.le_refl _)))⟩
  case topNo hp hpl hl =>
    have h1 := lr (by simp [hp])
    refine ⟨fun _ => h1, fun ts v ht => .inl ?_, fun _ => .inr (.inr (.inr hl))⟩
    have := i3.tc ts v ht; have := i3.co
    show v ≤ rep s; omega
  case topNp hp hpl => simp [hpool] at hpl
  case cb hp =>
    refine ⟨fun _ => ?_, fun ts v ht => .inl ?_, fun _ => up (by simp [hp])⟩
    · show s.last ≤ rep (report s); rw [rep_report]; exact i3.lc
    · show v ≤ rep (report s); rw [rep_report]; exact i3.tc ts v ht
  case cb1 hp =>
    refine ⟨fun _ => ?_, by simp, by simp⟩
    show s.last ≤ rep (report s); rw [rep_report]; exact i3.lc
  case cb2 hp =>
    refine ⟨fun _ => ?_, by simp, by simp⟩
    show s.last ≤ rep (report s); rw [rep_report]; exact i3.lc
  case asyncRun ts v hp ht =>
    have h1 := lr (by simp [hp])
    have h2 : v ≤ rep s := by have := tr ts v ht; simpa [hp] using this
    refine ⟨fun _ => Nat.max_le.mpr ⟨h1, h2⟩, by simp, fun _ => ?_⟩
    rcases up (by simp [hp]) with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (Nat.le_trans h (Nat.le_max_left ..))))
  case asyncNo hp =>
    exact ⟨fun _ => lr (by simp [hp]), fun ts v ht => .inl (by have := tr ts v ht; simp [hp] at this; exact this),
      fun _ => up (by simp [hp])⟩
  case wake hp _ =>
    exact ⟨fun _ => lr (by simp [hp]), fun ts v ht => .inl (by have := tr ts v ht; simp [hp] at this; exact this), by simp⟩
  case r1ann v q hp hq => exact ⟨fun _ => lr (by simp [hp]), by simp, by simp⟩
  case r2ann v q hp hq => exact ⟨fun _ => lr (by simp [hp]), by simp, by simp⟩
  case r1eos q hp hq =>
    exact ⟨fun _ => lr (by simp [hp]), fun _ _ _ => .inr (by split <;> simp), by split <;> simp⟩
  case r2eos q hp hq =>
    exact ⟨fun _ => lr (by simp [hp]), fun _ _ _ => .inr (by split <;> simp), by split <;> simp⟩
  case pick => exact ⟨lr, tr, fun _ => .inr (.inr (.inl (by simp)))⟩
  case free => exact ⟨lr, tr, fun _ => .inr (.inr (.inl (by simp)))⟩
  case release => exact ⟨lr, tr, fun _ => .inl rfl⟩
  case dispInl hp hsl hpl => simp [hpool] at hpl
  case r1nil hp _ => exact ⟨fun _ => lr (by simp [hp]), by simp, by simp⟩
  case r1data hp _ => exact ⟨fun _ => lr (by simp [hp]), by simp, by simp⟩
  case r2nil hp _ => exact ⟨fun _ => lr (by simp [hp]), by simp, by simp⟩
  case r2data hp _ => exact ⟨fun _ => lr (by simp [hp]), by simp, by simp⟩
  case dispNone hp _ => exact ⟨fun _ => lr (by simp [hp]), by simp, by simp⟩
  case dispQ hp _ _ _ => exact ⟨fun _ => lr (by simp [hp]), by simp, by simp⟩
  case dispBusy hp _ _ => exact ⟨fun _ => lr (by simp [hp]), by simp, by simp⟩

/-- Without a pool: the values are reported by the time the loop is back at the top. -/
def InvN (s : St) : Prop :=
  match s.pc with
  | .top | .async | .wait | .recv1 => s.slots = [] ∧ rep s = s.oldIn
  | .cb => False
  | .cb1 => s.slots = [] ∧ s.cache = s.oldIn
  | .recv2 => rep s = s.oldIn ∧ (s.slots ≠ [] → s.done1 = false) ∧ ∀ t ∈ s.slots, s.old1 ≤ t
  | .cb2 => s.cache = s.oldIn ∧ ∀ t ∈ s.slots, s.oldIn ≤ t
  | .disp => rep s = s.oldIn ∧ ∀ t ∈ s.slots, s.oldIn ≤ t

theorem output_oldIn {c : Cfg} {s : St} (hm : s.mark = none) (h : ∀ t ∈ s.slots, s.oldIn ≤ t) :
    output c s = s.oldIn := by
  apply Nat.le_antisymm
  · exact (le_output.mp (Nat.le_refl _)).1
  · exact le_output.mpr ⟨Nat.le_refl _, h, by simp [hm]⟩

theorem invN_tr {c : Cfg} {s s' : St} (hpool : c.pool = false) (hc : c.M = none ∨ c.callbackAtEos = true)
    (i1 : Inv1 c s) (i2 : Inv2 c s) (h : InvN s) (hs : Tr c s s') : InvN s' := by
  have hth := i2.np hpool
  have hmk : s.mark = none := i2.mn (by simp [hth])
  cases hs <;> try exact h
  case srcRecv v r hm hn hc hf =>
    have hr : rep { s with consumed := v, fb := r } = rep s := by
      simp only [rep, hf]; cases r <;> simp [List.getLast?_cons]
    unfold InvN at h ⊢; simp only [hr]; exact h
  case topAnn hp hpl _ => simp [hpool] at hpl
  case topNo hp hpl _ => simp [hpool] at hpl
  case dispQ hp _ hpl _ => simp [hpool] at hpl
  case dispBusy hp hpl _ => simp [hpool] at hpl
  case pick hq => simp [hth] at hq
  case free hq => simp [hth] at hq
  case topNp hp _ => simp only [InvN, hp] at h; exact h
  case cb hp => simp only [InvN, hp] at h
  case asyncRun hp _ => simp only [InvN, hp] at h; exact h
  case asyncNo hp => simp only [InvN, hp] at h; exact h
  case wake hp _ => simp only [InvN, hp] at h; exact h
  case r1nil hp _ => simp only [InvN, hp] at h; exact ⟨h.2, by simp [h.1], by simp [h.1]⟩
  case r1data t q hp hq =>
    simp only [InvN, hp] at h
    have hd := ch1_done i1 hq
    refine ⟨h.2, fun _ => hd, fun x hx => ?_⟩
    rcases relay_mem hx with hx | rfl
    · simp [h.1] at hx
    · exact i1.ch1.dataGe (by simp [hq])
  case r1ann v q hp hq =>
    simp only [InvN, hp] at h
    exact ⟨h.1, output_oldIn hmk (by simp [setIn, h.1])⟩
  case r1eos q hp hq =>
    simp only [InvN, hp] at h
    rcases hc with hM | hc
    · have h1 := i1.one hM
      have hr : (setIn { s with done1 := true }).oldIn = s.oldIn := by simp [setIn, h1.2]
      split
      · exact ⟨h.1, output_oldIn hmk (by simp [setIn, h.1])⟩
      · exact ⟨by show rep s = (setIn { s with done1 := true }).oldIn; rw [hr]; exact h.2,
          fun hh => absurd h.1 hh, by simp [domain, recompute, setIn, h.1]⟩
    · simp only [hc]; exact ⟨h.1, output_oldIn hmk (by simp [setIn, h.1])⟩
  case cb1 hp =>
    simp only [InvN, hp] at h
    exact ⟨by show rep (report s) = _; rw [rep_report]; exact h.2, fun hh => absurd h.1 hh, by simp [report, h.1]⟩
  case r2nil hp _ =>
    simp only [InvN, hp] at h
    refine ⟨h.1, fun t ht => ?_⟩
    have hd := h.2.1 (List.ne_nil_of_mem ht)
    exact Nat.le_trans (i1.oldIn_le1 hd) (h.2.2 t ht)
  case r2data t q hp hq =>
    simp only [InvN, hp] at h
    refine ⟨h.1, fun x hx => ?_⟩
    rcases relay_mem hx with hx | rfl
    · exact Nat.le_trans (i1.oldIn_le1 (h.2.1 (List.ne_nil_of_mem hx))) (h.2.2 x hx)
    · exact Nat.le_trans (i1.oldIn_le2 (ch2_done i1 hq)) (i1.ch2.dataGe (by simp [hq]))
  case r2ann v q hp hq =>
    simp only [InvN, hp] at h
    have hd := ch2_done i1 hq
    have hx : ∀ t ∈ s.slots, (setIn { s with old2 := v }).oldIn ≤ t := fun t ht => by
      have h1 := h.2.1 (List.ne_nil_of_mem ht); have h2 := h.2.2 t ht
      simp [setIn, h1, hd]; omega
    exact ⟨output_oldIn hmk hx, hx⟩
  case r2eos q hp hq =>
    simp only [InvN, hp] at h
    have hd := ch2_done i1 hq
    have hx : ∀ t ∈ s.slots, (setIn { s with done2 := true }).oldIn ≤ t := fun t ht => by
      have h1 := h.2.1 (List.ne_nil_of_mem ht); have h2 := h.2.2 t ht
      simp [setIn, h1]; omega
    rcases hc with hM | hc
    · have := (i1.one hM).2; simp [hd] at this
    · simp only [hc]; exact ⟨output_oldIn hmk hx, hx⟩
  case cb2 hp =>
    simp only [InvN, hp] at h
    exact ⟨by show rep (report s) = _; rw [rep_report]; exact h.1, h.2⟩
  case dispNone hp hsl => simp only [InvN, hp] at h; exact ⟨hsl, h.1⟩
  case dispInl hp hsl _ => simp only [InvN, hp] at h; exact ⟨rfl, h.1⟩

/-! ## Reachable states -/

theorem reach_inv {c : Cfg} {s : St} (h : Reach c s) : Inv1 c s ∧ Inv2 c s ∧ Inv3 c s := by
  induction h with
  | init => exact ⟨inv1_init c, inv2_init c, inv3_init c⟩
  | step _ hs ih =>
    have ht := tr_of_step hs
    exact ⟨inv1_tr ih.1 ht, inv2_tr ih.2.1 ht, inv3_tr ih.1 ih.2.1 ih.2.2 ht⟩

theorem reach_invP {c : Cfg} {s : St} (hc : c.callbackInLoop = true) (hp : c.pool = true) (h : Reach c s) :
    InvP c s := by
  induction h with
  | init => exact invP_init c
  | step hr hs ih => exact invP_tr hc hp (reach_inv hr).2.2 ih (tr_of_step hs)

theorem reach_invN {c : Cfg} {s : St} (hp : c.pool = false) (hc : c.M = none ∨ c.callbackAtEos = true)
    (h : Reach c s) : InvN s := by
  induction h with
  | init => simp [InvN, init, rep]
  | step hr hs ih => exact invN_tr hp hc (reach_inv hr).1 (reach_inv hr).2.1 ih (tr_of_step hs)

/-! ## Termination: every step decreases `mu` -/

def r1 : Pc → Nat
  | .cb1 => 20 | .recv2 => 18 | .cb2 => 16 | .disp => 14 | .top => 12 | .cb => 10 | .async => 8 | .wait => 6 | .recv1 => 4
def r2 : Pc → Nat
  | .cb2 => 20 | .disp => 18 | .top => 16 | .cb => 14 | .async => 12 | .wait => 10 | .recv1 => 8 | .cb1 => 6 | .recv2 => 4
def r0 : Pc → Nat
  | .recv1 => 20 | .cb1 => 18 | .recv2 => 16 | .cb2 => 14 | .disp => 12 | .top => 10 | .cb => 8 | .async => 6 | .wait => 4

/-- How far the loop is from reading the next message, or from sleeping if there is none. -/
def rank (q1 q2 : List Msg) (pc : Pc) : Nat :=
  if q1 = [] then (if q2 = [] then r0 pc else r2 pc) else r1 pc

theorem rank_le (q1 q2 pc) : 4 ≤ rank q1 q2 pc ∧ rank q1 q2 pc ≤ 20 := by
  unfold rank; split <;> (try split) <;> cases pc <;> simp [r0, r1, r2]

def thP (n : Nat) : Th → Nat
  | .idle => 80 * n
  | .queued => 80 * (n - 1) + 72
  | .batch l => 80 * (n - l.length) + l.length + 61

theorem thP_mono {n m : Nat} (h : n ≤ m) (h2 : m ≤ n + 1) (t : Th) : thP m t ≤ thP n t + 80 := by
  cases t <;> simp only [thP] <;> omega

def mu (c : Cfg) (s : St) : Nat :=
  400 * (c.N - s.sent) + 200 * s.mid.toNat + 200 * (!s.eosS).toNat +
  400 * (c.M.getD 0 - s.sent2) + 200 * s.mid2.toNat + 200 * (!s.eosS2).toNat +
  140 * (s.q1.length + s.q2.length) + thP s.slots.length s.th + 30 * s.active.toNat + 30 * s.compl.toNat +
  s.fb.length + rank s.q1 s.q2 s.pc

theorem relay_len (t : Nat) (s : St) : s.slots.length ≤ (relay t s).slots.length ∧
    (relay t s).slots.length ≤ s.slots.length + 1 := by
  simp only [relay]; split <;> simp

theorem bool_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp

theorem mu_dec {c : Cfg} {s s' : St} (i2 : Inv2 c s) (hs : Tr c s s') : mu c s' < mu c s := by
  cases hs
  case srcRecv hf => simp [mu, hf]
  case srcSend hm hn _ =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le (s.q1 ++ [.data s.sent]) s.q2 s.pc
    simp only [mu, hm, List.length_append, List.length_singleton, Bool.toNat_true, Bool.toNat_false]; omega
  case srcAnn hm =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le (s.q1 ++ [.ann (annOf c s.sent)]) s.q2 s.pc
    simp only [mu, hm, List.length_append, List.length_singleton, Bool.toNat_true, Bool.toNat_false]; omega
  case srcEos hm hn he =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le (s.q1 ++ [.eos]) s.q2 s.pc
    simp only [mu, he, List.length_append, List.length_singleton, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false]; omega
  case s2Send hm he hn =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le s.q1 (s.q2 ++ [.data s.sent2]) s.pc
    simp only [mu, hm, List.length_append, List.length_singleton, Bool.toNat_true, Bool.toNat_false]; omega
  case s2Ann hm =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le s.q1 (s.q2 ++ [.ann (annOf c s.sent2)]) s.pc
    simp only [mu, hm, List.length_append, List.length_singleton, Bool.toNat_true, Bool.toNat_false]; omega
  case s2Eos hm he hn =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le s.q1 (s.q2 ++ [.eos]) s.pc
    simp only [mu, he, List.length_append, List.length_singleton, Bool.toNat_true, Bool.toNat_false, Bool.not_true, Bool.not_false]; omega
  case wake hp h =>
    have a := bool_le s.active; have b := bool_le s.compl
    simp only [mu, hp, rank]
    by_cases h1 : s.q1 = []
    · by_cases h2 : s.q2 = []
      · rcases h with h | h | h | h
        · simp [h, h1, h2, r0]; omega
        · simp [h, h1, h2, r0]; omega
        · exact absurd h1 h
        · exact absurd h2 h
      · simp [h1, h2, r2]; omega
    · simp [h1, r1]; omega
  case r1data t q hp hq =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le q s.q2 .recv2
    have d := thP_mono (relay_len t s).1 (relay_len t s).2 s.th
    show mu c { relay t s with q1 := q, active := true, pc := .recv2 } < _
    simp only [mu, hq, List.length_cons, Bool.toNat_true] at *
    simp only [relay] at *; omega
  case r2data t q hp hq =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le s.q1 q .disp
    have d := thP_mono (relay_len t s).1 (relay_len t s).2 s.th
    simp only [mu, hq, List.length_cons, Bool.toNat_true] at *
    simp only [relay] at *; omega
  case r1ann v q hp hq =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le q s.q2 .cb1
    simp only [mu, hq, List.length_cons, Bool.toNat_true, domain, recompute, setIn] at *; omega
  case r2ann v q hp hq =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le s.q1 q .cb2
    simp only [mu, hq, List.length_cons, Bool.toNat_true, domain, recompute, setIn] at *; omega
  case r1eos q hp hq =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le q s.q2 (if c.callbackAtEos then .cb1 else .recv2)
    simp only [mu, hq, List.length_cons, Bool.toNat_true, domain, recompute, setIn] at *; omega
  case r2eos q hp hq =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le s.q1 q (if c.callbackAtEos then .cb2 else .disp)
    simp only [mu, hq, List.length_cons, Bool.toNat_true, domain, recompute, setIn] at *; omega
  case dispInl hp hsl hpl =>
    have a := rank_le s.q1 s.q2 s.pc; have b := rank_le s.q1 s.q2 .top
    have := i2.np hpl
    have := List.length_pos_iff.mpr hsl
    simp only [mu, recompute, *, thP, Bool.toNat_true, List.length_nil] at *; omega
  case dispQ hp hsl hpl ht =>
    have := List.length_pos_iff.mpr hsl
    have : rank s.q1 s.q2 .top < rank s.q1 s.q2 .disp := by unfold rank; split <;> (try split) <;> simp [r0, r1, r2]
    simp only [mu, hp, ht, thP]; omega
  case pick hq =>
    have := List.length_pos_iff.mpr (i2.qd hq)
    simp only [mu, recompute, hq, thP]; omega
  case free t r hq =>
    have hb := i2.bt _ hq
    have : (s.slots.filter (· != t)).length < s.slots.length := by
      rw [List.length_filter_lt_length_iff_exists]; exact ⟨t, hb.2 t (by simp), by simp⟩
    simp only [mu, hq, thP, List.length_cons]; omega
  case release hq =>
    have a := bool_le s.active; have b := bool_le s.compl
    simp only [mu, hq, thP, List.length_nil, Bool.toNat_true]; omega
  case cb hp =>
    have : rank s.q1 s.q2 .async + 2 ≤ rank s.q1 s.q2 .cb := by unfold rank; split <;> (try split) <;> simp [r0, r1, r2]
    simp only [mu, hp, report, List.length_append, List.length_singleton]; omega
  case cb1 hp =>
    have : rank s.q1 s.q2 .recv2 + 2 ≤ rank s.q1 s.q2 .cb1 := by unfold rank; split <;> (try split) <;> simp [r0, r1, r2]
    simp only [mu, hp, report, List.length_append, List.length_singleton]; omega
  case cb2 hp =>
    have : rank s.q1 s.q2 .disp + 2 ≤ rank s.q1 s.q2 .cb2 := by unfold rank; split <;> (try split) <;> simp [r0, r1, r2]
    simp only [mu, hp, report, List.length_append, List.length_singleton]; omega
  case topAnn hp _ _ =>
    simp only [mu, hp, recompute, Nat.add_lt_add_iff_left]
    cases c.callbackInLoop <;> unfold rank <;> split <;> (try split) <;> simp [r0, r1, r2]
  case topNo hp _ _ =>
    simp only [mu, hp, recompute, Nat.add_lt_add_iff_left]; unfold rank; split <;> (try split) <;> simp [r0, r1, r2]
  case topNp hp _ =>
    simp only [mu, hp, Nat.add_lt_add_iff_left]; unfold rank; split <;> (try split) <;> simp [r0, r1, r2]
  case asyncRun hp _ =>
    simp only [mu, hp, Nat.add_lt_add_iff_left]; unfold rank; split <;> (try split) <;> simp [r0, r1, r2]
  case asyncNo hp =>
    simp only [mu, hp, Nat.add_lt_add_iff_left]; unfold rank; split <;> (try split) <;> simp [r0, r1, r2]
  case r1nil hp hq =>
    simp only [mu, hp, Nat.add_lt_add_iff_left]; by_cases h : s.q2 = [] <;> simp [rank, hq, h, r0, r2]
  case r2nil hp hq =>
    simp only [mu, hp, Nat.add_lt_add_iff_left]; by_cases h : s.q1 = [] <;> simp [rank, hq, h, r0, r1]
  case dispNone hp _ =>
    simp only [mu, hp, Nat.add_lt_add_iff_left]; unfold rank; split <;> (try split) <;> simp [r0, r1, r2]
  case dispBusy hp _ _ =>
    simp only [mu, hp, Nat.add_lt_add_iff_left]; unfold rank; split <;> (try split) <;> simp [r0, r1, r2]

theorem run_bounded {c : Cfg} : ∀ {ms : List Mv} {s s' : St}, Reach c s → run c s ms = some s' →
    ms.length + mu c s' ≤ mu c s
  | [], _, _, _, hr => by cases hr; simp
  | m :: ms, s, s', h, hr => by
    cases hs : step c s m with
    | none => simp [run, hs] at hr
    | some s1 =>
      have h1 := run_bounded (.step h hs) (show run c s1 ms = some s' by simpa [run, hs] using hr)
      have h2 := mu_dec (reach_inv h).2.1 (tr_of_step hs)
      simp only [List.length_cons]; omega

/-- **Termination**: whatever the flags and whatever the order, no run is longer than this. -/
theorem terminates {c : Cfg} {ms : List Mv} {s : St} (h : run c (init c) ms = some s) :
    ms.length ≤ 400 * (c.N + c.M.getD 0) + 440 := by
  have h1 := run_bounded .init h
  have h2 : mu c (init c) ≤ 400 * (c.N + c.M.getD 0) + 440 := by
    have := bool_le (!(init c).eosS2)
    simp only [mu, init, thP, rank, r0] at *
    simp at *; omega
  omega

/-! ## No move left: the end -/

def Dead (c : Cfg) (s : St) : Prop := ∀ m, step c s m = none

/-- What is true when nothing moves, before looking at the limit. -/
structure Quiet (c : Cfg) (s : St) : Prop where
  pc : s.pc = .wait
  th : s.th = .idle
  ac : s.active = false
  cm : s.compl = false
  q1 : s.q1 = []
  q2 : s.q2 = []
  mid : s.mid = false
  mid2 : s.mid2 = false
  eos2 : s.eosS2 = true
  eos : s.sent = c.N → s.eosS = true
  blocked : s.sent < c.N → s.fb = [] ∧ s.consumed + c.L ≤ s.sent

theorem quiet {c : Cfg} {s : St} (i1 : Inv1 c s) (hd : Dead c s) : Quiet c s := by
  have hl : loop c s = none := hd .loop
  have hw : s.pc = .wait ∧ s.active = false ∧ s.compl = false ∧ s.q1 = [] ∧ s.q2 = [] := by
    cases hp : s.pc <;> simp only [loop, hp] at hl
    case wait => split at hl <;> simp_all
    all_goals exfalso; revert hl; repeat' split
    all_goals simp
  have hth : s.th = .idle := by
    cases h : s.th with
    | idle => rfl
    | queued => have := hd .pick; simp [step, h] at this
    | batch l => cases l with
      | nil => have := hd .release; simp [step, h] at this
      | cons a l => have := hd .free; simp [step, h] at this
  have hm : s.mid = false := by have := hd .srcAnn; simpa [step] using this
  have hm2 : s.mid2 = false := by have := hd .s2Ann; simpa [step] using this
  refine ⟨hw.1, hth, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2, hm, hm2, ?_, ?_, ?_⟩
  · cases h : s.eosS2 with
    | true => rfl
    | false =>
      have a := hd .s2Send; have b := hd .s2Eos; have := i1.ch2.le
      simp [step, hm2, h] at a b; omega
  · intro hn; have := hd .srcEos; simpa [step, hm, hn] using this
  · intro hn
    have a := hd .srcSend; have b := hd .srcRecv
    simp [step, hm, hn] at a b
    refine ⟨?_, a⟩
    cases h : s.fb with
    | nil => rfl
    | cons v r => have := b a; simp [h] at this

theorem done_of_quiet {c n sent mid eosS old done} (h : Ch c n sent mid eosS [] old done) (he : eosS = true) :
    done = true := by
  cases hd : done
  · have := h.op he hd; simp at this
  · rfl

/-- When nothing moves everything is reported: the sink's last report is its oldest possible input. -/
theorem dead_rep {c : Cfg} {s : St} (h : Reach c s)
    (hc : if c.pool then c.callbackInLoop = true else c.M = none ∨ c.callbackAtEos = true) (hd : Dead c s) :
    s.slots = [] ∧ rep s = s.oldIn := by
  obtain ⟨i1, i2, i3⟩ := reach_inv h
  have q := quiet i1 hd
  cases hp : c.pool with
  | true =>
    simp only [hp, ite_true] at hc
    have ip := reach_invP hc hp h
    have hs : s.slots = [] := by
      apply Classical.byContradiction; intro hne
      have := i2.sl hne q.th; simp [q.ac, q.cm, q.pc] at this
    refine ⟨hs, ?_⟩
    have a := ip.lr (by simp [q.pc])
    have b := ip.up (by simp [q.pc]); simp [q.ac, q.cm, q.th] at b
    have o := output_oldIn (c := c) (i2.mn (by simp [q.th])) (by simp [hs])
    have e := i3.fc _ (rep_mem s); have f := i3.co
    omega
  | false =>
    simp only [hp] at hc
    have := reach_invN hp (by simpa using hc) h
    simpa only [InvN, q.pc] using this

/-- What makes the source wait for no more than the sink can report: the first fix, or a limit of two. -/
def LimitOk (c : Cfg) : Prop := c.N - annOf c c.N < c.L ∧ ∀ k, k - annOf c k < c.L

theorem limitOk_of_fix {c : Cfg} (h : c.releaseFirst = true) (hL : 1 ≤ c.L) : LimitOk c := by
  constructor <;> simp [annOf, h] <;> omega

theorem limitOk_of_two {c : Cfg} (hL : 2 ≤ c.L) : LimitOk c := by
  have : ∀ k, k - annOf c k < c.L := fun k => by unfold annOf; split <;> omega
  exact ⟨this _, this⟩

/-- Nothing moves only when the limited source sent everything and its end of stream. -/
theorem dead_sent {c : Cfg} {s : St} (h : Reach c s) (hL : LimitOk c)
    (hc : if c.pool then c.callbackInLoop = true else c.M = none ∨ c.callbackAtEos = true) (hd : Dead c s) :
    s.sent = c.N ∧ s.eosS = true := by
  have i1 := (reach_inv h).1
  have q := quiet i1 hd
  have hr := (dead_rep h hc hd).2
  have hle := i1.ch1.le
  rcases Nat.lt_or_ge s.sent c.N with hn | hn
  · exfalso
    obtain ⟨hf, hb⟩ := q.blocked hn
    have he : s.eosS = false := by cases hh : s.eosS; rfl; have := (i1.ch1.fin hh).1; omega
    have hd1 : s.done1 = false := by cases hh : s.done1; rfl; have := (i1.ch1.dn hh).2; simp [he] at this
    have c2 := i1.ch2; rw [q.q2] at c2
    have hd2 := done_of_quiet c2 q.eos2
    have ho := i1.oi; simp [hd1, hd2] at ho
    have la1 := i1.ch1.last; simp [q.q1, q.mid, la, annd] at la1
    have : rep s = s.consumed := by simp [rep, hf]
    have := hL.2 s.sent
    omega
  · have : s.sent = c.N := by omega
    exact ⟨this, q.eos this⟩

/-- **Liveness, one channel, both fixes, with or without a pool, every `N`, every `L ≥ 1`**: a reachable
state in which nothing moves is the end: everything sent, processed and reported. With `terminates`,
every run which goes on while it can gets there. -/
theorem live_one {c : Cfg} (hM : c.M = none) (hL : 1 ≤ c.L) (h1 : c.releaseFirst = true)
    (h2 : c.callbackInLoop = true) {s : St} (h : Reach c s) (hd : Dead c s) :
    s.sent = c.N ∧ s.slots = [] ∧ s.q1 = [] ∧ rep s = c.N := by
  have hc : if c.pool then c.callbackInLoop = true else c.M = none ∨ c.callbackAtEos = true := by
    split; exact h2; exact .inl hM
  have i1 := (reach_inv h).1
  have a := dead_sent h (limitOk_of_fix h1 hL) hc hd
  have b := dead_rep h hc hd
  have q := quiet i1 hd
  have la1 := i1.ch1.last; simp [q.q1, q.mid, la, annd, annOf, h1] at la1
  have := (i1.one hM).1
  exact ⟨a.1, b.1, q.q1, by omega⟩

/-- **Liveness, two channels, any `M`**: with both fixes, and without a pool also `callbackAtEos`, the
limited source never stops before it sent everything, and all of it is processed. The last report is the
number of timeframes of one of the two sources (`report_other` for why not always `N`). -/
theorem live_two {c : Cfg} (hL : 1 ≤ c.L) (h1 : c.releaseFirst = true) (h2 : c.callbackInLoop = true)
    (h3 : c.pool = true ∨ c.callbackAtEos = true) {s : St} (h : Reach c s) (hd : Dead c s) :
    s.sent = c.N ∧ s.slots = [] ∧ s.q1 = [] ∧ s.q2 = [] ∧ (rep s = c.N ∨ rep s = c.M.getD 0) := by
  have hc : if c.pool then c.callbackInLoop = true else c.M = none ∨ c.callbackAtEos = true := by
    split
    · exact h2
    · rename_i hp; exact .inr (h3.resolve_left hp)
  have i1 := (reach_inv h).1
  have a := dead_sent h (limitOk_of_fix h1 hL) hc hd
  have b := dead_rep h hc hd
  have q := quiet i1 hd
  have la1 := i1.ch1.last; simp [q.q1, q.mid, la, annd, annOf, h1] at la1
  have la2 := i1.ch2.last; simp [q.q2, q.mid2, la, annd, annOf, h1] at la2
  have s2 := (i1.ch2.fin q.eos2).1
  have c1 := i1.ch1; rw [q.q1] at c1
  have c2 := i1.ch2; rw [q.q2] at c2
  have ho := i1.oi; simp [done_of_quiet c1 a.2, done_of_quiet c2 q.eos2] at ho
  exact ⟨a.1, b.1, q.q1, q.q2, by omega⟩

/-- Without the first fix a limit of two is enough, given the second (or no pool): the hold stops the
source only at `L = 1`. -/
theorem live_hold_two {c : Cfg} (hL : 2 ≤ c.L)
    (hc : if c.pool then c.callbackInLoop = true else c.M = none ∨ c.callbackAtEos = true)
    {s : St} (h : Reach c s) (hd : Dead c s) : s.sent = c.N :=
  (dead_sent h (limitOk_of_two hL) hc hd).1

/-- The end is reached from everywhere (all runs are finite, this names one). -/
theorem reaches_dead {c : Cfg} : ∀ {n : Nat} {s : St}, mu c s ≤ n → Reach c s →
    ∃ ms s', run c s ms = some s' ∧ Reach c s' ∧ Dead c s'
  | n, s, hn, h => by
    by_cases hd : Dead c s
    · exact ⟨[], s, rfl, h, hd⟩
    · obtain ⟨m, hm⟩ := Classical.not_forall.mp hd
      obtain ⟨s1, hs⟩ := Option.ne_none_iff_exists'.mp hm
      have hlt := mu_dec (reach_inv h).2.1 (tr_of_step hs)
      match n with
      | 0 => omega
      | n + 1 =>
        obtain ⟨ms, s', hr, h1, h2⟩ := reaches_dead (n := n) (by omega) (.step h hs)
        exact ⟨m :: ms, s', by simp [run, hs, hr], h1, h2⟩

/-! ## Item 5: `lastTimeslice` is never ahead of what the sink reported -/

/-- **One channel, both fixes**: `DecongestionService::lastTimeslice` is at most the last value reported,
except between the loop's announcement and its callback, with the value to report already in the cache. -/
theorem last_reported {c : Cfg} (hM : c.M = none) (h2 : c.callbackInLoop = true) {s : St} (h : Reach c s)
    (hp : s.pc ∈ [.top, .async, .wait, .recv1] ∨ c.pool = true ∧ s.pc ≠ .cb) : s.last ≤ rep s := by
  obtain ⟨i1, i2, i3⟩ := reach_inv h
  cases hpl : c.pool with
  | true => exact (reach_invP h2 hpl h).lr (by rcases hp with h | h; rintro e; simp [e] at h; exact h.2)
  | false =>
    have hn := reach_invN hpl (.inl hM) h
    have a := i3.lc; have b := i3.co; have d := (le_output.mp b).1
    simp [hpl] at hp
    rcases hp with e | e | e | e <;> simp only [InvN, e] at hn <;> omega

theorem last_pending {c : Cfg} {s : St} (h : Reach c s) : s.last ≤ s.cache ∧ rep s ≤ s.cache :=
  ⟨(reach_inv h).2.2.lc, (reach_inv h).2.2.fc _ (rep_mem s)⟩

/-! ## Safety: `releaseFirst` does not let an announcement overtake data -/

/-- **No announcement overtakes data, for any flags** (so also with `releaseFirst`): on the limited
source's channel nothing older than `v` follows an announcement of `v`, neither in the queue nor in what
is still to be sent, nor after what the sink has already read (`old1`). -/
theorem no_overtake {c : Cfg} {s : St} (h : Reach c s) :
    (∀ a b v t, .ann s.old1 :: s.q1 = a ++ .ann v :: b → .data t ∈ b → v ≤ t) ∧
    (∀ v, .ann v ∈ Msg.ann s.old1 :: s.q1 → v ≤ s.sent) := by
  have i1 := (reach_inv h).1.ch1
  refine ⟨fun a b v t he ht => ?_, fun v hv => ?_⟩
  · have := i1.pw; rw [he, List.pairwise_append] at this
    exact ((List.pairwise_cons.mp this.2.1).1 _ ht).1
  · have := i1.bd _ hv; simp only [Bd, annd] at this
    have h2 := annOf_le c (if s.mid then s.sent - 1 else s.sent)
    split at this <;> split at h2 <;> simp_all <;> omega

/-- What the sink reported is finished: nothing older is in a slot, or being dispatched. -/
theorem reported_finished {c : Cfg} {s : St} (hh : c.hold = true) (h : Reach c s) :
    (∀ t ∈ s.slots, rep s ≤ t) ∧ ∀ t, s.mark = some t → rep s ≤ t := by
  have i3 := (reach_inv h).2.2
  have := le_output.mp (Nat.le_trans (i3.fc _ (rep_mem s)) i3.co)
  exact ⟨this.2.1, this.2.2 hh⟩

/-! ## In flight -/

/-- **Never more than `L`**, for any flags: sent and not known as consumed by the source; and sent and
not past the sink's oldest possible output. -/
theorem inflight_le {c : Cfg} {s : St} (h : Reach c s) :
    s.sent ≤ s.consumed + c.L ∧ s.sent ≤ output c s + c.L := by
  have i3 := (reach_inv h).2.2
  have := i3.fc s.consumed (by simp); have := i3.co; have := i3.bud
  omega

def datas (q : List Msg) : List Nat := q.filterMap fun | .data t => some t | _ => none

theorem mem_datas {q : List Msg} {t : Nat} : t ∈ datas q ↔ .data t ∈ q := by
  simp only [datas, List.mem_filterMap]
  constructor
  · rintro ⟨m, hm, h⟩; cases m <;> simp at h; subst h; exact hm
  · intro h; exact ⟨_, h, rfl⟩

/-- The timeframes sent and not yet processed: being dispatched, in a slot, on the channel. -/
def unfinished (s : St) : List Nat := s.mark.toList ++ (s.slots ++ datas s.q1)

/-- One channel: the timeframes are distinct, and what is processed is older than what is on the channel. -/
structure InvU (s : St) : Prop where
  ltq : ∀ t, .data t ∈ s.q1 → (∀ x ∈ s.slots, x < t) ∧ ∀ x, s.mark = some x → x < t
  lts : (∀ x ∈ s.slots, x < s.sent) ∧ ∀ x, s.mark = some x → x < s.sent
  ms : ∀ x, s.mark = some x → x ∉ s.slots

theorem invU_tr {c : Cfg} {s s' : St} (hM : c.M = none) (i1 : Inv1 c s) (i2 : Inv2 c s) (h : InvU s)
    (hs : Tr c s s') : InvU s' := by
  obtain ⟨ltq, lts, ms⟩ := h
  have q2 : s.q2 = [] := (i1.ch2.dn (i1.one hM).2).1
  cases hs <;> try exact ⟨ltq, lts, ms⟩
  case srcSend =>
    refine ⟨fun t ht => ?_, ⟨fun x hx => Nat.lt_succ_of_lt (lts.1 x hx), fun x hx => Nat.lt_succ_of_lt (lts.2 x hx)⟩, ms⟩
    simp at ht; rcases ht with ht | rfl
    · exact ltq t ht
    · exact lts
  case srcAnn => exact ⟨fun t ht => ltq t (by simpa using ht), lts, ms⟩
  case srcEos => exact ⟨fun t ht => ltq t (by simpa using ht), lts, ms⟩
  case r1data t q hp hq =>
    have hpw := i1.ch1.pw; rw [hq] at hpw
    simp only [List.pairwise_cons] at hpw
    have hb : t < s.sent := i1.ch1.bd (.data t) (by simp [hq])
    have h0 := ltq t (by simp [hq])
    refine ⟨fun u hu => ⟨fun x hx => ?_, fun x hx => (ltq u (by simp [hq]; exact .inr hu)).2 x hx⟩,
      ⟨fun x hx => ?_, lts.2⟩, fun x hx hx2 => ?_⟩
    · rcases relay_mem hx with hx | rfl
      · exact (ltq u (by simp [hq]; exact .inr hu)).1 x hx
      · exact hpw.2.1 _ hu
    · rcases relay_mem hx with hx | rfl
      · exact lts.1 x hx
      · exact hb
    · rcases relay_mem hx2 with hx2 | rfl
      · exact ms x hx hx2
      · exact Nat.lt_irrefl _ (h0.2 _ hx)
  case r1ann v q hp hq => exact ⟨fun t ht => ltq t (by rw [hq]; exact List.mem_cons_of_mem _ ht), lts, ms⟩
  case r1eos q hp hq => exact ⟨fun t ht => ltq t (by rw [hq]; exact List.mem_cons_of_mem _ ht), lts, ms⟩
  case r2data hp hq => simp [q2] at hq
  case dispInl => exact ⟨fun t ht => ⟨by simp, (ltq t ht).2⟩, ⟨by simp, lts.2⟩, by simp⟩
  case free t r hq =>
    have hm := (i2.bt _ hq).2 t (by simp)
    refine ⟨fun u hu => ⟨fun x hx => (ltq u hu).1 x (List.mem_filter.mp hx).1, ?_⟩,
      ⟨fun x hx => lts.1 x (List.mem_filter.mp hx).1, ?_⟩, ?_⟩
    · intro x hx; simp at hx; subst hx; exact (ltq u hu).1 _ hm
    · intro x hx; simp at hx; subst hx; exact lts.1 _ hm
    · intro x hx; simp at hx; subst hx; simp
  case release => exact ⟨fun t ht => ⟨(ltq t ht).1, by simp⟩, ⟨lts.1, by simp⟩, by simp⟩

theorem reach_invU {c : Cfg} {s : St} (hM : c.M = none) (h : Reach c s) : InvU s := by
  induction h with
  | init => constructor <;> simp [init]
  | step hr hs ih => exact invU_tr hM (reach_inv hr).1 (reach_inv hr).2.1 ih (tr_of_step hs)

theorem datas_nodup {c : Cfg} {q : List Msg} (h : q.Pairwise (R c)) : (datas q).Nodup := by
  unfold datas
  rw [List.nodup_iff_pairwise_ne, List.pairwise_filterMap]
  refine h.imp ?_
  intro a b hab x hx y hy
  cases a <;> cases b <;> simp at hx hy
  subst hx; subst hy; exact Nat.ne_of_lt hab

theorem unfinished_nodup {c : Cfg} {s : St} (hM : c.M = none) (h : Reach c s) : (unfinished s).Nodup := by
  obtain ⟨i1, i2, -⟩ := reach_inv h
  have u := reach_invU hM h
  have hd : (datas s.q1).Nodup := datas_nodup (List.pairwise_cons.mp i1.ch1.pw).2
  have h1 : (s.slots ++ datas s.q1).Nodup := by
    rw [List.nodup_append]
    exact ⟨i2.nd, hd, fun a ha b hb e => by
      have := (u.ltq b (mem_datas.mp hb)).1 a ha; omega⟩
  unfold unfinished
  cases hm : s.mark with
  | none => simpa using h1
  | some x =>
    simp only [Option.toList_some, List.singleton_append, List.nodup_cons]
    refine ⟨fun hx => ?_, h1⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact u.ms x hm hx
    · exact Nat.lt_irrefl _ ((u.ltq x (mem_datas.mp hx)).2 x hm)

theorem nodup_len : ∀ {b a : Nat} {l : List Nat}, l.Nodup → (∀ x ∈ l, a ≤ x ∧ x < b) → l.length ≤ b - a
  | 0, a, l, _, h => by
    cases l with
    | nil => simp
    | cons x l => have := h x (by simp); omega
  | b + 1, a, l, hn, h => by
    have h1 := nodup_len (b := b) (a := a) (hn.erase b) (fun x hx => by
      have h2 := (hn.mem_erase_iff.mp hx); have := h x h2.2; have := h2.1; omega)
    by_cases hb : b ∈ l
    · have := h b hb; rw [List.length_erase_of_mem hb] at h1; omega
    · rw [List.erase_of_not_mem hb] at h1; omega

theorem unfinished_ge {c : Cfg} {s : St} (hh : c.hold = true) (hM : c.M = none) (h : Reach c s) :
    ∀ t ∈ unfinished s, s.consumed ≤ t ∧ t < s.sent := by
  obtain ⟨i1, i2, i3⟩ := reach_inv h
  have u := reach_invU hM h
  have hc := i3.fc s.consumed (by simp)
  have o := le_output.mp (Nat.le_trans hc i3.co)
  intro t ht
  simp only [unfinished, List.mem_append, Option.mem_toList] at ht
  rcases ht with ht | ht | ht
  · exact ⟨o.2.2 hh t ht, u.lts.2 t ht⟩
  · exact ⟨o.2.1 t ht, u.lts.1 t ht⟩
  · have ht := mem_datas.mp ht
    have h1 := (i1.one hM).1
    have h2 := i1.ch1.dataGe ht
    exact ⟨by omega, i1.ch1.bd (.data t) (by simp [ht])⟩

/-- **In flight for the sink, one channel**: at most `L` timeframes are sent and not yet processed. -/
theorem unfinished_le {c : Cfg} {s : St} (hh : c.hold = true) (hM : c.M = none) (h : Reach c s) :
    (unfinished s).length ≤ c.L := by
  have h1 := nodup_len (unfinished_nodup hM h) (unfinished_ge hh hM h)
  have := (inflight_le h).1
  omega

/-- Without a pool and without the first fix, what is in a slot is newer than the last announcement. -/
theorem slots_newer {c : Cfg} {s : St} (hh : c.hold = true) (h1 : c.releaseFirst = false) (hM : c.M = none)
    (hp : c.pool = false) (h : Reach c s) : ∀ t ∈ s.slots, 0 < s.old1 → s.old1 < t := by
  induction h with
  | init => simp [init]
  | @step s s' m hr hs ih =>
    obtain ⟨i1, i2, -⟩ := reach_inv hr
    have hn := reach_invN hp (.inl hM) hr
    have q2 : s.q2 = [] := (i1.ch2.dn (i1.one hM).2).1
    have hs := tr_of_step hs
    cases hs <;> try exact ih
    case r1data t q hpc hq =>
      intro x hx h0
      rcases relay_mem hx with hx | rfl
      · exact ih x hx h0
      · have := i1.ch1.pw; rw [hq] at this
        exact ((List.pairwise_cons.mp this).1 (.data x) (by simp)).2 hh h1 h0
    case r1ann v q hpc hq =>
      simp only [InvN, hpc] at hn
      intro x hx; have hx : x ∈ s.slots := hx; simp [hn.1] at hx
    case r2data hp hq => simp [q2] at hq
    case dispInl => simp
    case free t r hq => intro x hx; exact ih x (List.mem_filter.mp hx).1

/-- **What the hold cost without the first fix** (one channel, no pool): once the source knows of any
timeframe consumed, at most `L - 1` are sent and not yet processed. -/
theorem unfinished_hold {c : Cfg} {s : St} (hh : c.hold = true) (h1 : c.releaseFirst = false) (hM : c.M = none)
    (hp : c.pool = false) (h : Reach c s) (hc : 0 < s.consumed) : (unfinished s).length + 1 ≤ c.L := by
  obtain ⟨i1, i2, i3⟩ := reach_inv h
  have hr := i3.fc s.consumed (by simp)
  have ho := (le_output.mp (Nat.le_trans hr i3.co)).1
  have hold := (i1.one hM).1
  have hmk : s.mark = none := i2.mn (by simp [i2.np hp])
  have hg : ∀ t ∈ unfinished s, s.consumed + 1 ≤ t ∧ t < s.sent := by
    intro t ht
    refine ⟨?_, (unfinished_ge hh hM h t ht).2⟩
    simp only [unfinished, hmk, List.mem_append] at ht
    rcases ht with ht | ht | ht
    · simp at ht
    · have := slots_newer hh h1 hM hp h t ht (by omega); omega
    · have := ((List.pairwise_cons.mp i1.ch1.pw).1 _ (mem_datas.mp ht)).2 hh h1 (by omega); omega
  have h2 := nodup_len (unfinished_nodup hM h) hg
  have := (inflight_le h).1
  have hs : s.consumed < s.sent := by
    have := i1.ch1.bd (.ann s.old1) (by simp); simp [Bd, annd, annOf, hh, h1] at this
    split at this <;> omega
  omega

/-- The start of a run: `k` timeframes sent before the sink does anything. -/
def fill (c : Cfg) (k : Nat) : List Msg := (List.range k).flatMap fun t => [.data t, .ann (annOf c (t + 1))]

theorem fill_datas (c : Cfg) (k : Nat) : datas (fill c k) = List.range k := by
  induction k with
  | zero => rfl
  | succ k ih => 
    have : fill c (k + 1) = fill c k ++ [.data k, .ann (annOf c (k + 1))] := by simp [fill, List.range_succ]
    rw [this, List.range_succ]; simp only [datas, List.filterMap_append] at ih ⊢; rw [ih]; rfl

theorem reach_run {c : Cfg} {s : St} (h : Reach c s) (ms : List Mv) {s' : St} (hr : run c s ms = some s') :
    Reach c s' := run_reach h hr

theorem reach_fill {c : Cfg} : ∀ k, k ≤ c.L → k ≤ c.N → Reach c { init c with sent := k, q1 := fill c k }
  | 0, _, _ => .init
  | k + 1, h1, h2 => by
    have h := reach_fill (c := c) k (by omega) (by omega)
    refine run_reach (ms := [.srcSend, .srcAnn]) h ?_
    have e : fill c (k + 1) = fill c k ++ [.data k, .ann (annOf c (k + 1))] := by simp [fill, List.range_succ]
    have a : k < c.N := by omega
    have b : k < 0 + c.L := by omega
    simp only [Nat.zero_add] at b
    simp [run, step, init, a, b, e, annOf]

/-- **`L` in flight is reached, for every `L`, also after the first timeframe counted**: with the first
fix, the source knows of a timeframe consumed and `L` are sent and not yet processed. -/
theorem unfinished_reached (L N : Nat) (hL : 1 ≤ L) (hN : L < N) (cl : Bool) :
    ∃ s, Reach { N, L, pool := false, releaseFirst := true, callbackInLoop := cl } s ∧ 0 < s.consumed ∧
      (unfinished s).length = L := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  let c : Cfg := { N, L := k + 1, pool := false, releaseFirst := true, callbackInLoop := cl }
  have h := reach_fill (c := c) (k + 1) (Nat.le_refl _) (by simp only [c]; omega)
  obtain ⟨r, hr⟩ : ∃ r, fill c (k + 1) = .data 0 :: .ann 1 :: r := by
    simp [fill, List.range_succ_eq_map, annOf, c]
  have hd := fill_datas c (k + 1)
  have hl : (datas r).length = k := by
    have := congrArg List.length hd; rw [hr] at this; simpa [datas] using this
  rw [hr] at h
  have a : k + 1 < N := hN
  have hx : ∃ s', run c { init c with sent := k + 1, q1 := .data 0 :: .ann 1 :: r }
      (loops 11 ++ [.srcRecv, .srcSend]) = some s' ∧ s'.consumed = 1 ∧ s'.mark = none ∧ s'.slots = [] ∧
      s'.q1 = r ++ [.data (k + 1)] := by
    simp [loops, List.replicate, run, step, loop, init, c, a, relay, recompute, domain, setIn, report, output, minL,
      Nat.add_comm]
  obtain ⟨s', h1, h2, h3, h4, h5⟩ := hx
  refine ⟨s', run_reach h h1, by omega, ?_⟩
  simp [unfinished, h3, h4, h5, datas, List.filterMap_append] at hl ⊢; omega

/-- With a pool, the second fix only, `L = 2`. -/
def cHold : Cfg := { N := 3, L := 2, pool := true, releaseFirst := false, callbackInLoop := true }

/-- With a pool the bound `L - 1` of `unfinished_hold` is false: timeframe 1 is being dispatched, 1 is
counted as consumed, and timeframe 2 is sent. -/
theorem hold_pool_reaches : ∃ s, Reach cHold s ∧ 0 < s.consumed ∧ (unfinished s).length = 2 := by
  have h : ((run cHold (init cHold)
      ([.srcSend, .srcAnn, .srcSend, .srcAnn] ++ loops 11 ++ [.srcRecv] ++ loops 11 ++ [.pick, .free, .free] ++ loops 2
        ++ [.srcRecv, .srcSend])).any fun s => decide (0 < s.consumed ∧ (unfinished s).length = 2)) = true := by
    decide +kernel
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp h
  exact ⟨s, run_reach .init h1, by simpa using h2⟩

/-- Two channels, all fixes; the limited source has 2 timeframes, the other 1. -/
def cOther : Cfg := { N := 2, L := 1, M := some 1, pool := false, releaseFirst := true, callbackInLoop := true,
                      callbackAtEos := true }

/-- The limited source ends first, and the last report is 1, not 2. Nobody waits for it. -/
theorem report_other : ∃ s, Reach cOther s ∧ Dead cOther s ∧ s.sent = 2 ∧ rep s = 1 := by
  have h : ((run cOther (init cOther)
      ([.srcSend, .srcAnn, .s2Send, .s2Ann] ++ loops 11 ++ [.srcRecv] ++ loops 2 ++ [.srcRecv, .srcSend, .srcAnn, .srcEos]
        ++ loops 13 ++ [.s2Eos] ++ loops 17)).any fun s =>
      moves.all (fun m => (step cOther s m).isNone) && decide (s.sent = 2 ∧ rep s = 1)) = true := by
    decide +kernel
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
  exact ⟨s, run_reach .init h1, fun m => by simpa using h2.1 m (mem_moves m), h2.2⟩

/-- With a pool dev and the first fix alone stop at `L = 3` as well: three timeframes in one batch. -/
theorem stall_pool3 (rf : Bool) :
    Stalls { N := 4, L := 3, pool := true, releaseFirst := rf, callbackInLoop := false } 3 :=
  stalls_of_run ([.srcSend, .srcAnn, .srcSend, .srcAnn, .srcSend, .srcAnn] ++ loops 11 ++ [.srcRecv] ++ loops 13
    ++ [.srcRecv] ++ loops 13 ++ [.srcRecv] ++ loops 4 ++ [.pick, .free, .free, .free, .release] ++ loops 6)
    (by cases rf <;> decide +kernel)

/-! ## The two orders in the model of the outbound queue -/

open DPL.Outbound in
/-- The first fix in Outbound: data 5, release, then the announcement, of 6, behind the data. -/
theorem outbound_release_first :
    ((mkSys Flags.current 1 1).run [.relay 0 5, .upIn 6, .pick 0 0, .mark 0, .free 0, .out 0 0, .fin 0,
      .scan 0, .readD 0, .ann 0 0, .done 0]).map (·.log) =
    some [{ kind := .data, ch := 0, v := 5 }, { kind := .oldest, ch := 0, v := 6 }] := by decide

open DPL.Outbound in
/-- dev: the announcement comes before the release, and is of 5. -/
theorem outbound_release_last :
    ((mkSys Flags.current 1 1).run [.relay 0 5, .upIn 6, .pick 0 0, .mark 0, .free 0, .out 0 0,
      .scan 0, .readD 0, .ann 0 0, .done 0, .fin 0]).map (·.log) =
    some [{ kind := .data, ch := 0, v := 5 }, { kind := .oldest, ch := 0, v := 5 }] := by decide

end DPL.FrameLimit
