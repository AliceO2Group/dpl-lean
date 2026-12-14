import DplLean.Matching
import DplLean.Reach
import DplLean.Complete

/-!
# Routing: from an incoming header stack to the relayer's input index and slot

C++ (O2 remote/dev 10d9842c85ca, Framework/Core/src/DataRelayer.cxx):
* `DataRelayerHelpers::createDistinctRouteIndex` (DataRelayerHelpers.cxx:40-51): the
  routes with `timeslice == 0`, in route order; the relayer's input index `ri` is the
  position in that list (`numInputTypes = mDistinctRoutesIndex.size()`).
* `createInputMatchers` (:57-71): `fromConcreteMatcher` for a concrete InputSpec, the
  tree itself otherwise (`routeMatcher`).
* `matchToContext` (DataRelayer.cxx:276-290): linear scan over the distinct routes,
  first match wins, `commit` on success, `discard` after each failure (`mtc`). Since
  #16353 (48d52e16c427, on remote/dev 73f2b83c8f62: DataRelayer.cxx:273-316) it looks the
  concrete routes up in a map, with the same result (`RoutingCost.fast_eq`) and the same
  commit / discard per route tried.
* `DataRelayer::relay` (:470-718): first a pass over the *valid* slots of the lane,
  matching against each slot's VariableContext (`getInputTimeslice`, :489-517: the
  timeslice is variable 0 after the match), then a pass over the invalid slots, then the
  pristine context and `replaceLRUWith` (`relaySlots`).  One lane (`maxLanes = 1`),
  as in Model.lean. #16330 (merged as 0d267ec5d787) changed only where `saveInSlot`
  stores the matched part (a `SlotArena` cell); the matching and slot choice are unchanged.

Theorems:
* `mtc_valid` / `mtc_fresh`, `relay_std` (**the relayer's slot search = Model.relay**):
  with standard matchers (`Std`, Matching.lean: every concrete, type, and query-builder
  route) and slot contexts as the relayer leaves them, `relay` puts a header into
  input `firstFrom fs h p` (first route whose fields match) and slot
  `findIdx (valid ∧ ts = startTime)`, else the first invalid slot, else LRU/backpressure —
  exactly the choices of `Relayer.relay p i t` with `t = startTime` (`relay_timeslice`).
* `route_first`, `shadowed_never`: first match wins; a route whose matches are all matched
  by an earlier route never receives anything.  Nothing rejects such overlaps
  (Topology.lean).  `shadow_no_consume`: with consumeWhenAll the processor then never
  consumes anything.
* `HReachable` / `hreach_reach` and the `h_*` corollaries: the relayer theorems of
  Reach.lean / Complete.lean hold for devices driven by real header stacks.
* Finding R1 (`noStartTime_mixes`): a tree without `StartTimeValueMatcher` matches the
  first valid slot whatever its timeslice, so data of timeslice 7 lands in slot of 5.
* Finding R2 (`originOnly_two_slots`): `InputSpec(binding, DataOrigin)` binds the description and
  subspec per slot (`dataDescriptorMatcherFrom(DataOrigin)`), so a second description of
  the same timeslice opens a second slot with the same timeslice.
-/

namespace DPL.Data

/-- `InputRoute` (InputRoute.h): the InputSpec, its index in the processor's inputs,
source channel, and pipelining timeslice. -/
structure Route where
  spec : InputSpec
  specIdx : Nat
  chan : Nat := 0
  timeslice : Nat := 0

/-- `createDistinctRouteIndex` composed with `createInputMatchers`: the matcher of each
distinct route, in the relayer's input order. -/
def distinctMatchers (rs : List Route) : List M :=
  (rs.filter (·.timeslice == 0)).map (fun r => routeMatcher r.spec.matcher)

/-- `matchToContext`: `ri` is the position in the distinct list. -/
def mtc : List M → Nat → Stack → Ctx → Except Err (Option Nat × Ctx)
  | [], _, _, c => .ok (none, c)
  | m :: ms, ri, s, c =>
    match mmatch m s c with
    | .error e => .error e
    | .ok (true, c') => .ok (some ri, c'.commit)
    | .ok (false, c') => mtc ms (ri + 1) s c'.discard

/-- `TimesliceIndex::isValid` + `VariableContextHelpers::getTimeslice`: variable 0. -/
def vld (c : Ctx) : Option Nat :=
  match c.get 0 with
  | .u64 t => some t
  | _ => none

/-- What `DataRelayer::relay` does with the header. -/
inductive RelayRes where
  /-- saved in slot `k` for input `input` at timeslice `ts`; `fresh`: the slot was invalid
  (`needsCleaning`, the old contents are pruned) -/
  | slot (k input ts : Nat) (fresh : Bool)
  /-- "Could not match incoming data to any input route" (:674-681): dropped -/
  | invalid
  /-- "Could not determine the timeslice for input" (:684-691): dropped -/
  | noTimeslice
  /-- `replaceLRUWith` (:694): with the default policy `Wait`, backpressure -/
  | lru (input ts : Nat)
  deriving DecidableEq, Repr

/-- One pass of `relay` over the slots: `wantValid` = the first loop (:607-619), else the
second (:623-636). Returns slot, input, timeslice and the slot's new context.  (The C++
also keeps what a match committed into a slot whose variable 0 stays unset; that only
happens for non-standard matchers and is dropped here.) -/
def pass (ms : List M) (s : Stack) (wantValid : Bool) : Nat → List Ctx → Except Err (Option (Nat × Nat × Nat × Ctx))
  | _, [] => .ok none
  | k, c :: cs =>
    if (vld c).isSome = wantValid then
      match mtc ms 0 s c with
      | .error e => .error e
      | .ok (some i, c') => match vld c' with
        | some t => .ok (some (k, i, t, c'))
        | none => pass ms s wantValid (k + 1) cs
      | .ok (none, _) => pass ms s wantValid (k + 1) cs
    else pass ms s wantValid (k + 1) cs

/-- `DataRelayer::relay`'s choice for a header stack, given the slot contexts
(`TimesliceIndex::mVariables`). -/
def relaySlots (ms : List M) (slots : List Ctx) (s : Stack) : Except Err RelayRes :=
  match pass ms s true 0 slots with
  | .error e => .error e
  | .ok (some (k, i, t, _)) => .ok (.slot k i t false)
  | .ok none =>
    match pass ms s false 0 slots with
    | .error e => .error e
    | .ok (some (k, i, t, _)) => .ok (.slot k i t true)
    | .ok none =>
      match mtc ms 0 s Ctx.reset with
      | .error e => .error e
      | .ok (none, _) => .ok .invalid
      | .ok (some i, c') => match vld c' with
        | none => .ok .noTimeslice
        | some t => .ok (.lru i t)

/-! ## First match -/

/-- The first route (from position `ri`) whose fields match. -/
def firstFrom : List (DataHeader → DPH → Bool) → Nat → DataHeader → DPH → Option Nat
  | [], _, _, _ => none
  | f :: fs, ri, h, p => if f h p then some ri else firstFrom fs (ri + 1) h p

theorem commit_nil (c : Ctx) (hu : c.ups = []) : c.commit = c := by
  cases c; simp_all [Ctx.commit]

theorem discard_eq (c c' : Ctx) (hu : c.ups = []) (he : c'.elems = c.elems) : c'.discard = c := by
  cases c; cases c'; simp_all [Ctx.discard]

theorem vld_of (c : Ctx) (hu : c.ups = []) : vld c = match c.elems 0 with | .u64 t => some t | _ => none := by
  simp [vld, Ctx.get, hu]

/-- On a valid slot (timeslice `t`) a list of standard matchers answers the first route
whose fields match if `startTime = t`, nothing otherwise, and leaves the slot alone. -/
theorem mtc_valid (L : List (M × (DataHeader → DPH → Bool))) (hL : ∀ x ∈ L, Std x.1 x.2)
    (h : DataHeader) (p : DPH) (c : Ctx) (t : Nat) (hu : c.ups = []) (h0 : c.elems 0 = .u64 t) (ri : Nat) :
    mtc (L.map Prod.fst) ri (stk h p) c =
      .ok (if p.startTime = t then firstFrom (L.map Prod.snd) ri h p else none, c) := by
  induction L generalizing ri with
  | nil => simp [mtc, firstFrom]
  | cons x L ih =>
    have hx := hL x (by simp)
    have ih' := ih (fun y hy => hL y (by simp [hy]))
    simp only [List.map_cons, mtc, mmatch, hx.valid h p c t hu h0, firstFrom]
    by_cases ht : p.startTime = t
    · cases hf : x.2 h p
      · simp [ht, hf, discard_eq c c hu rfl, ih']
      · simp [ht, hf, commit_nil c hu]
    · have hb : (p.startTime == t) = false := by simp [ht]
      simp [hb, ht, discard_eq c c hu rfl, ih']

/-- On an empty slot a list of standard matchers answers the first route whose fields
match; on success the committed context is valid with timeslice `startTime`; on failure
the slot is left alone. -/
theorem mtc_fresh (L : List (M × (DataHeader → DPH → Bool))) (hL : ∀ x ∈ L, Std x.1 x.2)
    (h : DataHeader) (p : DPH) (c : Ctx) (hu : c.ups = []) (h0 : ∀ x, c.elems 0 ≠ .u64 x) (ri : Nat) :
    ∃ c', mtc (L.map Prod.fst) ri (stk h p) c = .ok (firstFrom (L.map Prod.snd) ri h p, c') ∧
      (firstFrom (L.map Prod.snd) ri h p = none → c' = c) ∧
      (∀ i, firstFrom (L.map Prod.snd) ri h p = some i → vld c' = some p.startTime) := by
  induction L generalizing ri with
  | nil => exact ⟨c, by simp [mtc, firstFrom], fun _ => rfl, by simp [firstFrom]⟩
  | cons x L ih =>
    have hx := hL x (by simp)
    obtain ⟨c1, he, hel, hc⟩ := hx.fresh h p c hu h0
    obtain ⟨c2, he2, hn2, hs2⟩ := ih (fun y hy => hL y (by simp [hy])) (ri + 1)
    cases hf : x.2 h p
    · refine ⟨c2, ?_, ?_, ?_⟩
      · simp only [List.map_cons, mtc, mmatch, he, hf, firstFrom, discard_eq c c1 hu hel]
        simpa [hf] using he2
      · simpa [firstFrom, hf] using hn2
      · simpa [firstFrom, hf] using hs2
    · refine ⟨c1.commit, ?_, ?_, ?_⟩
      · simp [List.map_cons, mtc, mmatch, he, hf, firstFrom]
      · intro hn; simp [firstFrom, hf] at hn
      · intro i _
        have hcu : c1.commit.ups = [] := rfl
        simp only [vld, Ctx.get, hcu, List.find?_nil, hc hf]

/-- The relayer's model of a slot: valid iff variable 0 is set, with that timeslice. -/
def SlotOk (c : Ctx) : Prop := c.ups = []

/-- First index in a list. -/
def firstK (P : Ctx → Bool) : List Ctx → Option Nat
  | [] => none
  | c :: cs => if P c then some 0 else (firstK P cs).map (· + 1)

theorem vld_some (c : Ctx) (hu : c.ups = []) (t : Nat) : vld c = some t ↔ c.elems 0 = .u64 t := by
  rw [vld_of c hu]; cases c.elems 0 <;> simp

theorem vld_none (c : Ctx) (hu : c.ups = []) : vld c = none ↔ ∀ x, c.elems 0 ≠ .u64 x := by
  rw [vld_of c hu]; cases c.elems 0 <;> simp

theorem pass_none (L : List (M × (DataHeader → DPH → Bool))) (hL : ∀ x ∈ L, Std x.1 x.2)
    (h : DataHeader) (p : DPH) (hf : firstFrom (L.map Prod.snd) 0 h p = none) (w : Bool)
    (cs : List Ctx) (hcs : ∀ c ∈ cs, SlotOk c) (k : Nat) :
    pass (L.map Prod.fst) (stk h p) w k cs = .ok none := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have hu : c.ups = [] := hcs c (by simp)
    have ih' := ih (fun c hc => hcs c (by simp [hc])) (k + 1)
    simp only [pass]
    split
    · cases hv : vld c with
      | some t =>
        rw [mtc_valid L hL h p c t hu ((vld_some c hu t).1 hv) 0, hf]
        simp [ih']
      | none =>
        obtain ⟨c', he, hn, -⟩ := mtc_fresh L hL h p c hu ((vld_none c hu).1 hv) 0
        rw [he, hf]; exact ih'
    · exact ih'

theorem pass_valid (L : List (M × (DataHeader → DPH → Bool))) (hL : ∀ x ∈ L, Std x.1 x.2)
    (h : DataHeader) (p : DPH) (i : Nat) (hf : firstFrom (L.map Prod.snd) 0 h p = some i)
    (cs : List Ctx) (hcs : ∀ c ∈ cs, SlotOk c) (k : Nat) :
    (pass (L.map Prod.fst) (stk h p) true k cs).map (Option.map fun x => (x.1, x.2.1, x.2.2.1)) =
      .ok ((firstK (fun c => vld c == some p.startTime) cs).map fun j => (j + k, i, p.startTime)) := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have hu : c.ups = [] := hcs c (by simp)
    have ih' := ih (fun c hc => hcs c (by simp [hc])) (k + 1)
    have shift : (Option.map (fun j => (j + (k + 1), i, p.startTime)) (firstK (fun c => vld c == some p.startTime) cs)) =
        Option.map (fun j => (j + k, i, p.startTime)) (Option.map (· + 1) (firstK (fun c => vld c == some p.startTime) cs)) := by
      cases firstK (fun c => vld c == some p.startTime) cs <;> simp; omega
    cases hv : vld c with
    | some t =>
      have h0 := (vld_some c hu t).1 hv
      by_cases ht : p.startTime = t
      · subst ht
        simp only [pass, hv, Option.isSome_some, if_true, mtc_valid L hL h p c _ hu h0 0, hf]
        simp [hv, firstK, Except.map]
      · simp only [pass, hv, Option.isSome_some, if_true, mtc_valid L hL h p c t hu h0 0, ht, if_false]
        rw [ih', firstK, hv]
        simp only [shift]
        simp [Ne.symm ht]
    | none =>
      simp only [pass, hv, Option.isSome_none]
      simp only [Bool.false_eq_true, if_false]
      rw [ih', firstK, hv, shift]
      simp

theorem pass_fresh (L : List (M × (DataHeader → DPH → Bool))) (hL : ∀ x ∈ L, Std x.1 x.2)
    (h : DataHeader) (p : DPH) (i : Nat) (hf : firstFrom (L.map Prod.snd) 0 h p = some i)
    (cs : List Ctx) (hcs : ∀ c ∈ cs, SlotOk c) (k : Nat) :
    (pass (L.map Prod.fst) (stk h p) false k cs).map (Option.map fun x => (x.1, x.2.1, x.2.2.1)) =
      .ok ((firstK (fun c => (vld c).isNone) cs).map fun j => (j + k, i, p.startTime)) := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have hu : c.ups = [] := hcs c (by simp)
    have ih' := ih (fun c hc => hcs c (by simp [hc])) (k + 1)
    have shift : (Option.map (fun j => (j + (k + 1), i, p.startTime)) (firstK (fun c => (vld c).isNone) cs)) =
        Option.map (fun j => (j + k, i, p.startTime)) (Option.map (· + 1) (firstK (fun c => (vld c).isNone) cs)) := by
      cases firstK (fun c => (vld c).isNone) cs <;> simp; omega
    cases hv : vld c with
    | some t =>
      simp only [pass, hv, Option.isSome_some]
      simp only [Bool.true_eq_false, if_false]
      rw [ih', firstK, hv, shift]
      simp
    | none =>
      obtain ⟨c', he, -, hs⟩ := mtc_fresh L hL h p c hu ((vld_none c hu).1 hv) 0
      simp only [pass, hv, Option.isSome_none, if_true, he, hf, hs i hf]
      simp [firstK, hv, Except.map]

/-- **The relayer's slot search with standard routes is Model.relay's.**  With standard
matchers and consistent slot contexts, `DataRelayer::relay` on `Stack{dh, dph}`:
no route matches → dropped (`invalid`); otherwise input `i` = the first route whose
fields match, at timeslice `dph.startTime`, into the first valid slot with that
timeslice, else the first invalid slot, else `replaceLRUWith` (Wait = backpressure).
`Relayer.relay p i t` (Model.lean) makes the same three choices with `findIdx`. -/
theorem relay_std (L : List (M × (DataHeader → DPH → Bool))) (hL : ∀ x ∈ L, Std x.1 x.2)
    (h : DataHeader) (p : DPH) (cs : List Ctx) (hcs : ∀ c ∈ cs, SlotOk c) :
    relaySlots (L.map Prod.fst) cs (stk h p) =
      .ok (match firstFrom (L.map Prod.snd) 0 h p with
        | none => .invalid
        | some i =>
          match firstK (fun c => vld c == some p.startTime) cs with
          | some k => .slot k i p.startTime false
          | none => match firstK (fun c => (vld c).isNone) cs with
            | some k => .slot k i p.startTime true
            | none => .lru i p.startTime) := by
  unfold relaySlots
  cases hfi : firstFrom (L.map Prod.snd) 0 h p with
  | none =>
    rw [pass_none L hL h p hfi true cs hcs 0, pass_none L hL h p hfi false cs hcs 0]
    obtain ⟨c', he, -, -⟩ := mtc_fresh L hL h p Ctx.reset rfl (by intro x hx; cases hx) 0
    rw [he, hfi]
  | some i =>
    have h1 := pass_valid L hL h p i hfi cs hcs 0
    have h2 := pass_fresh L hL h p i hfi cs hcs 0
    obtain ⟨c', he, -, hsome⟩ := mtc_fresh L hL h p Ctx.reset rfl (by intro x hx; cases hx) 0
    cases hp1 : pass (L.map Prod.fst) (stk h p) true 0 cs with
    | error e => rw [hp1] at h1; cases h1
    | ok r1 =>
      rw [hp1] at h1
      simp only [Except.map, Except.ok.injEq] at h1
      cases r1 with
      | some x =>
        obtain ⟨k, i', t, c⟩ := x
        cases hk : firstK (fun c => vld c == some p.startTime) cs
        · simp [hk] at h1
        · simp [hk] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1; rfl
      | none =>
        have hk1 : firstK (fun c => vld c == some p.startTime) cs = none := by
          cases hq : firstK (fun c => vld c == some p.startTime) cs
          · rfl
          · simp [hq] at h1
        simp only [hk1]
        cases hp2 : pass (L.map Prod.fst) (stk h p) false 0 cs with
        | error e => rw [hp2] at h2; cases h2
        | ok r2 =>
          rw [hp2] at h2
          simp only [Except.map, Except.ok.injEq] at h2
          cases r2 with
          | some y =>
            obtain ⟨k, i', t, c⟩ := y
            cases hk : firstK (fun c => (vld c).isNone) cs
            · simp [hk] at h2
            · simp [hk] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2; rfl
          | none =>
            have hk2 : firstK (fun c => (vld c).isNone) cs = none := by
              cases hq : firstK (fun c => (vld c).isNone) cs
              · rfl
              · simp [hq] at h2
            simp only [hk2, he, hfi, hsome i hfi]

/-- **The timeslice is the DataProcessingHeader's startTime** (as `relay` assumes, :504-506)
for every standard route. -/
theorem relay_timeslice (L : List (M × (DataHeader → DPH → Bool))) (hL : ∀ x ∈ L, Std x.1 x.2)
    (h : DataHeader) (p : DPH) (cs : List Ctx) (hcs : ∀ c ∈ cs, SlotOk c) (k i t : Nat) (f : Bool) :
    relaySlots (L.map Prod.fst) cs (stk h p) = .ok (.slot k i t f) → t = p.startTime ∧ firstFrom (L.map Prod.snd) 0 h p = some i := by
  rw [relay_std L hL h p cs hcs]
  cases firstFrom (L.map Prod.snd) 0 h p <;> simp
  split <;> (try split) <;> simp_all

/-! ## First match wins; shadowed routes -/

theorem firstFrom_ge (fs : List (DataHeader → DPH → Bool)) (ri : Nat) (h : DataHeader) (p : DPH) (i : Nat) :
    firstFrom fs ri h p = some i → ri ≤ i ∧ i < ri + fs.length ∧ (fs.getD (i - ri) (fun _ _ => false)) h p = true ∧
      ∀ j, ri ≤ j → j < i → (fs.getD (j - ri) (fun _ _ => false)) h p = false := by
  induction fs generalizing ri with
  | nil => simp [firstFrom]
  | cons f fs ih =>
    simp only [firstFrom]
    cases hf : f h p
    · intro he
      obtain ⟨a, b, c, d⟩ := ih (ri + 1) he
      refine ⟨by omega, by simp; omega, ?_, ?_⟩
      · have : i - ri = (i - (ri + 1)) + 1 := by omega
        rw [this]; simpa using c
      · intro j hj hji
        by_cases hjr : j = ri
        · subst hjr; simpa using hf
        · have : j - ri = (j - (ri + 1)) + 1 := by omega
          rw [this]; simpa using d j (by omega) hji
    · intro he; simp at he; subst he
      refine ⟨Nat.le_refl _, by simp, by simpa using hf, fun j h1 h2 => by omega⟩

/-- **Determinism / first match**: `relay` gives input `i` iff route `i` matches and no
earlier route does. -/
theorem route_first (fs : List (DataHeader → DPH → Bool)) (h : DataHeader) (p : DPH) (i : Nat) :
    firstFrom fs 0 h p = some i →
      (fs.getD i (fun _ _ => false)) h p = true ∧ ∀ j < i, (fs.getD j (fun _ _ => false)) h p = false := by
  intro he
  obtain ⟨-, -, c, d⟩ := firstFrom_ge fs 0 h p i he
  exact ⟨by simpa using c, fun j hj => by simpa using d j (Nat.zero_le _) hj⟩

/-- **Ambiguity**: when route `j` only matches what an earlier route `i` matches, `j` never
gets anything. -/
theorem shadowed_never (fs : List (DataHeader → DPH → Bool)) (i j : Nat) (hij : i < j)
    (hsub : ∀ h p, (fs.getD j (fun _ _ => false)) h p = true → (fs.getD i (fun _ _ => false)) h p = true) :
    ∀ h p, firstFrom fs 0 h p ≠ some j := by
  intro h p he
  obtain ⟨hj, hlt⟩ := route_first fs h p j he
  have := hlt i hij
  rw [hsub h p hj] at this; cases this

/-! ### A shadowed input starves a consumeWhenAll processor -/

/-- No slot holds input `j`. -/
def NoJ (r : Relayer) (j : Nat) : Prop := ∀ k, (r.slots k).present j = false

theorem noJ_relay {r r' : Relayer} {p i t j : Nat} {l : List Log} (hn : NoJ r j) (hij : i ≠ j)
    (h : r.relay p i t = some (r', l)) : NoJ r' j := by
  unfold Relayer.relay at h
  intro k
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    simp only [upd]; split
    · rename_i hk; subst hk; simp only [upd, if_neg (Ne.symm hij)]; exact hn _
    · exact hn k
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      simp only [upd]; split
      · simp [upd, Ne.symm hij]
      · exact hn k
    · cases h

theorem noJ_getReady {r : Relayer} {j : Nat} (hn : NoJ r j) : NoJ r.getReady.1 j := by
  have : ∀ (L : List Nat) (st : Relayer.Pass), (∀ k, (st.slots k).present j = false) →
      ∀ k, ((L.foldl r.visit st).slots k).present j = false := by
    intro L
    induction L with
    | nil => intro st h k; exact h k
    | cons x L ih =>
      intro st h k
      apply ih
      intro k'
      simp only [Relayer.visit]
      split
      · simp only [Relayer.visitOp]
        split <;> simp only [upd] <;> (try split) <;> simp_all
      · exact h k'
  intro k
  exact this _ _ (fun k => hn k) k

theorem allPresent_false_of_noJ (r : Relayer) (s : Slot) (j : Nat) (hj : j < r.nIn) (hs : s.present j = false) :
    r.allPresent s = false := by
  simp only [Relayer.allPresent, List.all_eq_false]
  exact ⟨j, by simp [hj], by simp [hs]⟩

/-- **A shadowed input starves the processor** (consumeWhenAll): while no slot holds input
`j` (`j < nIn`), `getReadyToProcess` hands out nothing; relaying any other input, and
every other relayer operation, keeps it that way (`noJ_relay`, `noJ_getReady`). -/
theorem shadow_no_consume (r : Relayer) (j : Nat) (hpol : r.policy = .consumeWhenAll) (hj : j < r.nIn)
    (hn : NoJ r j) : r.getReady.2 = [] := by
  have key : ∀ (L : List Nat) (st : Relayer.Pass), st.acts = [] → (∀ k, (st.slots k).present j = false) →
      (L.foldl r.visit st).acts = [] := by
    intro L
    induction L with
    | nil => intro st h _; exact h
    | cons x L ih =>
      intro st ha hp
      apply ih
      · simp only [Relayer.visit]
        split
        · rw [evalPolicy_cwa r hpol, allPresent_false_of_noJ r _ j hj (hp x)]
          simp [Relayer.visitOp, ha]
        · exact ha
      · intro k'
        simp only [Relayer.visit]
        split
        · simp only [Relayer.visitOp]
          split <;> simp only [upd] <;> (try split) <;> simp_all
        · exact hp k'
  simp only [Relayer.getReady]
  rw [key _ _ rfl (fun k => hn k)]
  rfl

/-! ## Transfer: devices driven by header stacks -/

/-- An event of a device whose processors receive real header stacks: `data p s` is a
message for processor `p` (`handleData` → `DataRelayer::relay`); everything else is as
in Model.lean, except that abstract `relay` events are not allowed. -/
inductive HEv where
  | data (p : Nat) (s : Stack)
  | ev (e : Ev)

/-- One header-level step.  `R p` are the field predicates of `p`'s distinct routes (the
`Std` field predicates of its matchers, in route order).  A header no route matches is
dropped and changes nothing (`RelayChoice::Type::Invalid`); a stack without
DataHeader/DataProcessingHeader is not a step (the C++ throws or dereferences null). -/
def hstep (R : Nat → List (DataHeader → DPH → Bool)) (d : Device) : HEv → Option Device
  | .data p s =>
    match getDH s, getDPH s with
    | some h, some q =>
      match firstFrom (R p) 0 h q with
      | some i => d.step (.relay p i q.startTime)
      | none => some d
    | _, _ => none
  | .ev (.relay _ _ _) => none
  | .ev e => d.step e

inductive HReachable (R : Nat → List (DataHeader → DPH → Bool)) : Device → Prop where
  | init {d : Device} : Init d → HReachable R d
  | step {d d' : Device} {e : HEv} : HReachable R d → hstep R d e = some d' → HReachable R d'

theorem hstep_cases {R : Nat → List (DataHeader → DPH → Bool)} {d d' : Device} {e : HEv} (h : hstep R d e = some d') :
    d' = d ∨ ∃ e', d.step e' = some d' := by
  cases e with
  | data p s =>
    simp only [hstep] at h
    split at h
    · split at h
      · exact Or.inr ⟨_, h⟩
      · injection h with h; exact Or.inl h.symm
    · cases h
  | ev e =>
    cases e <;> simp only [hstep] at h <;> first | cases h | exact Or.inr ⟨_, h⟩

/-- **Every header-level trace is a trace of the abstract model.** -/
theorem hreach_reach {R : Nat → List (DataHeader → DPH → Bool)} {d : Device} (h : HReachable R d) : Reachable d := by
  induction h with
  | init hi => exact .init hi
  | step _ hs ih =>
    rcases hstep_cases hs with he | ⟨e', he'⟩
    · subst he; exact ih
    · exact .step ih he'

/-! The relayer theorems, for real headers. -/

theorem h_oldestIn_monotone {R} {d d' : Device} {e : HEv} (h : HReachable R d) (hs : hstep R d e = some d') (p : Nat) :
    (d.procs p).r.oldestIn ≤ (d'.procs p).r.oldestIn := by
  rcases hstep_cases hs with he | ⟨e', he'⟩
  · subst he; exact Nat.le_refl _
  · exact oldestIn_monotone (hreach_reach h) he' p

theorem h_complete_matches {R} {d d' : Device} {p s : Nat} (h : HReachable R d) (hre : (d.procs p).reentrant = false)
    (hs : hstep R d (.ev (.complete p s)) = some d') :
    ∃ a v t g, d'.log = d.log ++ [.dispatched p s a v t g] ∧ v = true ∧ t = a.ts ∧ g = a.gen :=
  complete_matches (hreach_reach h) hre hs

theorem h_no_dispatch_after_eos {R} {d d' : Device} {e : HEv} {p : Nat} (h : HReachable R d)
    (hd : (d.procs p).eosDone = true) (hs : hstep R d e = some d') :
    (d'.procs p).streams = [] ∧ (d'.procs p).eosDone = true := by
  rcases hstep_cases hs with he | ⟨e', he'⟩
  · subst he; exact ⟨((reachable_Inv (hreach_reach h) p).eos hd).2.1, hd⟩
  · exact no_dispatch_after_eos (hreach_reach h) hd he'

theorem h_announce_never_overtakes {R} {d : Device} {p : Nat} (h : HReachable R d) (hre : (d.procs p).reentrant = false) :
    ∀ st ∈ (d.procs p).streams,
      (∀ a ∈ st.batch, (d.procs p).lastAnn ≤ a.ts) ∧ (∀ a, st.cur = some a → (d.procs p).lastAnn ≤ a.ts) :=
  announce_never_overtakes (hreach_reach h) hre

theorem h_serial_exclusive {R} {d : Device} (h : HReachable R d) (hser : d.serial = true) :
    ∀ p q, p < d.nProcs → q < d.nProcs → (d.procs p).streams ≠ [] → (d.procs q).streams ≠ [] → p = q :=
  serial_exclusive (hreach_reach h) hser

theorem h_eos_drops_only_incomplete {R} {d : Device} {p : Nat} (h : HReachable R d)
    (hpol : (d.procs p).r.policy = .consumeWhenAll) (hre : (d.procs p).reentrant = false)
    (hnil : (d.procs p).streams = []) (hready : (d.procs p).r.getReady.2 = []) :
    let r1 := ((d.procs p).r.getReady.1.invalidateOld.prunePending p).1
    ∀ k, k < r1.nSlots → (r1.slots k).valid = true → r1.allPresent (r1.slots k) = false :=
  eos_drops_only_incomplete (hreach_reach h) hpol hre hnil hready

/-! ## Executable checks: test_DataRelayer routes -/

def tpcCl : CDM := cdm "TPC" "CLUSTERS" 0
def itsCl : CDM := cdm "ITS" "CLUSTERS" 0
def rA : Route := ⟨⟨"clusters".toList, .concrete tpcCl, .timeframe, []⟩, 0, 0, 0⟩
def rB : Route := ⟨⟨"its".toList, .concrete itsCl, .timeframe, []⟩, 1, 0, 0⟩
def msAB := distinctMatchers [rA, rB]
def resetSlots (n : Nat) : List Ctx := List.replicate n Ctx.reset

def slotOf (r : Except Err RelayRes) : Option RelayRes := match r with | .ok x => some x | .error _ => none

-- TestRelay: TPC/CLUSTERS/0 at timeslice 0 -> input 0; ITS/CLUSTERS/0 -> input 1
#guard slotOf (relaySlots msAB (resetSlots 4) (stk (hdr "CLUSTERS" "TPC" 0) ⟨0, 0, 0, false⟩)) == some (.slot 0 0 0 true)
#guard slotOf (relaySlots msAB [Ctx.at0 0, Ctx.reset] (stk (hdr "CLUSTERS" "ITS" 0) ⟨0, 0, 0, false⟩)) == some (.slot 0 1 0 false)
-- a second timeslice goes to the next free slot; with none free: LRU (Wait)
#guard slotOf (relaySlots msAB [Ctx.at0 0, Ctx.reset] (stk (hdr "CLUSTERS" "TPC" 0) ⟨1, 0, 0, false⟩)) == some (.slot 1 0 1 true)
#guard slotOf (relaySlots msAB [Ctx.at0 0, Ctx.at0 1] (stk (hdr "CLUSTERS" "TPC" 0) ⟨2, 0, 0, false⟩)) == some (.lru 0 2)
-- unknown data: Invalid
#guard slotOf (relaySlots msAB [Ctx.at0 0] (stk (hdr "CLUSTERS" "TRD" 0) ⟨0, 0, 0, false⟩)) == some .invalid
-- the wrong subspec does not match a concrete route
#guard slotOf (relaySlots msAB [Ctx.reset] (stk (hdr "CLUSTERS" "TPC" 1) ⟨0, 0, 0, false⟩)) == some .invalid

/-! ## Findings -/

/-- **R0 (ambiguity)**: inputs `[a: TST/A (any subspec), b: TST/A/1]`: `TST/A/1` always
goes to `a`; `b` never gets anything (`shadowed_never`), so with consumeWhenAll no slot
ever completes (`shadow_no_consume`). -/
def overlap : List Route :=
  [⟨⟨"a".toList, .tree (ddmType (cdtm "TST" "A")), .timeframe, []⟩, 0, 0, 0⟩,
   ⟨⟨"b".toList, .concrete (cdm "TST" "A" 1), .timeframe, []⟩, 1, 0, 0⟩]

theorem overlap_goes_to_a :
    slotOf (relaySlots (distinctMatchers overlap) [Ctx.reset, Ctx.reset] (stk (hdr "A" "TST" 1) ⟨3, 0, 0, false⟩)) =
      some (.slot 0 0 3 true) ∧
    slotOf (relaySlots (distinctMatchers overlap) [Ctx.at0 3, Ctx.reset] (stk (hdr "A" "TST" 1) ⟨3, 0, 0, false⟩)) =
      some (.slot 0 0 3 false) := by decide

theorem overlap_b_shadowed (h : DataHeader) (p : DPH) :
    firstFrom [fun h _ => typeFields (cdtm "TST" "A") h, fun h _ => fields (cdm "TST" "A" 1) h] 0 h p ≠ some 1 := by
  apply shadowed_never _ 0 1 (by decide)
  intro h p
  show fields (cdm "TST" "A" 1) h = true → typeFields (cdtm "TST" "A") h = true
  intro hb
  simp only [fields, typeFields, cdm, cdtm, Bool.and_eq_true] at hb ⊢
  exact ⟨hb.1.1, hb.1.2⟩

/-- **R1**: a tree without a `StartTimeValueMatcher` (e.g. `DataDescriptorMatcher{Op::Just,
OriginValueMatcher{"TST"}}` given to `InputSpec`) matches against any valid slot: data
with `startTime = 7` is put into the slot holding timeslice 5. -/
theorem noStartTime_mixes :
    let rs : List Route := [⟨⟨"x".toList, .tree (.node .just (lo "TST".toList) cfalse), .timeframe, []⟩, 0, 0, 0⟩]
    slotOf (relaySlots (distinctMatchers rs) [Ctx.at0 5, Ctx.reset] (stk (hdr "A" "TST" 0) ⟨7, 0, 0, false⟩)) =
      some (.slot 0 0 5 false) := by decide

/-- ... and with no valid slot it is dropped as "Could not determine the timeslice". -/
theorem noStartTime_dropped :
    let rs : List Route := [⟨⟨"x".toList, .tree (.node .just (lo "TST".toList) cfalse), .timeframe, []⟩, 0, 0, 0⟩]
    slotOf (relaySlots (distinctMatchers rs) [Ctx.reset, Ctx.reset] (stk (hdr "A" "TST" 0) ⟨7, 0, 0, false⟩)) =
      some .noTimeslice := by decide

/-- The context of a slot after `relay` committed a match of the origin-only matcher. -/
def originSlot (desc : String) (sub t : Nat) : Ctx :=
  { elems := fun k => if k = 0 then .u64 t else if k = 1 then .str desc.toList else if k = 2 then .u32 sub else .none }

/-- **R2**: inputs `[x: InputSpec{"x", DataOrigin{"TST"}}, y: ITS/B/0]`.  `TST/A` at
timeslice 3 binds slot 0 to description A (variables 1, 2); `TST/C` at the same timeslice
does not match slot 0 and opens slot 1, also with timeslice 3; `ITS/B` of timeslice 3
goes to slot 0, so slot 1 can never complete. -/
theorem originOnly_two_slots :
    let rs : List Route := [⟨⟨"x".toList, .tree (ddmOrigin (mkDesc 4 "TST".toList)), .timeframe, []⟩, 0, 0, 0⟩,
                            ⟨⟨"y".toList, .concrete (cdm "ITS" "B" 0), .timeframe, []⟩, 1, 0, 0⟩]
    slotOf (relaySlots (distinctMatchers rs) [Ctx.reset, Ctx.reset] (stk (hdr "A" "TST" 0) ⟨3, 0, 0, false⟩)) =
      some (.slot 0 0 3 true) ∧
    slotOf (relaySlots (distinctMatchers rs) [originSlot "A" 0 3, Ctx.reset] (stk (hdr "C" "TST" 0) ⟨3, 0, 0, false⟩)) =
      some (.slot 1 0 3 true) ∧
    slotOf (relaySlots (distinctMatchers rs) [originSlot "A" 0 3, originSlot "C" 0 3] (stk (hdr "B" "ITS" 0) ⟨3, 0, 0, false⟩)) =
      some (.slot 0 1 3 false) := by decide

end DPL.Data
