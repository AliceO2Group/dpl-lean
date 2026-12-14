import DplLean.Routing

/-!
# Matchers with `ContextRef` variables: the relayer's choice in general

C++ (O2 remote/dev e0117406d359):
* `VariableContext` (DataDescriptorMatcher.h:75-116, DataDescriptorMatcher.cxx:27-72,
  DataDescriptorMatcher.inc:20-28): 16 elements (`MAX_MATCHING_VARIABLE`) and a buffer of
  16 pending updates (`MAX_UPDATES_PER_QUERY`). `get(pos)` returns the *first* pending
  update for `pos`, else `mElements.at(pos)` (throws for `pos ≥ 16`); `put` appends
  (`mUpdates[mPerformedUpdates++]`, no bounds check); `commit` applies the updates in
  order (the *last* one for a position wins); `discard` drops them; `reset` sets every
  element to `None`. Model: `Ctx` (DataModel.lean), unbounded.
* The leaves (DataDescriptorMatcher.cxx:74-145): a `ContextRef` leaf compares with the
  variable if it holds a value *of its own type*, else `put`s the header's field and
  matches; `StartTimeValueMatcher` binding also puts positions 12-15 (`ContextPos`,
  DataDescriptorMatcher.h:50-56).
* One context per slot (`TimesliceIndex::mVariables`, `getVariablesForSlot`,
  TimesliceIndex.inc:62-66); a slot is valid iff variable 0 holds a `uint64_t`
  (`isValid`, TimesliceIndex.inc:20-29); `markAsInvalid` = `reset` (:50-54).
* `matchToContext` (DataRelayer.cxx:272-287) matches the routes in order *in the slot's
  context*: `commit` on the first success, `discard` after every failure. Since #16353
  (on remote/dev 73f2b83c8f62, DataRelayer.cxx:278-316) it tries only the first concrete
  route with the header's key and the non-concrete routes, in route order, through
  `tryRoute`, which keeps the commit / discard per route; the routes it skips are concrete
  routes of another key, which cannot match (`RoutingCost.fast_eq`, for matchers that
  do not throw).
  `DataRelayer::relay` (:591-622) runs it on every valid slot, then every invalid slot,
  and uses the slot only if variable 0 holds a timeslice afterwards (`getInputTimeslice`,
  :475-501); a success without a timeslice has *already committed* into that slot's
  context and the scan goes on.

What this module proves:
* `mtc_independent` (any trees): each route is evaluated against the slot's committed
  bindings, never against what an earlier failed route left: a failed match leaves
  nothing behind (`discard`).  `passC_dec`: the relayer's decision is `Routing.pass`'s,
  for any trees, with the slot contexts as state (`passC`, `relayC`).
* `VStd ty m sem`: `m` is a *variable-standard* matcher with semantics `sem`: on a slot
  with committed bindings `env`, it matches iff `sem h p env = some env'`, and leaves the
  bindings `env'` (the old ones extended).  Proved for every chain
  `And(a₁, And(a₂, … Just(StartTime(ref 0))))` whose atoms are pure trees or
  `Origin/Description/SubSpec(ref k)` leaves with `1 ≤ k < 12` used at one type
  (`vstd_chain`: the query builder's trees, `dataDescriptorMatcherFrom` of a
  ConcreteDataMatcher / ConcreteDataTypeMatcher / DataOrigin / DataDescription, and their
  JSON round trip), and for `And(StartTime(ref 0), pure)` (`vstd_timeFirst`: the
  relayer's `fromConcreteMatcher`).
* **`relay_var`** (relay_std with variables): with variable-standard routes and
  well-typed slot contexts, `DataRelayer::relay` = `relayV`: the first *valid* slot `k`
  on whose bindings some route matches (route = the first such, *for that slot*; the
  slot's timeslice is then `startTime`), else the first invalid slot on whose bindings
  some route matches, else LRU / Invalid by the pristine context.  So "the model's choice"
  with shared variables is per slot: the input index is the first route consistent with
  the slot's bindings, and a valid slot of the same timeslice is skipped when the
  bindings disagree (`relayV` vs Model.relay).  `relayC_vstd`: those routes keep every
  slot context committed and well typed and nothing leaks (`passC_vstd`: only the chosen
  slot changes), so `relay_var` applies along any sequence of relays (`markAsInvalid` =
  `reset`, `associate` and the pristine context of `replaceLRUWith` are well typed too).
  Without variables (`Std`) the route does not depend on the slot and `relayV` is
  Routing.`relay_std`'s choice.
* `semChain_bound`: a variable bound by one input of a slot constrains every other input
  of that slot that uses it.

Findings (traces checked by `decide`):
* V1 (`populator_split`, `populator_never_joins`): o2DummyPopulatorWorkflow's
  `InputSpec{"a","TS1"}`, `InputSpec{"b","TS2"}` share variables 1 (description) and 2
  (subspec): `TS2/A2/0` never joins the slot of `TS1/A1/0` of the same timeslice; every
  (description, subspec) opens its own slot.
* V2 (`leak_commit`): a route that matches without binding variable 0 commits its other
  bindings into an *invalid* slot it does not use; `reset` never runs on an invalid slot,
  so the binding stays and later rejects data that a clean slot accepts.  Needs a tree
  that can succeed without `StartTime(ref 0)`; no framework builder makes one.
* V3 (`typeclash_free`): a variable used at two types (`Origin(ref 1)` and `SubSpec(ref 1)`)
  never constrains anything: `get` returns the first pending update, `commit` keeps the last.
* V4 (`alias13`): positions 12-15 are written by every `StartTime` binding; a
  `SubSpec(ref 13)` compares with the run number.
* V5 (`overflow20`): a tree with four binding `StartTime` leaves makes 20 `put`s in one
  match: `mUpdates[16..19]` are written past the `std::array` (undefined behaviour).
* V6 (`pending_on_throw`): `matchToContext` does not discard on an exception; a
  `ContextRef` ≥ 16 throws in `mElements.at` after earlier leaves have put, and those
  pending updates stay in the slot context (`get` and `isValid` read them first).
  `handleData` drops stacks without DataHeader / DataProcessingHeader before `relay`
  (DataProcessingDevice.cxx:1970-1990), so only ref ≥ 16 can throw.

Real users of variables other than 0: `dataDescriptorMatcherFrom(DataOrigin)`
(DataSpecUtils.cxx:533-549; `InputSpec(binding, DataOrigin)`, InputSpec.cxx:59-68), used by
`AnalysisSupportHelpers::getOutputObjHistSink` (AnalysisSupportHelpers.cxx:198, one input)
and o2DummyPopulatorWorkflow.cxx:69 (two inputs, V1); `dataDescriptorMatcherFrom(DataDescription)`
(:551-566) has no caller.  The query language has no variables
(DataDescriptorQueryBuilder.cxx:146 only `StartTime(ref 0)`); the JSON importer
(WorkflowSerializationHelpers.cxx:840-851) reads `ContextRef`s back as written.
O2Physics, QualityControl, O2DPG: no `ContextRef`, no origin-only `InputSpec`.
-/

namespace DPL.Data.Var

open DPL.Data

/-! ## The bindings a match sees -/

/-- `env` updated at `k`. -/
def upd' (e : Nat → CV) (k : Nat) (v : CV) : Nat → CV := fun j => if j = k then v else e j

/-- What `VariableContext::get` returns at every position. -/
def view (c : Ctx) : Nat → CV := c.get

/-- Pending updates at distinct positions, none of them `None`. -/
def Clean (c : Ctx) : Prop := (c.ups.map Prod.fst).Nodup ∧ ∀ u ∈ c.ups, u.2 ≠ .none

theorem view_nil (c : Ctx) (hu : c.ups = []) : view c = c.elems := by
  funext j; simp [view, Ctx.get, hu]

theorem find_none_of_not_mem (ups : List (Nat × CV)) (k : Nat) (h : k ∉ ups.map Prod.fst) :
    ups.find? (·.1 == k) = none := by
  rw [List.find?_eq_none]
  intro x hx hxk
  exact h (List.mem_map.2 ⟨x, hx, by simpa using hxk⟩)

theorem view_put (c : Ctx) (k : Nat) (v : CV) (hk : k ∉ c.ups.map Prod.fst) :
    view (c.put k v) = upd' (view c) k v := by
  funext j
  simp only [view, Ctx.get, Ctx.put, upd', List.find?_append]
  by_cases hj : j = k
  · subst hj; rw [find_none_of_not_mem _ _ hk]; simp
  · have : ([(k, v)] : List (Nat × CV)).find? (·.1 == j) = none := by
      simp [Ne.symm hj]
    rw [this, ite_eq_right_iff.2 (fun e => absurd e hj)]
    cases c.ups.find? (·.1 == j) <;> rfl

theorem not_mem_of_view_none (c : Ctx) (hc : Clean c) (k : Nat) (hv : view c k = .none) :
    k ∉ c.ups.map Prod.fst := by
  intro hm
  cases hf : c.ups.find? (·.1 == k) with
  | none =>
    rw [List.find?_eq_none] at hf
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
    exact hf u hu (by simp)
  | some u =>
    have hu := List.mem_of_find?_eq_some hf
    have : view c k = u.2 := by simp [view, Ctx.get, hf]
    exact hc.2 u hu (this ▸ hv)

theorem clean_put (c : Ctx) (hc : Clean c) (k : Nat) (v : CV) (hk : k ∉ c.ups.map Prod.fst) (hv : v ≠ .none) :
    Clean (c.put k v) := by
  refine ⟨?_, ?_⟩
  · simp only [Ctx.put, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨hc.1, by simp, ?_⟩
    intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hk ha
  · intro u hu
    simp only [Ctx.put, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact hc.2 u hu
    · exact hv

theorem foldl_upd (ups : List (Nat × CV)) (e : Nat → CV) (hn : (ups.map Prod.fst).Nodup) (j : Nat) :
    ups.foldl (fun e u => fun k => if k = u.1 then u.2 else e k) e j =
      match ups.find? (·.1 == j) with
      | some u => u.2
      | none => e j := by
  induction ups generalizing e with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons, ih _ hn.2]
    by_cases hj : j = u.1
    · subst hj
      rw [find_none_of_not_mem _ _ hn.1]
      simp
    · have : (u :: us).find? (·.1 == j) = us.find? (·.1 == j) := by
        simp [List.find?_cons, Ne.symm hj]
      rw [this]
      cases us.find? (·.1 == j) <;> simp [hj]

/-- `VariableContext::commit` makes the elements what `get` returned. -/
theorem commit_view (c : Ctx) (hn : (c.ups.map Prod.fst).Nodup) : c.commit.elems = view c := by
  funext j
  simp only [Ctx.commit, view, Ctx.get]
  exact foldl_upd _ _ hn j

/-! ## Any tree: what a match changes, and route independence -/

/-- A match only appends pending updates; the committed elements are untouched. -/
theorem eval_elems : ∀ (m : M) (left : Bool) (s : Stack) (c : Ctx) (b : Bool) (c' : Ctx),
    eval left m s c = .ok (b, c') → c'.elems = c.elems := by
  intro m
  induction m with
  | leaf l =>
    intro left s c b c' h
    cases l with
    | const x => simp [eval, evalLeaf] at h; rw [← h.2]
    | origin v =>
      simp only [eval, evalLeaf] at h
      split at h
      · cases v with
        | lit x => simp [strLeaf] at h; rw [← h.2]
        | ref k => simp only [strLeaf] at h; split at h <;> (simp at h; rw [← h.2]; try rfl)
      · cases h
    | desc v =>
      simp only [eval, evalLeaf] at h
      split at h
      · cases v with
        | lit x => simp [strLeaf] at h; rw [← h.2]
        | ref k => simp only [strLeaf] at h; split at h <;> (simp at h; rw [← h.2]; try rfl)
      · cases h
    | sub v =>
      simp only [eval, evalLeaf] at h
      split at h
      · cases v with
        | lit x => simp [subLeaf] at h; rw [← h.2]
        | ref k => simp only [subLeaf] at h; split at h <;> (simp at h; rw [← h.2]; try rfl)
      · cases h
    | start v sc =>
      simp only [eval, evalLeaf] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases v with
          | lit x => simp [startLeaf] at h; rw [← h.2]
          | ref k => simp only [startLeaf] at h; split at h <;> (simp at h; rw [← h.2]; try rfl)
  | node op l r ihl ihr =>
    intro left s c b c' h
    simp only [eval] at h
    split at h
    · cases h
    · rename_i lv c1 hl
      have e1 := ihl _ _ _ _ _ hl
      split at h
      · simp at h; rw [← h.2, e1]
      · split at h
        · simp at h; rw [← h.2, e1]
        · split at h
          · simp at h; rw [← h.2, e1]
          · split at h
            · simp at h; rw [← h.2, e1]
            · split at h
              · cases h
              · rename_i rv c2 hr
                simp at h; rw [← h.2, ihr _ _ _ _ _ hr, e1]

/-- `matchToContext` with every route evaluated against the same (committed) context:
the first route whose evaluation succeeds, committed. -/
def firstC : List M → Nat → Stack → Ctx → Except Err (Option Nat × Ctx)
  | [], _, _, c => .ok (none, c)
  | m :: ms, ri, s, c =>
    match mmatch m s c with
    | .error e => .error e
    | .ok (true, c') => .ok (some ri, c'.commit)
    | .ok (false, _) => firstC ms (ri + 1) s c

/-- **A failed match leaves nothing behind** (any trees): on a slot context with no
pending updates, `matchToContext` evaluates every route against the slot's committed
bindings, independently of what earlier routes put (DataRelayer.cxx:284 `discard`). -/
theorem mtc_independent (ms : List M) (ri : Nat) (s : Stack) (c : Ctx) (hu : c.ups = []) :
    mtc ms ri s c = firstC ms ri s c := by
  induction ms generalizing ri with
  | nil => rfl
  | cons m ms ih =>
    simp only [mtc, firstC]
    cases hm : mmatch m s c with
    | error e => rfl
    | ok r =>
      obtain ⟨b, c'⟩ := r
      cases b
      · simp only
        rw [discard_eq c c' hu (eval_elems m true s c false c' hm)]
        exact ih (ri + 1)
      · rfl

theorem firstC_none (ms : List M) (ri : Nat) (s : Stack) (c c' : Ctx) :
    firstC ms ri s c = .ok (none, c') → c' = c := by
  induction ms generalizing ri with
  | nil => intro h; simp [firstC] at h; exact h.symm
  | cons m ms ih =>
    intro h
    simp only [firstC] at h
    split at h
    · cases h
    · simp at h
    · exact ih _ h

/-! ## The relayer with the slot contexts as state -/

/-- One slot pass of `DataRelayer::relay` (DataRelayer.cxx:591-603 / :607-621), with the
contexts as state: `matchToContext` works in `mVariables[slot]` itself, so a match that
succeeds without setting variable 0 stays committed in that slot (`leak`), and the scan
goes on. An exception leaves the context as it was at the throw (not modelled here, see
`pending_on_throw`). -/
def passC (ms : List M) (s : Stack) (wantValid : Bool) : Nat → List Ctx →
    Except Err (Option (Nat × Nat × Nat) × List Ctx)
  | _, [] => .ok (none, [])
  | k, c :: cs =>
    if (vld c).isSome = wantValid then
      match mtc ms 0 s c with
      | .error e => .error e
      | .ok (some i, c') => match vld c' with
        | some t => .ok (some (k, i, t), c' :: cs)
        | none => (passC ms s wantValid (k + 1) cs).map fun r => (r.1, c' :: r.2)
      | .ok (none, c') => (passC ms s wantValid (k + 1) cs).map fun r => (r.1, c' :: r.2)
    else (passC ms s wantValid (k + 1) cs).map fun r => (r.1, c :: r.2)

/-- `DataRelayer::relay` up to the save (:591-644), with the slot contexts it leaves.
`replaceLRUWith` with `Wait` changes nothing. -/
def relayC (ms : List M) (cs : List Ctx) (s : Stack) : Except Err (RelayRes × List Ctx) :=
  match passC ms s true 0 cs with
  | .error e => .error e
  | .ok (some (k, i, t), cs1) => .ok (.slot k i t false, cs1)
  | .ok (none, cs1) =>
    match passC ms s false 0 cs1 with
    | .error e => .error e
    | .ok (some (k, i, t), cs2) => .ok (.slot k i t true, cs2)
    | .ok (none, cs2) =>
      match mtc ms 0 s Ctx.reset with
      | .error e => .error e
      | .ok (none, _) => .ok (.invalid, cs2)
      | .ok (some i, c') => match vld c' with
        | none => .ok (.noTimeslice, cs2)
        | some t => .ok (.lru i t, cs2)

theorem passC_dec (ms : List M) (s : Stack) (w : Bool) (k : Nat) (cs : List Ctx) :
    (passC ms s w k cs).map (·.1) = (pass ms s w k cs).map (Option.map fun x => (x.1, x.2.1, x.2.2.1)) := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    simp only [passC, pass]
    split
    · cases mtc ms 0 s c with
      | error e => rfl
      | ok r =>
        obtain ⟨o, c'⟩ := r
        cases o with
        | none =>
          simp only
          rw [← ih]; cases passC ms s w (k + 1) cs <;> rfl
        | some i =>
          simp only
          cases vld c' with
          | some t => rfl
          | none => simp only; rw [← ih]; cases passC ms s w (k + 1) cs <;> rfl
    · rw [← ih]; cases passC ms s w (k + 1) cs <;> rfl

/-! ## Variable-standard matchers -/

/-- The type a variable is used at (`std::string` for origin / description, `uint32_t`
for the subspec). -/
inductive Kind where
  | str
  | u32
  deriving DecidableEq, Repr

def fits : Kind → CV → Bool
  | _, .none => true
  | .str, .str _ => true
  | .u32, .u32 _ => true
  | _, _ => false

/-- Bindings at the types `ty` says (positions 1-11), and variable 0 unset or a timeslice. -/
def Typed (ty : Nat → Kind) (env : Nat → CV) : Prop :=
  (∀ k, 1 ≤ k → k < 12 → fits (ty k) (env k) = true) ∧ (env 0 = .none ∨ ∃ t, env 0 = .u64 t)

theorem typed_reset (ty : Nat → Kind) : Typed ty Ctx.reset.elems :=
  ⟨fun k _ _ => by simp [Ctx.reset, fits], Or.inl rfl⟩

/-- The semantics of a route: from the slot's committed bindings to the bindings after a
successful match, `none` when it does not match. -/
abbrev Sem := DataHeader → DPH → (Nat → CV) → Option (Nat → CV)

/-- `m` is variable-standard with semantics `sem`. -/
structure VStd (ty : Nat → Kind) (m : M) (sem : Sem) : Prop where
  run : ∀ h p (c : Ctx), c.ups = [] → Typed ty c.elems →
    ∃ c', eval true m (stk h p) c = .ok ((sem h p c.elems).isSome, c') ∧ c'.elems = c.elems ∧
      (c'.ups.map Prod.fst).Nodup ∧ ∀ e, sem h p c.elems = some e → view c' = e
  typed : ∀ h p env e, Typed ty env → sem h p env = some e → Typed ty e
  time : ∀ h p env e, sem h p env = some e → e 0 = .u64 p.startTime

/-! ### Chains of atoms -/

/-- An atom of a chain: a pure tree or a variable leaf. -/
inductive Atom where
  | pure (n : M)
  | oref (k : Nat)
  | dref (k : Nat)
  | sref (k : Nat)

def Atom.toM : Atom → M
  | .pure n => n
  | .oref k => .leaf (.origin (.ref k))
  | .dref k => .leaf (.desc (.ref k))
  | .sref k => .leaf (.sub (.ref k))

/-- A well-formed atom: variables 1-11, at the type `ty` gives them. -/
def AtomOk (ty : Nat → Kind) : Atom → Prop
  | .pure n => pureM n = true
  | .oref k => 1 ≤ k ∧ k < 12 ∧ ty k = .str
  | .dref k => 1 ≤ k ∧ k < 12 ∧ ty k = .str
  | .sref k => 1 ≤ k ∧ k < 12 ∧ ty k = .u32

/-- An atom on the bindings: the C++ leaf with `get` = `env`. -/
def stepA (a : Atom) (h : DataHeader) (p : DPH) (env : Nat → CV) : Option (Nat → CV) :=
  match a with
  | .pure n => if den n h p then some env else none
  | .oref k => match env k with
    | .str s => if strnEq 4 h.dataOrigin s then some env else none
    | _ => some (upd' env k (.str (cstr h.dataOrigin)))
  | .dref k => match env k with
    | .str s => if strnEq 16 h.dataDescription s then some env else none
    | _ => some (upd' env k (.str (cstr h.dataDescription)))
  | .sref k => match env k with
    | .u32 x => if h.subSpecification == x then some env else none
    | _ => some (upd' env k (.u32 h.subSpecification))

/-- What a binding `StartTimeValueMatcher(ref 0)` puts (DataDescriptorMatcher.cxx:131-139). -/
def bind0E (env : Nat → CV) (h : DataHeader) (p : DPH) : Nat → CV :=
  upd' (upd' (upd' (upd' (upd' env 0 (.u64 (p.startTime / 1))) 12 (.u64 p.creation)) 13
    (.u32 h.runNumber)) 14 (.u32 h.tfCounter)) 15 (.u32 h.firstTForbit)

/-- `Just(StartTime(ref 0))` on the bindings. -/
def stepT (h : DataHeader) (p : DPH) (env : Nat → CV) : Option (Nat → CV) :=
  match env 0 with
  | .u64 x => if p.startTime / 1 == x then some env else none
  | _ => some (bind0E env h p)

/-- The semantics of `chain (as.map Atom.toM)`. -/
def semChain : List Atom → Sem
  | [], h, p, env => stepT h p env
  | a :: as, h, p, env => match stepA a h p env with
    | none => none
    | some e => semChain as h p e

def chainA (as : List Atom) : M := chain (as.map Atom.toM)

theorem eval_and_true (l r : M) (s : Stack) (c c1 : Ctx) (left : Bool) (h : eval true l s c = .ok (true, c1)) :
    eval left (.node .and l r) s c = eval false r s c1 := by
  simp only [eval, h]
  simp
  cases eval false r s c1 with
  | error e => rfl
  | ok x => obtain ⟨rv, c2⟩ := x; simp [combine]

theorem eval_and_false (l r : M) (s : Stack) (c c1 : Ctx) (left : Bool) (h : eval true l s c = .ok (false, c1)) :
    eval left (.node .and l r) s c = .ok (false, c1) := by
  simp [eval, h]

/-- The invariant of a context during a chain match. -/
def CI (ty : Nat → Kind) (c : Ctx) : Prop :=
  Clean c ∧ (∀ u ∈ c.ups, 1 ≤ u.1 ∧ u.1 < 12) ∧ Typed ty (view c)

theorem bind_mem (c : Ctx) (hk : ∀ u ∈ c.ups, 1 ≤ u.1 ∧ u.1 < 12) (j : Nat) (hj : j = 0 ∨ 12 ≤ j) :
    j ∉ c.ups.map Prod.fst := by
  intro hm
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
  have := hk u hu; omega

theorem not_mem_app (L : List (Nat × CV)) (j k : Nat) (v : CV) (h : j ∉ L.map Prod.fst) (hjk : j ≠ k) :
    j ∉ (L ++ [(k, v)]).map Prod.fst := by
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
  exact ⟨h, hjk⟩

/-- The binding `StartTime(ref 0)` leaf. -/
theorem view_bind0 (c : Ctx) (hc : Clean c) (hk : ∀ u ∈ c.ups, 1 ≤ u.1 ∧ u.1 < 12) (h : DataHeader) (p : DPH) :
    view (bind0 c h p) = bind0E (view c) h p ∧ Clean (bind0 c h p) ∧ (bind0 c h p).elems = c.elems := by
  have m0 := bind_mem c hk 0 (Or.inl rfl)
  have m12 := bind_mem c hk 12 (Or.inr (by omega))
  have m13 := bind_mem c hk 13 (Or.inr (by omega))
  have m14 := bind_mem c hk 14 (Or.inr (by omega))
  have m15 := bind_mem c hk 15 (Or.inr (by omega))
  let c0 := c.put 0 (.u64 (p.startTime / 1))
  let c1 := c0.put 12 (.u64 p.creation)
  let c2 := c1.put 13 (.u32 h.runNumber)
  let c3 := c2.put 14 (.u32 h.tfCounter)
  have n0 : 12 ∉ c0.ups.map Prod.fst := not_mem_app _ _ _ _ m12 (by omega)
  have n1 : 13 ∉ c1.ups.map Prod.fst := not_mem_app _ _ _ _ (not_mem_app _ _ _ _ m13 (by omega)) (by omega)
  have n2 : 14 ∉ c2.ups.map Prod.fst :=
    not_mem_app _ _ _ _ (not_mem_app _ _ _ _ (not_mem_app _ _ _ _ m14 (by omega)) (by omega)) (by omega)
  have n3 : 15 ∉ c3.ups.map Prod.fst :=
    not_mem_app _ _ _ _ (not_mem_app _ _ _ _ (not_mem_app _ _ _ _ (not_mem_app _ _ _ _ m15 (by omega)) (by omega)) (by omega)) (by omega)
  have k0 : Clean c0 := clean_put c hc 0 _ m0 (by simp)
  have k1 : Clean c1 := clean_put c0 k0 12 _ n0 (by simp)
  have k2 : Clean c2 := clean_put c1 k1 13 _ n1 (by simp)
  have k3 : Clean c3 := clean_put c2 k2 14 _ n2 (by simp)
  refine ⟨?_, clean_put c3 k3 15 _ n3 (by simp), rfl⟩
  show view (c3.put 15 _) = _
  rw [view_put c3 15 _ n3, view_put c2 14 _ n2, view_put c1 13 _ n1, view_put c0 12 _ n0, view_put c 0 _ m0]
  rfl

theorem upd'_typed (ty : Nat → Kind) (env : Nat → CV) (ht : Typed ty env) (k : Nat) (v : CV)
    (hk : 1 ≤ k ∧ k < 12) (hv : fits (ty k) v = true) : Typed ty (upd' env k v) := by
  refine ⟨fun j h1 h2 => ?_, ?_⟩
  · by_cases hj : j = k
    · subst hj; simpa [upd'] using hv
    · simpa [upd', hj] using ht.1 j h1 h2
  · have : (0 : Nat) ≠ k := by omega
    simpa [upd', this] using ht.2

theorem bind0E_typed (ty : Nat → Kind) (env : Nat → CV) (ht : Typed ty env) (h : DataHeader) (p : DPH) :
    Typed ty (bind0E env h p) := by
  refine ⟨fun j h1 h2 => ?_, Or.inr ⟨p.startTime / 1, by simp [bind0E, upd']⟩⟩
  have : j ≠ 0 ∧ j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by omega
  simpa [bind0E, upd', this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2] using ht.1 j h1 h2

/-- The final `Just(StartTime(ref 0))` of a chain. -/
theorem eval_tail (ty : Nat → Kind) (h : DataHeader) (p : DPH) (c : Ctx) (hc : CI ty c) (left : Bool) :
    ∃ c', eval left (.node .just ST0 cfalse) (stk h p) c = .ok ((stepT h p (view c)).isSome, c') ∧
      c'.elems = c.elems ∧ Clean c' ∧ ∀ e, stepT h p (view c) = some e → view c' = e := by
  obtain ⟨hcl, hk, ht⟩ := hc
  have hg : c.get 0 = view c 0 := rfl
  rcases ht.2 with h0 | ⟨t, h0⟩
  · obtain ⟨hv, hcl', hel⟩ := view_bind0 c hcl hk h p
    refine ⟨bind0 c h p, ?_, hel, hcl', ?_⟩
    · simp [eval, evalLeaf, ST0, getDH, getDPH, stk, startLeaf, hg, h0, stepT, bind0]
    · intro e he; simp [stepT, h0] at he; rw [hv, ← he]
  · refine ⟨c, ?_, rfl, hcl, ?_⟩
    · simp [eval, evalLeaf, ST0, getDH, getDPH, stk, startLeaf, hg, h0, stepT]
      split <;> simp_all
    · intro e he; simp [stepT, h0] at he; exact he.2


/-- **Chains are variable-standard**: one atom at a time. -/
theorem eval_chainA (ty : Nat → Kind) : ∀ (as : List Atom), (∀ a ∈ as, AtomOk ty a) →
    ∀ (h : DataHeader) (p : DPH) (c : Ctx), CI ty c → ∀ left : Bool,
    ∃ c', eval left (chainA as) (stk h p) c = .ok ((semChain as h p (view c)).isSome, c') ∧
      c'.elems = c.elems ∧ Clean c' ∧ ∀ e, semChain as h p (view c) = some e → view c' = e := by
  intro as
  induction as with
  | nil => intro _ h p c hc left; exact eval_tail ty h p c hc left
  | cons a as ih =>
    intro hok h p c hc left
    have ha := hok a (by simp)
    have hrest : ∀ b ∈ as, AtomOk ty b := fun b hb => hok b (by simp [hb])
    obtain ⟨hcl, hk, ht⟩ := hc
    -- the atom: either it fails (no change) or it moves to a context c1 with CI and view = stepA
    have key : (∃ c1, eval true a.toM (stk h p) c = .ok (false, c1) ∧ c1.elems = c.elems ∧ Clean c1 ∧
                  stepA a h p (view c) = none) ∨
               (∃ c1 e, eval true a.toM (stk h p) c = .ok (true, c1) ∧ c1.elems = c.elems ∧ CI ty c1 ∧
                  stepA a h p (view c) = some e ∧ view c1 = e) := by
      cases a with
      | pure n =>
        have hp := eval_pure n ha true h p c
        cases hd : den n h p
        · exact Or.inl ⟨c, by simpa [Atom.toM, hd] using hp, rfl, hcl, by simp [stepA, hd]⟩
        · exact Or.inr ⟨c, view c, by simpa [Atom.toM, hd] using hp, rfl, ⟨hcl, hk, ht⟩, by simp [stepA, hd], rfl⟩
      | oref k =>
        obtain ⟨k1, k2, kt⟩ := ha
        have hf := ht.1 k k1 k2
        rw [kt] at hf
        have hg : c.get k = view c k := rfl
        cases hv : view c k with
        | str s =>
          cases hs : strnEq 4 h.dataOrigin s
          · exact Or.inl ⟨c, by simp [Atom.toM, eval, evalLeaf, getDH, stk, strLeaf, hg, hv, hs], rfl, hcl,
              by simp [stepA, hv, hs]⟩
          · exact Or.inr ⟨c, view c, by simp [Atom.toM, eval, evalLeaf, getDH, stk, strLeaf, hg, hv, hs], rfl,
              ⟨hcl, hk, ht⟩, by simp [stepA, hv, hs], rfl⟩
        | none =>
          have hm := not_mem_of_view_none c hcl k hv
          refine Or.inr ⟨c.put k (.str (cstr h.dataOrigin)), _, ?_, rfl, ⟨clean_put c hcl k _ hm (by simp), ?_, ?_⟩,
            by simp [stepA, hv], view_put c k _ hm⟩
          · simp [Atom.toM, eval, evalLeaf, getDH, stk, strLeaf, hg, hv]
          · intro u hu; simp only [Ctx.put, List.mem_append, List.mem_singleton] at hu
            rcases hu with hu | rfl
            · exact hk u hu
            · exact ⟨k1, k2⟩
          · rw [view_put c k _ hm]; exact upd'_typed ty _ ht k _ ⟨k1, k2⟩ (by simp [kt, fits])
        | u32 x => simp [hv, fits] at hf
        | u64 x => simp [hv, fits] at hf
      | dref k =>
        obtain ⟨k1, k2, kt⟩ := ha
        have hf := ht.1 k k1 k2
        rw [kt] at hf
        have hg : c.get k = view c k := rfl
        cases hv : view c k with
        | str s =>
          cases hs : strnEq 16 h.dataDescription s
          · exact Or.inl ⟨c, by simp [Atom.toM, eval, evalLeaf, getDH, stk, strLeaf, hg, hv, hs], rfl, hcl,
              by simp [stepA, hv, hs]⟩
          · exact Or.inr ⟨c, view c, by simp [Atom.toM, eval, evalLeaf, getDH, stk, strLeaf, hg, hv, hs], rfl,
              ⟨hcl, hk, ht⟩, by simp [stepA, hv, hs], rfl⟩
        | none =>
          have hm := not_mem_of_view_none c hcl k hv
          refine Or.inr ⟨c.put k (.str (cstr h.dataDescription)), _, ?_, rfl, ⟨clean_put c hcl k _ hm (by simp), ?_, ?_⟩,
            by simp [stepA, hv], view_put c k _ hm⟩
          · simp [Atom.toM, eval, evalLeaf, getDH, stk, strLeaf, hg, hv]
          · intro u hu; simp only [Ctx.put, List.mem_append, List.mem_singleton] at hu
            rcases hu with hu | rfl
            · exact hk u hu
            · exact ⟨k1, k2⟩
          · rw [view_put c k _ hm]; exact upd'_typed ty _ ht k _ ⟨k1, k2⟩ (by simp [kt, fits])
        | u32 x => simp [hv, fits] at hf
        | u64 x => simp [hv, fits] at hf
      | sref k =>
        obtain ⟨k1, k2, kt⟩ := ha
        have hf := ht.1 k k1 k2
        rw [kt] at hf
        have hg : c.get k = view c k := rfl
        cases hv : view c k with
        | u32 x =>
          by_cases hs : h.subSpecification = x
          · exact Or.inr ⟨c, view c, by simp [Atom.toM, eval, evalLeaf, getDH, stk, subLeaf, hg, hv, hs], rfl,
              ⟨hcl, hk, ht⟩, by simp [stepA, hv, hs], rfl⟩
          · exact Or.inl ⟨c, by simp [Atom.toM, eval, evalLeaf, getDH, stk, subLeaf, hg, hv, hs], rfl, hcl,
              by simp [stepA, hv, hs]⟩
        | none =>
          have hm := not_mem_of_view_none c hcl k hv
          refine Or.inr ⟨c.put k (.u32 h.subSpecification), _, ?_, rfl, ⟨clean_put c hcl k _ hm (by simp), ?_, ?_⟩,
            by simp [stepA, hv], view_put c k _ hm⟩
          · simp [Atom.toM, eval, evalLeaf, getDH, stk, subLeaf, hg, hv]
          · intro u hu; simp only [Ctx.put, List.mem_append, List.mem_singleton] at hu
            rcases hu with hu | rfl
            · exact hk u hu
            · exact ⟨k1, k2⟩
          · rw [view_put c k _ hm]; exact upd'_typed ty _ ht k _ ⟨k1, k2⟩ (by simp [kt, fits])
        | str s => simp [hv, fits] at hf
        | u64 x => simp [hv, fits] at hf
    rcases key with ⟨c1, he, hel, hcl1, hs⟩ | ⟨c1, e, he, hel, hci, hs, hv⟩
    · refine ⟨c1, ?_, hel, hcl1, ?_⟩
      · simp only [chainA, List.map_cons, chain]
        rw [eval_and_false _ _ _ c c1 left he]; simp [semChain, hs]
      · intro e' he'; simp [semChain, hs] at he'
    · obtain ⟨c2, he2, hel2, hcl2, hv2⟩ := ih hrest h p c1 hci false
      refine ⟨c2, ?_, by rw [hel2, hel], hcl2, ?_⟩
      · simp only [chainA, List.map_cons, chain]
        rw [eval_and_true _ _ _ c c1 left he]
        simp only [chainA] at he2
        rw [he2, hv]; simp [semChain, hs]
      · intro e' he'; simp only [semChain, hs] at he'; rw [hv] at hv2; exact hv2 e' he'

/-! ### The instances -/

theorem semChain_typed (ty : Nat → Kind) : ∀ (as : List Atom), (∀ a ∈ as, AtomOk ty a) →
    ∀ h p env e, Typed ty env → semChain as h p env = some e → Typed ty e := by
  intro as
  induction as with
  | nil =>
    intro _ h p env e ht he
    simp only [semChain, stepT] at he
    split at he
    · split at he
      · simp at he; rw [← he]; exact ht
      · cases he
    · simp at he; rw [← he]; exact bind0E_typed ty env ht h p
  | cons a as ih =>
    intro hok h p env e ht he
    have ha := hok a (by simp)
    simp only [semChain] at he
    split at he
    · cases he
    · rename_i e1 h1
      refine ih (fun b hb => hok b (by simp [hb])) h p e1 e ?_ he
      cases a with
      | pure n => simp only [stepA] at h1; split at h1 <;> simp_all
      | oref k =>
        simp only [stepA] at h1
        split at h1
        · split at h1 <;> simp_all
        · simp at h1; rw [← h1]; exact upd'_typed ty env ht k _ ⟨ha.1, ha.2.1⟩ (by simp [ha.2.2, fits])
      | dref k =>
        simp only [stepA] at h1
        split at h1
        · split at h1 <;> simp_all
        · simp at h1; rw [← h1]; exact upd'_typed ty env ht k _ ⟨ha.1, ha.2.1⟩ (by simp [ha.2.2, fits])
      | sref k =>
        simp only [stepA] at h1
        split at h1
        · split at h1 <;> simp_all
        · simp at h1; rw [← h1]; exact upd'_typed ty env ht k _ ⟨ha.1, ha.2.1⟩ (by simp [ha.2.2, fits])

theorem stepT_time (h : DataHeader) (p : DPH) (env e : Nat → CV) (he : stepT h p env = some e) :
    e 0 = .u64 p.startTime := by
  simp only [stepT] at he
  split at he
  · rename_i x hx
    split at he
    · rename_i hb; simp at he hb; rw [← he, hx, ← hb]
    · cases he
  · simp at he; rw [← he]; simp [bind0E, upd']

theorem semChain_time : ∀ (as : List Atom) h p env e, semChain as h p env = some e → e 0 = .u64 p.startTime := by
  intro as
  induction as with
  | nil => intro h p env e he; exact stepT_time h p env e he
  | cons a as ih =>
    intro h p env e he
    simp only [semChain] at he
    split at he
    · cases he
    · exact ih h p _ e he

/-- **Chains are variable-standard** (the query builder's trees, `dataDescriptorMatcherFrom`
of every kind). -/
theorem vstd_chain (ty : Nat → Kind) (as : List Atom) (hok : ∀ a ∈ as, AtomOk ty a) :
    VStd ty (chainA as) (semChain as) where
  run h p c hu ht := by
    have hci : CI ty c := ⟨⟨by simp [hu], by simp [hu]⟩, by simp [hu], by rw [view_nil c hu]; exact ht⟩
    obtain ⟨c', he, hel, hcl, hv⟩ := eval_chainA ty as hok h p c hci true
    rw [view_nil c hu] at he hv
    exact ⟨c', he, hel, hcl.1, hv⟩
  typed := semChain_typed ty as hok
  time := semChain_time as

/-- The semantics of `And(StartTime(ref 0), body)`, `body` pure. -/
def semTF (body : M) : Sem := fun h p env =>
  match stepT h p env with
  | none => none
  | some e => if den body h p then some e else none

/-- `And(StartTime(ref 0), body)` is variable-standard (the relayer's `fromConcreteMatcher`). -/
theorem vstd_timeFirst (ty : Nat → Kind) (body : M) (hb : pureM body = true) :
    VStd ty (.node .and ST0 body) (semTF body) where
  run h p c hu ht := by
    have hk : ∀ u ∈ c.ups, 1 ≤ u.1 ∧ u.1 < 12 := by simp [hu]
    have hcl : Clean c := ⟨by simp [hu], by simp [hu]⟩
    have hg : c.get 0 = c.elems 0 := by simp [Ctx.get, hu]
    have hbody : ∀ l c', eval l body (stk h p) c' = .ok (den body h p, c') := fun l c' => eval_pure body hb l h p c'
    rcases ht.2 with h0 | ⟨t, h0⟩
    · obtain ⟨hv, hcl', hel⟩ := view_bind0 c hcl hk h p
      refine ⟨bind0 c h p, ?_, hel, hcl'.1, ?_⟩
      · have : eval true ST0 (stk h p) c = .ok (true, bind0 c h p) := by
          simp [eval, evalLeaf, ST0, getDH, getDPH, stk, startLeaf, hg, h0, bind0]
        rw [eval_and_true _ _ _ c _ true this, hbody]
        simp [semTF, stepT, h0]
        cases den body h p <;> simp
      · intro e he
        simp [semTF, stepT, h0] at he
        rw [hv, view_nil c hu, ← he.2]
    · by_cases ht' : p.startTime = t
      · subst ht'
        have : eval true ST0 (stk h p) c = .ok (true, c) := by
          simp [eval, evalLeaf, ST0, getDH, getDPH, stk, startLeaf, hg, h0]
        refine ⟨c, ?_, rfl, by simp [hu], ?_⟩
        · rw [eval_and_true _ _ _ c _ true this, hbody]
          simp [semTF, stepT, h0]
          cases den body h p <;> simp
        · intro e he
          simp [semTF, stepT, h0] at he
          rw [view_nil c hu]; exact he.2
      · have : eval true ST0 (stk h p) c = .ok (false, c) := by
          simp [eval, evalLeaf, ST0, getDH, getDPH, stk, startLeaf, hg, h0]; omega
        refine ⟨c, ?_, rfl, by simp [hu], ?_⟩
        · rw [eval_and_false _ _ _ c _ true this]
          have : (p.startTime == t) = false := by simp [ht']
          simp [semTF, stepT, h0, this]
        · intro e he
          have : (p.startTime == t) = false := by simp [ht']
          simp [semTF, stepT, h0, this] at he
  typed h p env e ht he := by
    simp only [semTF] at he
    split at he
    · cases he
    · rename_i e1 h1
      split at he
      · simp at he; rw [← he]
        simp only [stepT] at h1
        split at h1
        · split at h1 <;> simp_all
        · simp at h1; rw [← h1]; exact bind0E_typed ty env ht h p
      · cases he
  time h p env e he := by
    simp only [semTF] at he
    split at he
    · cases he
    · rename_i e1 h1
      split at he
      · simp at he; rw [← he]; exact stepT_time h p env e1 h1
      · cases he

theorem vstd_fromConcrete (ty : Nat → Kind) (c : CDM) :
    VStd ty (fromConcrete c) (semTF (.node .and (lo (cstr c.origin)) (.node .and (ld (cstr c.description))
      (.node .just (ls c.subSpec) cfalse)))) :=
  vstd_timeFirst ty _ (by simp [pureM, pureL, lo, ld, ls, cfalse])

/-- The type of the variables of `dataDescriptorMatcherFrom(DataOrigin)` (description in 1,
subspec in 2). -/
def tyO : Nat → Kind := fun k => if k = 2 then .u32 else .str

def originAtoms (o : List Char) : List Atom := [.pure (lo (cstr o)), .dref 1, .sref 2]

theorem ddmOrigin_chain (o : List Char) : ddmOrigin o = chainA (originAtoms o) := rfl

theorem vstd_ddmOrigin (o : List Char) : VStd tyO (ddmOrigin o) (semChain (originAtoms o)) := by
  rw [ddmOrigin_chain]
  apply vstd_chain
  intro a ha
  simp only [originAtoms, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp [AtomOk, tyO, pureM, pureL, lo]

theorem ddmConcrete_chain (c : CDM) :
    ddmConcrete c = chainA [.pure (lo (cstr c.origin)), .pure (ld (cstr c.description)), .pure (ls c.subSpec)] := rfl

theorem ddmType_chain (t : CDTM) : ddmType t = chainA [.pure (lo (cstr t.origin)), .pure (ld (cstr t.description))] := rfl

/-! ## The relayer's choice with variables -/

/-- The first route (from `ri`) that matches on the bindings `env`, and the bindings it leaves. -/
def firstS : List (M × Sem) → DataHeader → DPH → (Nat → CV) → Nat → Option (Nat × (Nat → CV))
  | [], _, _, _, _ => none
  | x :: L, h, p, env, ri => match x.2 h p env with
    | some e => some (ri, e)
    | none => firstS L h p env (ri + 1)

/-- The first slot (valid if `want`, else invalid) on whose committed bindings some route
matches, with that route. -/
def scanV (L : List (M × Sem)) (h : DataHeader) (p : DPH) (want : Bool) : Nat → List Ctx → Option (Nat × Nat)
  | _, [] => none
  | k, c :: cs =>
    if (vld c).isSome = want then
      match firstS L h p c.elems 0 with
      | some (i, _) => some (k, i)
      | none => scanV L h p want (k + 1) cs
    else scanV L h p want (k + 1) cs

/-- **The model's choice with variables**: per slot, the first route consistent with that
slot's bindings; valid slots first, then invalid ones, then the pristine context. -/
def relayV (L : List (M × Sem)) (cs : List Ctx) (h : DataHeader) (p : DPH) : RelayRes :=
  match scanV L h p true 0 cs with
  | some (k, i) => .slot k i p.startTime false
  | none => match scanV L h p false 0 cs with
    | some (k, i) => .slot k i p.startTime true
    | none => match firstS L h p Ctx.reset.elems 0 with
      | none => .invalid
      | some (i, _) => .lru i p.startTime

/-- Slot contexts as the relayer keeps them: committed, well typed. -/
def SlotT (ty : Nat → Kind) (c : Ctx) : Prop := c.ups = [] ∧ Typed ty c.elems

theorem ctx_ext (a b : Ctx) (he : a.elems = b.elems) (hu : a.ups = b.ups) : a = b := by
  cases a; cases b; simp_all

theorem firstS_mem (L : List (M × Sem)) (h : DataHeader) (p : DPH) (env : Nat → CV) (ri i : Nat) (e : Nat → CV) :
    firstS L h p env ri = some (i, e) → ∃ x ∈ L, x.2 h p env = some e := by
  induction L generalizing ri with
  | nil => simp [firstS]
  | cons x L ih =>
    simp only [firstS]
    split
    · rename_i e' hx; intro he; simp at he; exact ⟨x, by simp, by rw [hx, he.2]⟩
    · intro he; obtain ⟨y, hy, hye⟩ := ih (ri + 1) he; exact ⟨y, by simp [hy], hye⟩

theorem mtc_vstd (ty : Nat → Kind) (L : List (M × Sem)) (hL : ∀ x ∈ L, VStd ty x.1 x.2)
    (h : DataHeader) (p : DPH) (c : Ctx) (hc : SlotT ty c) (ri : Nat) :
    ∃ c'', mtc (L.map Prod.fst) ri (stk h p) c = .ok ((firstS L h p c.elems ri).map Prod.fst, c'') ∧
      c''.ups = [] ∧ (∀ i e, firstS L h p c.elems ri = some (i, e) → c''.elems = e) ∧
      (firstS L h p c.elems ri = none → c'' = c) := by
  induction L generalizing ri with
  | nil => exact ⟨c, rfl, hc.1, by simp [firstS], fun _ => rfl⟩
  | cons x L ih =>
    obtain ⟨c', he, hel, hnd, hv⟩ := (hL x (by simp)).run h p c hc.1 hc.2
    have ih' := ih (fun y hy => hL y (by simp [hy])) (ri + 1)
    cases hs : x.2 h p c.elems with
    | some e =>
      refine ⟨c'.commit, ?_, rfl, ?_, by simp [firstS, hs]⟩
      · simp only [List.map_cons, mtc, mmatch, he, hs]; simp [firstS, hs]
      · intro i e' hf
        simp [firstS, hs] at hf
        rw [commit_view c' hnd, hv e hs, ← hf.2]
    | none =>
      obtain ⟨c2, he2, hu2, hs2, hn2⟩ := ih'
      refine ⟨c2, ?_, hu2, ?_, ?_⟩
      · simp only [List.map_cons, mtc, mmatch, he, hs, Option.isSome_none]
        rw [discard_eq c c' hc.1 hel]
        simpa [firstS, hs] using he2
      · intro i e' hf; exact hs2 i e' (by simpa [firstS, hs] using hf)
      · intro hf; exact hn2 (by simpa [firstS, hs] using hf)

theorem vld_elems (c : Ctx) (hu : c.ups = []) (t : Nat) (h0 : c.elems 0 = .u64 t) : vld c = some t := by
  rw [vld_of c hu, h0]

theorem pass_vstd (ty : Nat → Kind) (L : List (M × Sem)) (hL : ∀ x ∈ L, VStd ty x.1 x.2)
    (h : DataHeader) (p : DPH) (w : Bool) (k : Nat) (cs : List Ctx) (hcs : ∀ c ∈ cs, SlotT ty c) :
    (pass (L.map Prod.fst) (stk h p) w k cs).map (Option.map fun x => (x.1, x.2.1, x.2.2.1)) =
      .ok ((scanV L h p w k cs).map fun ki => (ki.1, ki.2, p.startTime)) := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcs c (by simp)
    have ih' := ih (k + 1) (fun c' hc' => hcs c' (by simp [hc']))
    simp only [pass, scanV]
    split
    · obtain ⟨c'', he, hu, hs, -⟩ := mtc_vstd ty L hL h p c hc 0
      cases hf : firstS L h p c.elems 0 with
      | some ie =>
        obtain ⟨i, e⟩ := ie
        obtain ⟨x, hx, hxe⟩ := firstS_mem L h p c.elems 0 i e hf
        have h0 : c''.elems 0 = .u64 p.startTime := by
          rw [hs i e hf]; exact (hL x hx).time h p _ e hxe
        rw [he, hf]
        simp [vld_elems c'' hu _ h0, Except.map]
      | none => rw [he, hf]; exact ih'
    · exact ih'

/-- **`relay_std` with variables.**  With variable-standard routes and slot contexts that
are committed and well typed, `DataRelayer::relay` on `Stack{dh, dph}` is `relayV`: the
first valid slot on whose bindings some route matches (that slot's timeslice is then
`startTime`), with the first such route *for that slot*; else the first invalid slot on
whose bindings some route matches; else the pristine context decides between
`replaceLRUWith` and Invalid.  No "Could not determine the timeslice" case is left. -/
theorem relay_var (ty : Nat → Kind) (L : List (M × Sem)) (hL : ∀ x ∈ L, VStd ty x.1 x.2)
    (h : DataHeader) (p : DPH) (cs : List Ctx) (hcs : ∀ c ∈ cs, SlotT ty c) :
    relaySlots (L.map Prod.fst) cs (stk h p) = .ok (relayV L cs h p) := by
  have h1 := pass_vstd ty L hL h p true 0 cs hcs
  have h2 := pass_vstd ty L hL h p false 0 cs hcs
  obtain ⟨c0, he0, hu0, hs0, -⟩ := mtc_vstd ty L hL h p Ctx.reset ⟨rfl, typed_reset ty⟩ 0
  unfold relaySlots relayV
  cases hp1 : pass (L.map Prod.fst) (stk h p) true 0 cs with
  | error e => rw [hp1] at h1; cases h1
  | ok r1 =>
    rw [hp1] at h1
    simp only [Except.map, Except.ok.injEq] at h1
    cases r1 with
    | some x =>
      obtain ⟨k, i, t, c⟩ := x
      cases hk : scanV L h p true 0 cs with
      | none => simp [hk] at h1
      | some ki => simp [hk] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1; rfl
    | none =>
      have hk1 : scanV L h p true 0 cs = none := by
        cases hq : scanV L h p true 0 cs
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
          obtain ⟨k, i, t, c⟩ := y
          cases hk : scanV L h p false 0 cs with
          | none => simp [hk] at h2
          | some ki => simp [hk] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2; rfl
        | none =>
          have hk2 : scanV L h p false 0 cs = none := by
            cases hq : scanV L h p false 0 cs
            · rfl
            · simp [hq] at h2
          simp only [hk2, he0]
          cases hf : firstS L h p Ctx.reset.elems 0 with
          | none => rfl
          | some ie =>
            obtain ⟨i, e⟩ := ie
            obtain ⟨x, hx, hxe⟩ := firstS_mem L h p _ 0 i e hf
            have h0 : c0.elems 0 = .u64 p.startTime := by
              rw [hs0 i e hf]; exact (hL x hx).time h p _ e hxe
            simp [vld_elems c0 hu0 _ h0]

/-- **No leak, and only the chosen slot changes**: with variable-standard routes and slot
contexts as above, one pass of the stateful relayer returns its choice and the contexts
with only the chosen slot replaced, by a committed, well-typed context. -/
theorem passC_vstd (ty : Nat → Kind) (L : List (M × Sem)) (hL : ∀ x ∈ L, VStd ty x.1 x.2)
    (h : DataHeader) (p : DPH) (w : Bool) (k : Nat) (cs : List Ctx) (hcs : ∀ c ∈ cs, SlotT ty c) :
    ∃ cs', passC (L.map Prod.fst) (stk h p) w k cs =
        .ok ((scanV L h p w k cs).map (fun ki => (ki.1, ki.2, p.startTime)), cs') ∧
      cs'.length = cs.length ∧ (∀ c ∈ cs', SlotT ty c) ∧
      ∀ j, (∀ i, scanV L h p w k cs ≠ some (j + k, i)) → cs'[j]? = cs[j]? := by
  induction cs generalizing k with
  | nil => exact ⟨[], rfl, rfl, by simp, fun _ _ => rfl⟩
  | cons c cs ih =>
    have hc := hcs c (by simp)
    obtain ⟨cs1, he1, hl1, hs1, hf1⟩ := ih (k + 1) (fun c' hc' => hcs c' (by simp [hc']))
    have rest : ∀ c', SlotT ty c' → c' = c → ∃ cs', (passC (L.map Prod.fst) (stk h p) w (k + 1) cs).map
        (fun r => (r.1, c' :: r.2)) = .ok ((scanV L h p w (k + 1) cs).map (fun ki => (ki.1, ki.2, p.startTime)), cs') ∧
        cs'.length = (c :: cs).length ∧ (∀ c ∈ cs', SlotT ty c) ∧
        ∀ j, (∀ i, scanV L h p w (k + 1) cs ≠ some (j + k, i)) → cs'[j]? = (c :: cs)[j]? := by
      intro c' hc' hcc
      subst hcc
      refine ⟨c' :: cs1, by rw [he1]; rfl, by simp [hl1], ?_, ?_⟩
      · intro x hx; simp at hx; rcases hx with rfl | hx
        · exact hc'
        · exact hs1 x hx
      · intro j hj
        cases j with
        | zero => rfl
        | succ j =>
          simp only [List.getElem?_cons_succ]
          exact hf1 j (fun i hi => hj i (by rw [hi]; congr 2; omega))
    simp only [passC, scanV]
    split
    · obtain ⟨c'', he, hu, hs, hn⟩ := mtc_vstd ty L hL h p c hc 0
      cases hf : firstS L h p c.elems 0 with
      | some ie =>
        obtain ⟨i, e⟩ := ie
        obtain ⟨x, hx, hxe⟩ := firstS_mem L h p c.elems 0 i e hf
        have h0 : c''.elems 0 = .u64 p.startTime := by
          rw [hs i e hf]; exact (hL x hx).time h p _ e hxe
        refine ⟨c'' :: cs, ?_, by simp, ?_, ?_⟩
        · rw [he, hf]; simp [vld_elems c'' hu _ h0]
        · intro y hy; simp at hy; rcases hy with rfl | hy
          · exact ⟨hu, by rw [hs i e hf]; exact (hL x hx).typed h p _ e hc.2 hxe⟩
          · exact hcs y (by simp [hy])
        · intro j hj
          cases j with
          | zero => exfalso; exact hj i (by simp_all)
          | succ j => rfl
      | none =>
        rw [he, hf]
        simp only [Option.map_none]
        exact rest c'' ⟨hu, by rw [hn hf]; exact hc.2⟩ (hn hf)
    · exact rest c hc rfl

/-! ### Shared variables -/

theorem stepA_keep (ty : Nat → Kind) (a : Atom) (ha : AtomOk ty a) (h : DataHeader) (p : DPH) (k : Nat) (d : List Char)
    (hk : ty k = .str) (env e : Nat → CV) (he : env k = .str d) (hs : stepA a h p env = some e) : e k = .str d := by
  cases a with
  | pure n => simp only [stepA] at hs; split at hs <;> simp_all
  | oref k' =>
    simp only [stepA] at hs
    split at hs
    · split at hs <;> simp_all
    · rename_i hne
      simp at hs; rw [← hs]
      by_cases hkk : k = k'
      · subst hkk; exact absurd he (hne d)
      · simp [upd', hkk, he]
  | dref k' =>
    simp only [stepA] at hs
    split at hs
    · split at hs <;> simp_all
    · rename_i hne
      simp at hs; rw [← hs]
      by_cases hkk : k = k'
      · subst hkk; exact absurd he (hne d)
      · simp [upd', hkk, he]
  | sref k' =>
    have hkk : k ≠ k' := by intro e; subst e; simp [AtomOk] at ha; rw [ha.2.2] at hk; cases hk
    simp only [stepA] at hs
    split at hs
    · split at hs <;> simp_all
    · simp at hs; rw [← hs]; simp [upd', hkk, he]

/-- **A variable bound by one input constrains the other inputs of the slot**: if the
slot's bindings hold description `d` in variable `k`, a chain with `Description(ref k)`
matches only headers whose description is `d`. -/
theorem semChain_bound (ty : Nat → Kind) (k : Nat) (d : List Char) (hk : ty k = .str) :
    ∀ (as : List Atom), (∀ a ∈ as, AtomOk ty a) → Atom.dref k ∈ as →
    ∀ h p (env e : Nat → CV), env k = .str d → semChain as h p env = some e →
      strnEq 16 h.dataDescription d = true := by
  intro as
  induction as with
  | nil => intro _ hm; simp at hm
  | cons a as ih =>
    intro hok hm h p env e he hs
    simp only [semChain] at hs
    split at hs
    · cases hs
    · rename_i e1 h1
      rcases List.mem_cons.1 hm with rfl | hm'
      · simp only [stepA, he] at h1
        split at h1
        · assumption
        · cases h1
      · exact ih (fun b hb => hok b (by simp [hb])) hm' h p e1 e
          (stepA_keep ty a (hok a (by simp)) h p k d hk env e1 he h1) hs

/-- **The stateful relayer = `relayV`, and it keeps the slot contexts committed and well
typed** (so `relay_var` holds at every relay of a sequence; `markAsInvalid` = `reset` is
well typed too). -/
theorem relayC_vstd (ty : Nat → Kind) (L : List (M × Sem)) (hL : ∀ x ∈ L, VStd ty x.1 x.2)
    (h : DataHeader) (p : DPH) (cs : List Ctx) (hcs : ∀ c ∈ cs, SlotT ty c) :
    ∃ cs', relayC (L.map Prod.fst) cs (stk h p) = .ok (relayV L cs h p, cs') ∧
      cs'.length = cs.length ∧ ∀ c ∈ cs', SlotT ty c := by
  obtain ⟨cs1, he1, hl1, hs1, hf1⟩ := passC_vstd ty L hL h p true 0 cs hcs
  unfold relayC relayV
  rw [he1]
  cases hk1 : scanV L h p true 0 cs with
  | some ki => exact ⟨cs1, rfl, hl1, hs1⟩
  | none =>
    have hcs1 : cs1 = cs := List.ext_getElem? (fun j => hf1 j (by simp [hk1]))
    subst hcs1
    obtain ⟨cs2, he2, hl2, hs2, -⟩ := passC_vstd ty L hL h p false 0 cs1 hcs
    simp only [Option.map_none]
    rw [he2]
    cases hk2 : scanV L h p false 0 cs1 with
    | some ki => exact ⟨cs2, rfl, hl2, hs2⟩
    | none =>
      obtain ⟨c0, he0, hu0, hs0, -⟩ := mtc_vstd ty L hL h p Ctx.reset ⟨rfl, typed_reset ty⟩ 0
      simp only [Option.map_none, he0]
      cases hf : firstS L h p Ctx.reset.elems 0 with
      | none => exact ⟨cs2, rfl, hl2, hs2⟩
      | some ie =>
        obtain ⟨i, e⟩ := ie
        obtain ⟨x, hx, hxe⟩ := firstS_mem L h p _ 0 i e hf
        have h0 : c0.elems 0 = .u64 p.startTime := by
          rw [hs0 i e hf]; exact (hL x hx).time h p _ e hxe
        exact ⟨cs2, by simp [vld_elems c0 hu0 _ h0], hl2, hs2⟩

/-! ## Traces -/

/-- Relays one stack after the other, with the slot contexts as state. -/
def runC (ms : List M) : List Ctx → List Stack → List (Option RelayRes)
  | _, [] => []
  | cs, s :: ss => match relayC ms cs s with
    | .error _ => [none]
    | .ok (r, cs') => some r :: runC ms cs' ss

def reset3 : List Ctx := [Ctx.reset, Ctx.reset, Ctx.reset]

def oTS1 : List Char := mkDesc 4 "TS1".toList
def oTS2 : List Char := mkDesc 4 "TS2".toList

/-- o2DummyPopulatorWorkflow.cxx:69: `D`'s inputs `a: TS1`, `b: TS2` (`InputSpec(binding,
DataOrigin)`), both binding description → 1, subspec → 2. -/
def populator : List M := [ddmOrigin oTS1, ddmOrigin oTS2]

/-- **V1**: `A` sends `TS1/A1/i` and `TS2/A2/i` in the same timeslice (5): `TS1/A1/0` opens
slot 0, `TS2/A2/0` does not join it (variable 1 holds `A1`) and opens slot 1 *with the same
timeslice*, `TS1/A1/1` opens slot 2 (variable 2 holds 0); then no slot is left (LRU,
backpressure with `Wait`).  `a` and `b` of one timeslice never meet in a slot. -/
theorem populator_split :
    runC populator reset3
      [stk (hdr "A1" "TS1" 0) ⟨5, 0, 0, false⟩, stk (hdr "A2" "TS2" 0) ⟨5, 0, 0, false⟩,
       stk (hdr "A1" "TS1" 1) ⟨5, 0, 0, false⟩, stk (hdr "A2" "TS2" 1) ⟨5, 0, 0, false⟩] =
      [some (.slot 0 0 5 true), some (.slot 1 1 5 true), some (.slot 2 0 5 true), some (.lru 1 5)] := by
  decide

/-- **V1, in general**: on a slot whose variable 1 holds `A1` (it holds `a`'s data), input
`b` (`TS2`, description → variable 1) matches only `TS2` data with description `A1`; `A`
sends only `TS2/A2`, so `b` never joins. -/
theorem populator_never_joins (h : DataHeader) (p : DPH) (env e : Nat → CV)
    (h1 : env 1 = .str (cstr (mkDesc 16 "A1".toList))) (hd : h.dataDescription = mkDesc 16 "A2".toList) :
    semChain (originAtoms oTS2) h p env ≠ some e := by
  intro hs
  have := semChain_bound tyO 1 _ rfl (originAtoms oTS2)
    (by intro a ha; simp only [originAtoms, List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp [AtomOk, tyO, pureM, pureL, lo])
    (by simp [originAtoms]) h p env e h1 hs
  rw [hd] at this
  revert this; decide

/-- The relayer's own matchers for the populator are variable-standard. -/
theorem populator_vstd : ∀ x ∈ [(ddmOrigin oTS1, semChain (originAtoms oTS1)), (ddmOrigin oTS2, semChain (originAtoms oTS2))],
    VStd tyO x.1 x.2 := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact vstd_ddmOrigin oTS1
  · exact vstd_ddmOrigin oTS2

/-- **V2 (leak)**: routes `[r1: ITS ∧ Description(ref 1) ∧ StartTime(ref 0), r0: Just(Description(ref 1))]`.
`TST/A` matches `r0` on each invalid slot without setting variable 0: the binding
`1 = A` is committed into both slots (DataRelayer.cxx:281) though the message is dropped
("Could not determine the timeslice").  Then `ITS/B` finds no slot it fits and gets LRU /
backpressure, where clean slots take it; `ITS/A` is accepted.  `reset` runs only on valid
slots (`markAsInvalid`), so the binding stays for ever. -/
def leakRoutes : List M :=
  [chainA [.pure (lo "ITS".toList), .dref 1], .node .just (.leaf (.desc (.ref 1))) cfalse]

theorem leak_commit :
    runC leakRoutes [Ctx.reset, Ctx.reset]
      [stk (hdr "A" "TST" 0) ⟨3, 0, 0, false⟩, stk (hdr "B" "ITS" 0) ⟨3, 0, 0, false⟩,
       stk (hdr "A" "ITS" 0) ⟨3, 0, 0, false⟩] =
      [some .noTimeslice, some (.lru 0 3), some (.slot 0 0 3 true)] ∧
    runC leakRoutes [Ctx.reset, Ctx.reset] [stk (hdr "B" "ITS" 0) ⟨3, 0, 0, false⟩] =
      [some (.slot 0 0 3 true)] := by
  decide

/-- The model without the state (`Routing.relaySlots`, which drops what `pass` commits
into slots it does not return) misses V2: it runs pass 2 on the slots *before* pass 1. -/
theorem leak_relaySlots_differs :
    slotOf (relaySlots leakRoutes [Ctx.reset, Ctx.reset] (stk (hdr "A" "TST" 0) ⟨3, 0, 0, false⟩)) = some .noTimeslice := by
  decide

/-- **V3 (type clash)**: one route with `Origin(ref 1)` and `SubSpec(ref 1)`.  `get`
returns the first pending update, `commit` keeps the last: every match re-binds, so
`ITS/A/2` joins the slot of `TST/A/1` (same timeslice), unlike the well-typed
`Origin(ref 1) ∧ SubSpec(ref 2)`, which opens a second slot. -/
theorem typeclash_free :
    runC [chain [.leaf (.origin (.ref 1)), .leaf (.sub (.ref 1))]] [Ctx.reset, Ctx.reset]
      [stk (hdr "A" "TST" 1) ⟨5, 0, 0, false⟩, stk (hdr "A" "ITS" 2) ⟨5, 0, 0, false⟩] =
      [some (.slot 0 0 5 true), some (.slot 0 0 5 false)] ∧
    runC [chain [.leaf (.origin (.ref 1)), .leaf (.sub (.ref 2))]] [Ctx.reset, Ctx.reset]
      [stk (hdr "A" "TST" 1) ⟨5, 0, 0, false⟩, stk (hdr "A" "ITS" 2) ⟨5, 0, 0, false⟩] =
      [some (.slot 0 0 5 true), some (.slot 1 0 5 true)] := by
  decide

/-- **V4 (aliasing 12-15)**: `SubSpec(ref 13)` is overwritten by the run number that the
`StartTime` binding puts in 13: two `TST/*/7` messages of timeslice 5 with run number 300
go to two slots. -/
theorem alias13 :
    runC [chain [lo "TST".toList, .leaf (.sub (.ref 13))]] [Ctx.reset, Ctx.reset]
      [stk { hdr "X" "TST" 7 with runNumber := 300 } ⟨5, 0, 0, false⟩,
       stk { hdr "Y" "TST" 7 with runNumber := 300 } ⟨5, 0, 0, false⟩] =
      [some (.slot 0 0 5 true), some (.slot 1 0 5 true)] := by
  decide

/-- `MAX_UPDATES_PER_QUERY` (DataDescriptorMatcher.h:76). -/
def maxUpdates : Nat := 16

def pendingAfter (m : M) (s : Stack) (c : Ctx) : Nat :=
  match mmatch m s c with
  | .ok (_, c') => c'.ups.length
  | .error _ => 0

/-- **V5 (overflow)**: three binding `StartTime(ref k)` leaves and the final
`StartTime(ref 0)` put 20 updates in one match: `put` writes `mUpdates[16..19]`, past the
`std::array` (DataDescriptorMatcher.inc:22, no bounds check).  Variable-standard chains put
at most 11 + 5 = 16. -/
theorem overflow20 :
    pendingAfter (chain [.leaf (.start (.ref 1) 1), .leaf (.start (.ref 2) 1), .leaf (.start (.ref 3) 1)])
      (stk (hdr "A" "TST" 0) ⟨5, 0, 0, false⟩) Ctx.reset = 20 ∧ maxUpdates < 20 := by
  decide

/-- **V6 (pending updates on a throw)**: in `And(Description(ref 1), Origin(ref 16))` the
left child puts `1 = A`; the right child calls `get(16)` = `mElements.at(16)`, which throws
`std::out_of_range` (DataDescriptorMatcher.cxx:36); `matchToContext` has no `discard` on
that path (DataRelayer.cxx:280-284), so the slot context keeps the pending update.  Its
next match sees it (`get` reads pending updates first): a `Description(ref 1)` chain then
rejects `B`, which the clean slot accepts. -/
def leftover : Ctx := Ctx.reset.put 1 (.str "A".toList)

theorem pending_on_throw :
    (match eval true (.leaf (.desc (.ref 1))) (stk (hdr "A" "TST" 0) ⟨5, 0, 0, false⟩) Ctx.reset with
      | .ok (b, c) => (b, c.ups.map Prod.fst)
      | .error _ => (false, [])) = (true, [1]) ∧
    mres (chainA [.dref 1]) (stk (hdr "B" "TST" 0) ⟨5, 0, 0, false⟩) leftover = false ∧
    mres (chainA [.dref 1]) (stk (hdr "B" "TST" 0) ⟨5, 0, 0, false⟩) Ctx.reset = true := by
  decide

end DPL.Data.Var
