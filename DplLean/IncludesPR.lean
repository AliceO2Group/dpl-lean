import DplLean.MatchFix

/-!
# O2 #16360: `DataSpecUtils::includes` honours negation

O2 #16360 "DPL: honour negation in DataSpecUtils::includes" (head f8c9b1d10166, on
remote/dev 282426b6b389, so on the `extractMatcherInfo` of #16343; merged unchanged as
8da2545d0085 and 3504e7a8dbca, in remote/dev ed96b9425bee; its first commit
71b64fe6b25b is MatchFix's M1, the second f8c9b1d10166 the same diff as MatchFix's M3
commit 30fa8c86808a). The change, in the tree / tree case of
`DataSpecUtils::includes(left, right)` (DataSpecUtils.cxx:784-810 at f8c9b1d10166):

```
return !leftInfo.hasError && (!leftInfo.hasOrigin || (rightInfo.hasOrigin && leftInfo.origin == rightInfo.origin)) && ...
```

`includes(A, B)` is read as "every header B matches, A matches": `DataSampling`'s
`Dispatcher::getInputSpecs` (Utilities/DataSampling/src/Dispatcher.cxx:212-243 at
73f2b83c8f62) drops a declared input that a new one includes, and does not add a new input
that a declared one includes.

**Model.** `includesV pr mL mR` is `includes` before the PR (dev 73f2b83c8f62 to
57bee18751eb, `pr = false`) and with the PR, on dev since ed96b9425bee (`pr = true`), over
`extractFix` (the walker of #16343, which both have); "dev" in the names (`includesDev`,
`dev_unsound`, `pr_le_dev`) is the code before the PR. A
`MatcherInfo` field is a value even when it is not unique, and `includes` compares those
values: the C++ defaults `gDataOriginInvalid` ("NIL"), `gDataDescriptionInvalid`
("INVALID_DESC") and subspec 0 when no literal pinned it (`dO`, `dD`, 0), the literal
when one did, and after a conflict the first literal the walk met; the model takes that
last one as a parameter (`Many`: `mL`, `mR`), and the theorems hold for every value.
`includesDev` / `includesPR` fix it to the defaults, for the traces.
"Matched" is `DataSpecUtils::match(InputSpec, ConcreteDataMatcher)` (`matchIC`: a fresh
context, start time 0), on canonical descriptors (`canon`, as `DataHeader` writes them).

**Before / after** (`dev_unsound`, `pr_fixed`): `includes("x:TST/A/!1", "y:TST/A/1")` is
true before the PR, though `TST/A/1` is not matched by `TST/A/!1`; false with the PR.
`pr_tests`: the PR's unit test "Includes" (its new negated case included) holds.

**Soundness** (`pr_sound`): with the PR, `includes(A, B)` implies that every canonical
header `B` matches, `A` matches, whenever
* `A` is concrete, or a tree whose part the walker reads (`evs`) is made of And / Just
  nodes and literal origin / description / subspec leaves, `true`, and start-time
  `ContextRef`s, with Or / Xor allowed anywhere (`PosL`: the query builder's chains, with
  or without `!`, checked on the test's queries by `queries_covered`;
  `dataDescriptorMatcherFrom(ConcreteDataMatcher)` and the type matchers, `ddm_covered`);
* when both are trees, `B` has no `ContextRef` origin / description / subspec leaf where
  the walker reads (`NoWild`);
* the literals are NUL-free (as every builder writes them).
Negation in `B` is unrestricted: Or / Xor / Not under it only make `B` match less, and
what the walker reads of `B` is still necessary for a match (`lits_of_eval`).
`pr_le_dev`: the PR only turns answers of the code before to false.

**Where the PR is still unsound or needlessly incomplete** (traces):
* `notL_unsound` (U1, latent): a left tree with an `Op::Not` (`WorkflowSerializationHelpers`
  reads `"not"`; no builder makes one) is not an error since #16343 (the walker does not
  enter a Not), so `includes(TST/A/Not(1), TST/A/1)` is still true. `PosL` excludes it.
* `wild_unsound` (U2, latent, also before the PR): a `ContextRef` subspec on the right (a JSON
  `subspecRef`, or `dataDescriptorMatcherFrom(DataOrigin / DataDescription)`) leaves
  `rightInfo.subSpec` at 0, so `includes(TST/A/0, TST/A/<ref>)` is true though the right
  one matches `TST/A/5`. With builders only: `includes("x:NIL/A/0",
  dataDescriptorMatcherFrom(DataDescription{"A"}))`, whose origin wildcard compares as
  "NIL". `NoWild` excludes it.
* `origin_incomplete` (I1, also before the PR): `InputSpec{"x", DataOrigin{"TST"}}` (description
  and subspec `ContextRef`s) does not include `TST/A/1`.
* `neg_incomplete` (I2, new): a left query with `!` includes nothing, itself included:
  `includes(TST/A/!1, TST/A/!1)` and `includes(TST/A/!1, TST/A/2)` turn false (both true,
  and right, before the PR). In `Dispatcher::getInputSpecs` two policies with the same negated
  path then declare the same input twice.
-/

namespace DPL.Data.Inc

open DPL.Data

/-! ## The model -/

/-- `gDataOriginInvalid` (DataHeader.h:564 at 73f2b83c8f62) and `gDataDescriptionInvalid` (:600): what
`MatcherInfo::origin` / `description` hold when no literal pinned them. -/
def dO : List Char := mkDesc 4 "NIL".toList
def dD : List Char := mkDesc 16 "INVALID_DESC".toList

/-- The values `MatcherInfo` holds after a conflict (the first literal the walk met). -/
structure Many where
  o : List Char := dO
  d : List Char := dD
  s : Nat := 0

/-- The value of a `MatcherInfo` field: the default, the literal, or after a conflict `m`. -/
def _root_.DPL.Data.Pin.val {α : Type} (d m : α) : Pin α → α
  | .none => d
  | .one v => v
  | .many => m

def _root_.DPL.Data.InfoFix.uniqueDesc (st : InfoFix) : Option (List Char) :=
  match st.description with
  | .one o => some o
  | _ => none

def _root_.DPL.Data.InfoFix.uniqueSub (st : InfoFix) : Option Nat :=
  match st.subSpec with
  | .one o => some o
  | _ => none

/-- The tree / tree case; `pr` adds `!leftInfo.hasError` (#16360). -/
def treeIncl (pr : Bool) (mL mR : Many) (li ri : InfoFix) : Bool :=
  (!pr || !li.hasError) &&
  (!li.hasOrigin || (ri.hasOrigin && li.origin.val dO mL.o == ri.origin.val dO mR.o)) &&
  (!li.hasDescription || (ri.hasDescription && li.description.val dD mL.d == ri.description.val dD mR.d)) &&
  (!li.hasSubSpec || (ri.hasSubSpec && li.subSpec.val 0 mL.s == ri.subSpec.val 0 mR.s))

/-- `DataSpecUtils::includes(left, right)` (DataSpecUtils.cxx:774-799 at remote/dev
73f2b83c8f62, :784-810 at f8c9b1d10166), over the `extractMatcherInfo` of #16343. -/
def includesV (pr : Bool) (mL mR : Many) (left right : InputSpec) : Bool :=
  match right.matcher with
  | .concrete rc => matchIC left rc
  | .tree rm =>
    let ri := extractFix rm
    match left.matcher with
    | .concrete lc => ri.uniqueOrigin == some lc.origin && ri.uniqueDesc == some lc.description &&
        ri.uniqueSub == some lc.subSpec
    | .tree lm => treeIncl pr mL mR (extractFix lm) ri

/-- On remote/dev 73f2b83c8f62. -/
def includesDev (l r : InputSpec) : Bool := includesV false {} {} l r
/-- With #16360 (f8c9b1d10166; on dev since 3504e7a8dbca). -/
def includesPR (l r : InputSpec) : Bool := includesV true {} {} l r

/-! ## Before and after: the case the PR fixes -/

open Query in
/-- **Dev is unsound**: `TST/A/!1` includes `TST/A/1`, which it does not match. -/
theorem dev_unsound :
    includesDev (spec0 "x:TST/A/!1") (spec0 "y:TST/A/1") = true ∧
    matchIC (spec0 "y:TST/A/1") (cdm "TST" "A" 1) = true ∧
    matchIC (spec0 "x:TST/A/!1") (cdm "TST" "A" 1) = false := by decide

open Query in
/-- **With the PR**: no longer included; the other direction was and stays false. -/
theorem pr_fixed :
    includesPR (spec0 "x:TST/A/!1") (spec0 "y:TST/A/1") = false ∧
    includesPR (spec0 "y:TST/A/1") (spec0 "x:TST/A/!1") = false ∧
    includesDev (spec0 "y:TST/A/1") (spec0 "x:TST/A/!1") = false := by decide

open Query in
/-- The PR's unit test "Includes" (unittest_DataSpecUtils.cxx:448-479 at f8c9b1d10166). -/
theorem pr_tests :
    -- wildcard and concrete
    includesPR wI1 cI1 = true ∧ includesPR wI1 cI2 = false ∧ includesPR cI1 wI1 = false ∧
    includesPR cI2 wI1 = false ∧
    -- concrete and concrete
    includesPR cI1 cI1 = true ∧ includesPR cI1 cI2 = false ∧ includesPR cI2 cI1 = false ∧
    -- wildcard and wildcard
    includesPR wI1 wI1 = true ∧ includesPR wI1 wI2 = false ∧ includesPR wI2 wI1 = false ∧
    -- queries
    includesPR (spec0 "b0:TST/FOO/0") (spec0 "b1:TST/FOO/1") = false ∧
    includesPR (spec0 "b1:TST/FOO/1") (spec0 "b0:TST/FOO/0") = false ∧
    -- the new case: a negated subspec does not include the subspec it negates
    includesPR (spec0 "x:TST/A/!1") (spec0 "y:TST/A/1") = false ∧
    includesPR (spec0 "y:TST/A/1") (spec0 "x:TST/A/!1") = false := by decide

-- `parse("b0:TST/FOO/0;b1:TST/FOO/1")` and `parse("x:TST/A/!1;y:TST/A/1")` give, one by one,
-- the specs used above.
open Query in
#guard specs (parse "b0:TST/FOO/0;b1:TST/FOO/1") == [spec0 "b0:TST/FOO/0", spec0 "b1:TST/FOO/1"] &&
  specs (parse "x:TST/A/!1;y:TST/A/1") == [spec0 "x:TST/A/!1", spec0 "y:TST/A/1"]


/-! ## Where the PR is still unsound, or needlessly incomplete -/

/-- `DataSpecUtils::dataDescriptorMatcherFrom(DataDescription)` (DataSpecUtils.cxx:549-565 at
73f2b83c8f62): the origin and the subspec are bound to variables 1 and 2. -/
def ddmDesc (d : List Char) : M :=
  .node .and (.leaf (.origin (.ref 1))) (.node .and (ld (cstr d))
    (.node .and (.leaf (.sub (.ref 2))) (.node .just ST0 cfalse)))

/-- `TST/A/Not(1)`: an `Op::Not` as `WorkflowSerializationHelpers` reads `"not"`
(WorkflowSerializationHelpers.cxx:780 at 73f2b83c8f62). -/
def notL : InputSpec := ⟨"x".toList, .tree (chain [lo "TST".toList, ld "A".toList, .node .not (ls 1) cfalse]), .timeframe, []⟩

/-- `TST/A` with the subspec bound to a variable (a JSON `subspecRef`). -/
def wildR : InputSpec := ⟨"y".toList, .tree (chain [lo "TST".toList, ld "A".toList, .leaf (.sub (.ref 2))]), .timeframe, []⟩

open Query in
/-- **U1**: a left `Not` is no error since #16343 (the walker does not enter it), so the PR
still says that `TST/A/Not(1)` includes `TST/A/1`. -/
theorem notL_unsound :
    includesPR notL (spec0 "y:TST/A/1") = true ∧
    matchIC (spec0 "y:TST/A/1") (cdm "TST" "A" 1) = true ∧ matchIC notL (cdm "TST" "A" 1) = false := by
  decide

open Query in
/-- **U2**: a right `ContextRef` subspec compares as 0: `TST/A/0` "includes" `TST/A/<any>`.
With builders only, through the origin wildcard of `dataDescriptorMatcherFrom(DataDescription)`,
which compares as "NIL". Both before the PR too. -/
theorem wild_unsound :
    includesPR (spec0 "x:TST/A/0") wildR = true ∧ includesDev (spec0 "x:TST/A/0") wildR = true ∧
    matchIC wildR (cdm "TST" "A" 5) = true ∧ matchIC (spec0 "x:TST/A/0") (cdm "TST" "A" 5) = false ∧
    includesPR (spec0 "x:NIL/A/0") ⟨"y".toList, .tree (ddmDesc (mkDesc 16 "A".toList)), .timeframe, []⟩ = true ∧
    matchIC ⟨"y".toList, .tree (ddmDesc (mkDesc 16 "A".toList)), .timeframe, []⟩ (cdm "TST" "A" 5) = true ∧
    matchIC (spec0 "x:NIL/A/0") (cdm "TST" "A" 5) = false := by
  decide

open Query in
/-- **I1**: `InputSpec{"x", DataOrigin{"TST"}}` matches `TST/A/1` (its description and subspec are variables)
but does not include `TST/A/1`: its description wildcard compares as "INVALID_DESC". Also
before the PR. -/
theorem origin_incomplete :
    matchIC ⟨"x".toList, .tree (ddmOrigin "TST".toList), .timeframe, []⟩ (cdm "TST" "A" 1) = true ∧
    includesPR ⟨"x".toList, .tree (ddmOrigin "TST".toList), .timeframe, []⟩ (spec0 "y:TST/A/1") = false := by
  decide

open Query in
/-- **I2**: with the PR a negated query includes nothing, not even itself, nor `TST/A/2`;
both were (rightly) included before the PR. -/
theorem neg_incomplete :
    includesPR (spec0 "x:TST/A/!1") (spec0 "x:TST/A/!1") = false ∧
    includesDev (spec0 "x:TST/A/!1") (spec0 "x:TST/A/!1") = true ∧
    includesPR (spec0 "x:TST/A/!1") (spec0 "y:TST/A/2") = false ∧
    includesDev (spec0 "x:TST/A/!1") (spec0 "y:TST/A/2") = true ∧
    matchIC (spec0 "x:TST/A/!1") (cdm "TST" "A" 2) = true := by
  decide


/-! ## Soundness -/

/-- What a literal origin / description / subspec leaf says of a header; other leaves say
nothing here. -/
def litOk (h : DataHeader) : Leaf → Bool
  | .origin (.lit s) => strnEq 4 h.dataOrigin s
  | .desc (.lit s) => strnEq 16 h.dataDescription s
  | .sub (.lit n) => h.subSpecification == n
  | _ => true

/-- **What the walker reads is necessary for a match**, for any tree: when the tree
matches, every literal leaf `extractMatcherInfo` reads holds (Or / Xor / Not subtrees are
not read; And needs both children, Just its left one). -/
theorem lits_of_eval (h : DataHeader) (p : DPH) : ∀ (m : M) (left : Bool) (c c' : Ctx),
    eval left m (stk h p) c = .ok (true, c') → ∀ l, InfoEv.leaf l ∈ evs m → litOk h l = true := by
  intro m
  induction m with
  | leaf l =>
    intro left c c' he l' hl
    simp only [evs, List.mem_singleton, InfoEv.leaf.injEq] at hl
    rw [hl]
    cases l with
    | origin v => cases v <;> simp_all [eval, evalLeaf, getDH, stk, strLeaf, litOk]
    | desc v => cases v <;> simp_all [eval, evalLeaf, getDH, stk, strLeaf, litOk]
    | sub v => cases v <;> simp_all [eval, evalLeaf, getDH, stk, subLeaf, litOk]
    | start v sc => simp [litOk]
    | const b => simp [litOk]
  | node op l r ihl ihr =>
    intro left c c' he l' hl
    simp only [eval] at he
    cases hlv : eval true l (stk h p) c with
    | error e => rw [hlv] at he; simp at he
    | ok r1 =>
      obtain ⟨lv, c1⟩ := r1
      rw [hlv] at he
      cases op with
      | or => simp [evs] at hl
      | xor => simp [evs] at hl
      | not => simp [evs] at hl
      | just =>
        simp only [evs, reduceCtorEq, or_self, ite_false, ite_true] at hl
        simp at he
        exact ihl true c c1 (by rw [hlv, he.1]) l' hl
      | and =>
        simp only [evs, reduceCtorEq, or_self, ite_false, List.mem_append] at hl
        cases lv with
        | false => simp at he
        | true =>
          simp only [and_false, ite_false, reduceCtorEq, false_and] at he
          cases hrv : eval false r (stk h p) c1 with
          | error e => rw [hrv] at he; simp at he
          | ok r2 =>
            obtain ⟨rv, c2⟩ := r2
            rw [hrv] at he
            simp [combine] at he
            rcases hl with hl | hl
            · exact ihl true c c1 hlv l' hl
            · exact ihr false c1 c2 (by rw [hrv, he.1]) l' hl

/-- The left trees the theorem covers: And / Just nodes over literal origin, description and
subspec leaves, `true`, and start-time `ContextRef`s; Or and Xor anywhere (then the PR
answers false); no Not. -/
def PosL : M → Bool
  | .leaf (.origin (.lit _)) => true
  | .leaf (.desc (.lit _)) => true
  | .leaf (.sub (.lit _)) => true
  | .leaf (.const b) => b
  | .leaf (.start (.ref _) _) => true
  | .leaf _ => false
  | .node .and l r => PosL l && PosL r
  | .node .just l _ => PosL l
  | .node .or _ _ => true
  | .node .xor _ _ => true
  | .node .not _ _ => false

/-- Every `uint64_t` the context holds is 0 (the probe's start time and creation). -/
def Z (c : Ctx) : Prop := ∀ k x, c.get k = .u64 x → x = 0

theorem Z_reset : Z Ctx.reset := by
  intro k x h
  simp [Ctx.reset, Ctx.get] at h

theorem Z_put {c : Ctx} (hc : Z c) (k : Nat) (v : CV) (hv : ∀ x, v = .u64 x → x = 0) :
    Z (c.put k v) := by
  intro k' x h
  unfold Ctx.get Ctx.put at h
  simp only [List.find?_append] at h
  cases hf : c.ups.find? (·.1 == k') with
  | some u =>
    rw [hf] at h
    exact hc k' x (by unfold Ctx.get; rw [hf]; exact h)
  | none =>
    rw [hf] at h
    simp only [Option.none_or] at h
    by_cases hk : k = k'
    · subst hk; simp at h; exact hv x h
    · simp [hk] at h
      exact hc k' x (by unfold Ctx.get; rw [hf]; exact h)

/-- **A `PosL` tree with its literals holding matches** (start time 0, creation 0). -/
theorem eval_pos (h : DataHeader) (p : DPH) (hp : p.startTime = 0) (hcr : p.creation = 0) :
    ∀ (m : M) (left : Bool) (c : Ctx), PosL m = true → InfoEv.orMark ∉ evs m →
      (∀ l, InfoEv.leaf l ∈ evs m → litOk h l = true) → Z c →
      ∃ c', eval left m (stk h p) c = .ok (true, c') ∧ Z c' := by
  intro m
  induction m with
  | leaf l =>
    intro left c hpos _ hlit hz
    have hl := hlit l (by simp [evs])
    cases l with
    | origin v => cases v <;> simp_all [PosL, eval, evalLeaf, getDH, stk, strLeaf, litOk]
    | desc v => cases v <;> simp_all [PosL, eval, evalLeaf, getDH, stk, strLeaf, litOk]
    | sub v => cases v <;> simp_all [PosL, eval, evalLeaf, getDH, stk, subLeaf, litOk]
    | const b => cases b <;> simp_all [PosL, eval, evalLeaf]
    | start v sc =>
      cases v with
      | lit x => simp [PosL] at hpos
      | ref k =>
        simp only [eval, evalLeaf, getDH, getDPH, stk, startLeaf]
        cases hg : c.get k with
        | u64 x =>
          have := hz k x hg
          subst this
          exact ⟨c, by simp [hp], hz⟩
        | none =>
          refine ⟨_, rfl, ?_⟩
          refine Z_put (Z_put (Z_put (Z_put (Z_put hz _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_ <;>
            intro x hx <;> simp_all
        | u32 n =>
          refine ⟨_, rfl, ?_⟩
          refine Z_put (Z_put (Z_put (Z_put (Z_put hz _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_ <;>
            intro x hx <;> simp_all
        | str s =>
          refine ⟨_, rfl, ?_⟩
          refine Z_put (Z_put (Z_put (Z_put (Z_put hz _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_) _ _ ?_ <;>
            intro x hx <;> simp_all
  | node op l r ihl ihr =>
    intro left c hpos hor hlit hz
    cases op with
    | or => simp [evs] at hor
    | xor => simp [evs] at hor
    | not => simp [PosL] at hpos
    | just =>
      simp only [evs, reduceCtorEq, or_self, ite_false, ite_true] at hor hlit
      obtain ⟨c1, h1, hz1⟩ := ihl true c hpos hor hlit hz
      exact ⟨c1, by simp [eval, h1], hz1⟩
    | and =>
      simp only [PosL, Bool.and_eq_true] at hpos
      simp only [evs, reduceCtorEq, or_self, ite_false, List.mem_append, not_or] at hor hlit
      obtain ⟨c1, h1, hz1⟩ := ihl true c hpos.1 hor.1 (fun l hl => hlit l (Or.inl hl)) hz
      obtain ⟨c2, h2, hz2⟩ := ihr false c1 hpos.2 hor.2 (fun l hl => hlit l (Or.inr hl)) hz1
      exact ⟨c2, by simp [eval, h1, h2, combine], hz2⟩


/-! ### What the info says of the leaves -/

def isO : InfoEv → Bool | .leaf (.origin _) => true | _ => false
def isD : InfoEv → Bool | .leaf (.desc _) => true | _ => false
def isS : InfoEv → Bool | .leaf (.sub _) => true | _ => false

/-- A `ContextRef` origin, description or subspec leaf. -/
def wild : InfoEv → Bool
  | .leaf (.origin (.ref _)) => true
  | .leaf (.desc (.ref _)) => true
  | .leaf (.sub (.ref _)) => true
  | _ => false

/-- No `ContextRef` origin / description / subspec where the walker reads. -/
def NoWild (m : M) : Prop := ∀ e ∈ evs m, wild e = false

theorem foldl_has (es : List InfoEv) (st : InfoFix) :
    (es.foldl stepFix st).hasOrigin = (st.hasOrigin || es.any isO) ∧
    (es.foldl stepFix st).hasDescription = (st.hasDescription || es.any isD) ∧
    (es.foldl stepFix st).hasSubSpec = (st.hasSubSpec || es.any isS) := by
  induction es generalizing st with
  | nil => simp
  | cons e es ih =>
    obtain ⟨h1, h2, h3⟩ := ih (stepFix st e)
    simp only [List.foldl_cons, h1, h2, h3, List.any_cons]
    cases e with
    | orMark => simp [stepFix, isO, isD, isS]
    | leaf l =>
      cases l with
      | origin v => cases v <;> simp [stepFix, leafFix, isO, isD, isS]
      | desc v => cases v <;> simp [stepFix, leafFix, isO, isD, isS]
      | sub v => cases v <;> simp [stepFix, leafFix, isO, isD, isS]
      | start v sc => simp [stepFix, leafFix, isO, isD, isS]
      | const b => simp [stepFix, leafFix, isO, isD, isS]

theorem has_evs (m : M) :
    (extractFix m).hasOrigin = (evs m).any isO ∧ (extractFix m).hasDescription = (evs m).any isD ∧
    (extractFix m).hasSubSpec = (evs m).any isS := by
  rw [extractFix_eq]; simpa using foldl_has (evs m) {}

theorem pins_ne_none {α : Type} [DecidableEq α] (vs : List α) (h : vs ≠ []) : pins vs ≠ .none := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs =>
    simp only [pins, List.foldl_cons, Pin.add, foldl_add_one]
    split <;> simp

theorem mem_oStrs {es : List InfoEv} {s : List Char} : s ∈ oStrs es ↔ InfoEv.leaf (.origin (.lit s)) ∈ es := by
  simp only [oStrs, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hs⟩
    rcases e with (((_ | _) | (_ | _) | (_ | _) | _ | _)) | _ <;> simp_all
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_dStrs {es : List InfoEv} {s : List Char} : s ∈ dStrs es ↔ InfoEv.leaf (.desc (.lit s)) ∈ es := by
  simp only [dStrs, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hs⟩
    rcases e with (((_ | _) | (_ | _) | (_ | _) | _ | _)) | _ <;> simp_all
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_sNums {es : List InfoEv} {n : Nat} : n ∈ sNums es ↔ InfoEv.leaf (.sub (.lit n)) ∈ es := by
  simp only [sNums, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hs⟩
    rcases e with (((_ | _) | (_ | _) | (_ | _) | _ | _)) | _ <;> simp_all
  · intro h; exact ⟨_, h, rfl⟩

/-- With no wildcard, a kind of leaf the info has is a literal one. -/
theorem lit_of_has {m : M} (hw : NoWild m) :
    ((evs m).any isO = true → oStrs (evs m) ≠ []) ∧
    ((evs m).any isD = true → dStrs (evs m) ≠ []) ∧
    ((evs m).any isS = true → sNums (evs m) ≠ []) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨e, he, hi⟩ := List.any_eq_true.mp h
    have hwe := hw e he
    cases e with
    | orMark => simp [isO] at hi
    | leaf l =>
      cases l with
      | origin v =>
        cases v with
        | lit s => exact List.ne_nil_of_mem (mem_oStrs.mpr he)
        | ref k => simp [wild] at hwe
      | _ => simp [isO] at hi
  · obtain ⟨e, he, hi⟩ := List.any_eq_true.mp h
    have hwe := hw e he
    cases e with
    | orMark => simp [isD] at hi
    | leaf l =>
      cases l with
      | desc v =>
        cases v with
        | lit s => exact List.ne_nil_of_mem (mem_dStrs.mpr he)
        | ref k => simp [wild] at hwe
      | _ => simp [isD] at hi
  · obtain ⟨e, he, hi⟩ := List.any_eq_true.mp h
    have hwe := hw e he
    cases e with
    | orMark => simp [isS] at hi
    | leaf l =>
      cases l with
      | sub v =>
        cases v with
        | lit s => exact List.ne_nil_of_mem (mem_sNums.mpr he)
        | ref k => simp [wild] at hwe
      | _ => simp [isS] at hi

/-! ### One field -/

/-- An origin / description: if the left literals pin one value, equal (as `includes`
compares) to the right one, and the right literals hold on a canonical field, so do the left
ones. A right conflict cannot hold. -/
theorem field_str (n : Nat) (hd : List Char) (SL SR : List (List Char)) (f mL mR : List Char)
    (hf : canon n f = true) (hnL : ∀ s ∈ SL, '\x00' ∉ s) (hnR : ∀ s ∈ SR, '\x00' ∉ s)
    (hR : ∀ s ∈ SR, strnEq n f s = true) (hLm : pins (SL.map (mkDesc n)) ≠ .many) (hRne : SR ≠ [])
    (hval : (pins (SL.map (mkDesc n))).val hd mL = (pins (SR.map (mkDesc n))).val hd mR) :
    ∀ s ∈ SL, strnEq n f s = true := by
  intro s hs
  have hLne : pins (SL.map (mkDesc n)) ≠ .none :=
    pins_ne_none _ (List.ne_nil_of_mem (List.mem_map.mpr ⟨s, hs, rfl⟩))
  obtain ⟨v, hv⟩ : ∃ v, pins (SL.map (mkDesc n)) = .one v := by
    cases h : pins (SL.map (mkDesc n)) with
    | none => exact absurd h hLne
    | one v => exact ⟨v, rfl⟩
    | many => exact absurd h hLm
  have hsv : mkDesc n s = v := ((pins_one _ v).mp hv).2 _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have hRnn : pins (SR.map (mkDesc n)) ≠ .none :=
    pins_ne_none _ (by simpa using hRne)
  obtain ⟨s', hs'⟩ := List.exists_mem_of_ne_nil SR hRne
  have hf' : f = mkDesc n s' := (strnEq_mkDesc n f s' hf (hnR s' hs')).mp (hR s' hs')
  rw [strnEq_mkDesc n f s hf (hnL s hs), hsv]
  cases hp : pins (SR.map (mkDesc n)) with
  | none => exact absurd hp hRnn
  | one w =>
    rw [hv, hp] at hval
    simp only [DPL.Data.Pin.val] at hval
    rw [hval, hf']
    exact ((pins_one _ w).mp hp).2 _ (List.mem_map.mpr ⟨s', hs', rfl⟩)
  | many =>
    obtain ⟨a, ha, b, hb, hab⟩ := (pins_many _).mp hp
    obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp ha
    obtain ⟨sb, hsb, rfl⟩ := List.mem_map.mp hb
    have e1 := (strnEq_mkDesc n f sa hf (hnR sa hsa)).mp (hR sa hsa)
    have e2 := (strnEq_mkDesc n f sb hf (hnR sb hsb)).mp (hR sb hsb)
    exact absurd (e1.symm.trans e2) hab

/-- The subspec. -/
theorem field_nat (SL SR : List Nat) (f mL mR : Nat) (hR : ∀ x ∈ SR, f = x) (hLm : pins SL ≠ .many)
    (hRne : SR ≠ []) (hval : (pins SL).val 0 mL = (pins SR).val 0 mR) : ∀ x ∈ SL, f = x := by
  intro x hx
  have hLne : pins SL ≠ .none := pins_ne_none _ (List.ne_nil_of_mem hx)
  obtain ⟨v, hv⟩ : ∃ v, pins SL = .one v := by
    cases h : pins SL with
    | none => exact absurd h hLne
    | one v => exact ⟨v, rfl⟩
    | many => exact absurd h hLm
  have hxv : x = v := ((pins_one _ v).mp hv).2 _ hx
  obtain ⟨x', hx'⟩ := List.exists_mem_of_ne_nil SR hRne
  cases hp : pins SR with
  | none => exact absurd hp (pins_ne_none _ hRne)
  | one w =>
    rw [hv, hp] at hval
    simp only [DPL.Data.Pin.val] at hval
    rw [hxv, hval, hR x' hx']
    exact ((pins_one _ w).mp hp).2 _ hx'
  | many =>
    obtain ⟨a, ha, b, hb, hab⟩ := (pins_many _).mp hp
    exact absurd ((hR a ha).symm.trans (hR b hb)) hab

/-! ### The theorem -/

/-- NUL-free literals where the walker reads (every builder writes them so). -/
def LitsOk (i : InputSpec) : Prop :=
  match i.matcher with
  | .concrete _ => True
  | .tree m => (∀ s ∈ oStrs (evs m), '\x00' ∉ s) ∧ (∀ s ∈ dStrs (evs m), '\x00' ∉ s)

theorem match_true {m : M} {t : CDM} (h : mres m (probeStack t) Ctx.reset = true) :
    ∃ c', eval true m (stk (probeHdr t) probeDPH) Ctx.reset = .ok (true, c') := by
  unfold mres mmatch at h
  split at h
  · rename_i b c heq; subst h; exact ⟨c, heq⟩
  · simp at h

/-- **Soundness of #16360's `includes`**: if `includes(A, B)`, every canonical header `B`
matches, `A` matches, for a left tree in `PosL` (negated subspecs and any Or / Xor
included) and, when both are trees, a right tree without `ContextRef` fields where the
walker reads (`NoWild`; any negation in it). For every value the C++ keeps after a
conflict (`mL`, `mR`). -/
theorem pr_sound (mL mR : Many) (A B : InputSpec) (t : CDM)
    (hto : canon 4 t.origin = true) (htd : canon 16 t.description = true)
    (hA : LitsOk A) (hB : LitsOk B)
    (hpos : ∀ m, A.matcher = .tree m → PosL m = true)
    (hwild : ∀ a b, A.matcher = .tree a → B.matcher = .tree b → NoWild b)
    (hinc : includesV true mL mR A B = true) (hmB : matchIC B t = true) : matchIC A t = true := by
  unfold includesV at hinc
  unfold matchIC at hmB ⊢
  cases hBm : B.matcher with
  | concrete rc =>
    rw [hBm] at hinc hmB
    have : rc = t := by simpa using hmB
    subst this
    unfold matchIC at hinc
    exact hinc
  | tree rm =>
    rw [hBm] at hinc hmB
    obtain ⟨cB, hcB⟩ := match_true hmB
    have hlitB := lits_of_eval (probeHdr t) probeDPH rm true _ _ hcB
    have hB' : (∀ s ∈ oStrs (evs rm), '\x00' ∉ s) ∧ (∀ s ∈ dStrs (evs rm), '\x00' ∉ s) := by
      unfold LitsOk at hB; rw [hBm] at hB; exact hB
    obtain ⟨hfo, hfd, hfs, hfe⟩ := extractFix_fields rm
    have hRo : ∀ s ∈ oStrs (evs rm), strnEq 4 t.origin s = true :=
      fun s hs => hlitB _ (mem_oStrs.mp hs)
    have hRd : ∀ s ∈ dStrs (evs rm), strnEq 16 t.description s = true :=
      fun s hs => hlitB _ (mem_dStrs.mp hs)
    have hRs : ∀ x ∈ sNums (evs rm), t.subSpec = x := by
      intro x hx; have := hlitB _ (mem_sNums.mp hx); simpa [litOk, probeHdr] using this
    cases hAm : A.matcher with
    | concrete lc =>
      rw [hAm] at hinc
      simp only [Bool.and_eq_true, beq_iff_eq] at hinc
      obtain ⟨⟨ho, hd⟩, hs⟩ := hinc
      have heo : (extractFix rm).origin = .one lc.origin := by
        unfold InfoFix.uniqueOrigin at ho; split at ho <;> simp_all
      have hed : (extractFix rm).description = .one lc.description := by
        unfold DPL.Data.InfoFix.uniqueDesc at hd; split at hd <;> simp_all
      have hex : (extractFix rm).subSpec = .one lc.subSpec := by
        unfold DPL.Data.InfoFix.uniqueSub at hs; split at hs <;> simp_all
      rw [hfo, pins_one] at heo
      rw [hfd, pins_one] at hed
      rw [hfs, pins_one] at hex
      obtain ⟨so, hso⟩ := List.exists_mem_of_ne_nil _ heo.1
      obtain ⟨so, hso', rfl⟩ := List.mem_map.mp hso
      obtain ⟨sd, hsd⟩ := List.exists_mem_of_ne_nil _ hed.1
      obtain ⟨sd, hsd', rfl⟩ := List.mem_map.mp hsd
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hex.1
      have e1 : t.origin = mkDesc 4 so := (strnEq_mkDesc 4 _ so hto (hB'.1 so hso')).mp (hRo so hso')
      have e2 : t.description = mkDesc 16 sd := (strnEq_mkDesc 16 _ sd htd (hB'.2 sd hsd')).mp (hRd sd hsd')
      have e3 : t.subSpec = x := hRs x hx
      have : t = ⟨mkDesc 4 so, mkDesc 16 sd, x⟩ := by cases t; simp_all
      rw [this, heo.2 _ hso, hed.2 _ hsd, hex.2 _ hx]
      simp
    | tree lm =>
      rw [hAm] at hinc
      have hA' : (∀ s ∈ oStrs (evs lm), '\x00' ∉ s) ∧ (∀ s ∈ dStrs (evs lm), '\x00' ∉ s) := by
        unfold LitsOk at hA; rw [hAm] at hA; exact hA
      have hw := hwild lm rm hAm hBm
      obtain ⟨hlo, hld, hls, hle⟩ := extractFix_fields lm
      obtain ⟨hho, hhd, hhs⟩ := has_evs lm
      obtain ⟨hro, hrd, hrs⟩ := has_evs rm
      obtain ⟨wo, wd, ws⟩ := lit_of_has hw
      simp only [treeIncl, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hinc
      obtain ⟨⟨⟨herr, co⟩, cd⟩, cs⟩ := hinc
      simp only [InfoFix.hasError, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at herr
      obtain ⟨⟨⟨hor, hom⟩, hdm⟩, hsm⟩ := herr.resolve_left (by simp)
      have hnor : InfoEv.orMark ∉ evs lm := by
        rw [hle] at hor; simpa using hor
      have hlitA : ∀ l, InfoEv.leaf l ∈ evs lm → litOk (probeHdr t) l = true := by
        intro l hl
        cases l with
        | origin v =>
          cases v with
          | ref k => rfl
          | lit s =>
            have hs := mem_oStrs.mpr hl
            have hh : (extractFix lm).hasOrigin = true := by
              rw [hho]; exact List.any_eq_true.mpr ⟨_, hl, rfl⟩
            rcases co with c0 | ⟨c1, c2⟩
            · rw [hh] at c0; exact absurd c0 (by simp)
            · rw [hlo, hfo] at c2
              rw [hlo] at hom
              exact field_str 4 dO _ _ t.origin mL.o mR.o hto hA'.1 hB'.1 hRo hom
                (wo (by rw [← hro]; exact c1)) c2 s hs
        | desc v =>
          cases v with
          | ref k => rfl
          | lit s =>
            have hs := mem_dStrs.mpr hl
            have hh : (extractFix lm).hasDescription = true := by
              rw [hhd]; exact List.any_eq_true.mpr ⟨_, hl, rfl⟩
            rcases cd with c0 | ⟨c1, c2⟩
            · rw [hh] at c0; exact absurd c0 (by simp)
            · rw [hld, hfd] at c2
              rw [hld] at hdm
              exact field_str 16 dD _ _ t.description mL.d mR.d htd hA'.2 hB'.2 hRd hdm
                (wd (by rw [← hrd]; exact c1)) c2 s hs
        | sub v =>
          cases v with
          | ref k => rfl
          | lit x =>
            have hx := mem_sNums.mpr hl
            have hh : (extractFix lm).hasSubSpec = true := by
              rw [hhs]; exact List.any_eq_true.mpr ⟨_, hl, rfl⟩
            rcases cs with c0 | ⟨c1, c2⟩
            · rw [hh] at c0; exact absurd c0 (by simp)
            · rw [hls, hfs] at c2
              rw [hls] at hsm
              have := field_nat _ _ t.subSpec mL.s mR.s hRs hsm (ws (by rw [← hrs]; exact c1)) c2 x hx
              simp [litOk, probeHdr, this]
        | start v sc => rfl
        | const b => rfl
      obtain ⟨c', hc', _⟩ := eval_pos (probeHdr t) probeDPH rfl rfl lm true Ctx.reset
        (hpos lm hAm) hnor hlitA Z_reset
      simp [mres, mmatch, probeStack, hc']


/-! ### The PR only turns answers false; what the builders make is covered -/

theorem pr_le_dev (mL mR : Many) (A B : InputSpec) (h : includesV true mL mR A B = true) :
    includesV false mL mR A B = true := by
  unfold includesV at h ⊢
  split at h <;> try exact h
  split at h <;> try exact h
  simp only [treeIncl, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨by simp, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- `dataDescriptorMatcherFrom(ConcreteDataMatcher)` and the type matcher are `PosL` and
`NoWild`. -/
theorem ddm_covered (c : CDM) (ty : CDTM) :
    PosL (ddmConcrete c) = true ∧ NoWild (ddmConcrete c) ∧ PosL (ddmType ty) = true ∧ NoWild (ddmType ty) := by
  refine ⟨rfl, ?_, rfl, ?_⟩ <;>
  · intro e he
    simp [ddmConcrete, ddmType, evs, lo, ld, ls, ST0] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl

open Query in
/-- The queries of the PR's test, negated or not, are `PosL` and `NoWild`. -/
theorem queries_covered :
    [spec0 "b0:TST/FOO/0", spec0 "b1:TST/FOO/1", spec0 "x:TST/A/!1", spec0 "y:TST/A/1"].all
      (fun i => match i.matcher with
        | .tree m => PosL m && (evs m).all (fun e => !wild e)
        | .concrete _ => true) = true := by
  decide

end DPL.Data.Inc
