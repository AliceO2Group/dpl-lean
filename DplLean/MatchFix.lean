import DplLean.QueryParse

/-!
# The fixes of the matcher findings M1, M3, M4

Source: O2 remote/dev e0117406d359 plus the session `matchfix` commits. M4 is on dev
(#16352, merged unchanged as f28ca846483c, in remote/dev 73f2b83c8f62); so are M1 and M3 (#16360,
merged unchanged as 8da2545d0085 and 3504e7a8dbca, in remote/dev ed96b9425bee).

* M4, f9949d68ea27 "DPL: throw on a missing header in the right child of a matcher" (on
  dev, DataDescriptorMatcher.cxx:245-373 at 73f2b83c8f62): in
  `DataDescriptorMatcher::match(char const*, ..)` the right child checks the DataHeader
  (and, for a `StartTimeValueMatcher`, the DataProcessingHeader) as the left child does,
  and a `StartTimeValueMatcher` checks its DataHeader on both sides: a leaf on a missing
  header throws whichever child it is (`evalFix`).
* M1, 5251c8634a69 "DPL: a matcher on the subspec does not match a data type":
  `DataSpecUtils::match(InputSpec, ConcreteDataTypeMatcher)` answers false for a tree with
  a literal subspec leaf (anywhere, negated or not), as for a `ConcreteDataMatcher`, and
  probes subspec `0xffffffff` otherwise (`matchITFix`).
* M3, 30fa8c86808a "DPL: honour negation in DataSpecUtils::includes": a left tree whose
  `extractMatcherInfo` has an error (an Or, or a Xor: the `!` of the query builder)
  includes nothing (`includesFix`, over the `extractMatcherInfo` before #16343). The same
  diff is O2 #16360 (head f8c9b1d10166, with M1 as 71b64fe6b25b; on dev), on the walker of
  #16343: `IncludesPR` models and proves it there (`pr_sound`), with what it still misses.

Results:

* `evalFix_agree`: wherever the current matcher does not dereference null, the fixed one
  gives the same result (value, context, or exception); `evalFix_no_nullDeref`: it never
  does. `right_child_fixed`: the trace of `right_child_nullDeref` throws on both sides.
* `matchITFix_exact`: for a tree with no subspec leaf the fixed type match is still the
  answer for every subspec; `matchITFix_le`: it only turns answers to false;
  `matchITFix_wrong_eq_fixed`, `matchITFix_wrong_neg_fixed`: the M1 traces answer false.
* `includesFix_le`: the fixed `includes` only turns answers to false;
  `includes_not_fixed`: the M3 trace answers false; the replays of the C++ test
  "Includes" hold unchanged.
-/

namespace DPL.Data

/-! ## M4: a leaf on a missing header throws, whichever child it is -/

/-- One leaf child, fixed: a missing DataHeader / DataProcessingHeader throws (`noHeader`)
on both sides. -/
def evalLeafFix (l : Leaf) (s : Stack) (c : Ctx) : R :=
  match l with
  | .const b => .ok (b, c)
  | .origin v => match getDH s with
    | some h => .ok (strLeaf 4 v h.dataOrigin c)
    | none => .error .noHeader
  | .desc v => match getDH s with
    | some h => .ok (strLeaf 16 v h.dataDescription c)
    | none => .error .noHeader
  | .sub v => match getDH s with
    | some h => .ok (subLeaf v h c)
    | none => .error .noHeader
  | .start v sc => match getDPH s with
    | none => .error .noHeader
    | some p => match getDH s with
      | none => .error .noHeader
      | some h => .ok (startLeaf v sc h p c)

/-- `DataDescriptorMatcher::match(char const* d, ..)`, fixed: `eval` with `evalLeafFix`. -/
def evalFix : M → Stack → Ctx → R
  | .leaf l, s, c => evalLeafFix l s c
  | .node op l r, s, c =>
    match evalFix l s c with
    | .error e => .error e
    | .ok (lv, c1) =>
      if op = .and ∧ lv = false then .ok (false, c1)
      else if op = .or ∧ lv = true then .ok (true, c1)
      else if op = .just then .ok (lv, c1)
      else if op = .not then .ok (!lv, c1)
      else match evalFix r s c1 with
        | .error e => .error e
        | .ok (rv, c2) => .ok (combine op lv rv, c2)

theorem evalLeafFix_agree (left : Bool) (l : Leaf) (s : Stack) (c : Ctx)
    (h : evalLeaf left l s c ≠ .error .nullDeref) : evalLeafFix l s c = evalLeaf left l s c := by
  cases l <;> simp only [evalLeaf, evalLeafFix] at h ⊢ <;>
    (repeat' split) <;> simp_all <;> cases left <;> simp_all

/-- **The fix changes nothing where the current matcher does not dereference null.** -/
theorem evalFix_agree (m : M) : ∀ (left : Bool) (s : Stack) (c : Ctx),
    eval left m s c ≠ .error .nullDeref → evalFix m s c = eval left m s c := by
  induction m with
  | leaf l => intro left s c h; exact evalLeafFix_agree left l s c h
  | node op l r ihl ihr =>
    intro left s c h
    simp only [eval, evalFix] at h ⊢
    cases hl : eval true l s c with
    | error e =>
      rw [hl] at h
      simp only at h
      rw [ihl true s c (by rw [hl]; exact h), hl]
    | ok v =>
      obtain ⟨lv, c1⟩ := v
      rw [hl] at h
      rw [ihl true s c (by rw [hl]; simp), hl]
      simp only at h ⊢
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · rename_i h1 h2 h3 h4
              simp only [h1, h2, h3, h4, ↓reduceIte] at h
              cases hr : eval false r s c1 with
              | error e =>
                rw [hr] at h
                rw [ihr false s c1 (by rw [hr]; exact h), hr]
              | ok v => rw [ihr false s c1 (by rw [hr]; simp), hr]

/-- **The fixed matcher never dereferences null.** -/
theorem evalFix_no_nullDeref (m : M) : ∀ (s : Stack) (c : Ctx), evalFix m s c ≠ .error .nullDeref := by
  induction m with
  | leaf l =>
    intro s c
    cases l <;> simp only [evalFix, evalLeafFix] <;> (repeat' split) <;> simp
  | node op l r ihl ihr =>
    intro s c
    simp only [evalFix]
    cases hl : evalFix l s c with
    | error e => simp only; intro he; cases he; exact ihl s c hl
    | ok v =>
      obtain ⟨lv, c1⟩ := v
      simp only
      (repeat' split) <;> (try simp) <;> (rename_i he; intro h; subst h; exact ihr s c1 he)

theorem right_child_fixed (p : DPH) :
    evalFix (.node .or (.leaf (.const false)) (lo "TST".toList)) [.dph p] Ctx.reset = .error .noHeader ∧
    evalFix (.node .or (lo "TST".toList) (.leaf (.const false))) [.dph p] Ctx.reset = .error .noHeader := by
  simp [evalFix, evalLeafFix, getDH, lo]

/-! ## M1: a tree on a literal subspec does not match a data type -/

def litSubL : Leaf → Bool
  | .sub (.lit _) => true
  | _ => false

/-- The tree has a leaf `SubSpecificationTypeValueMatcher{value}` (the walker visits both
children of every node). -/
def litSub : M → Bool
  | .leaf l => litSubL l
  | .node _ l r => litSub l || litSub r

/-- `DataSpecUtils::match(InputSpec const&, ConcreteDataTypeMatcher const&)`, fixed. -/
def matchITFix (i : InputSpec) (t : CDTM) : Bool :=
  match i.matcher with
  | .concrete _ => false
  | .tree m => !litSub m && matchIT i t

theorem matchITFix_le (i : InputSpec) (t : CDTM) (h : matchITFix i t = true) : matchIT i t = true := by
  unfold matchITFix at h
  split at h
  · simp at h
  · simp at h; exact h.2

theorem noSub_litSub (m : M) (hm : noSub m = true) : litSub m = false := by
  induction m with
  | leaf l => cases l <;> simp_all [noSub, noSubL, litSub, litSubL]
  | node _ l r ihl ihr => simp_all [noSub, litSub]

/-- For a tree without a subspec leaf the fixed type match is the answer for every subspec. -/
theorem matchITFix_exact (i : InputSpec) (m : M) (hi : i.matcher = .tree m) (hm : noSub m = true)
    (t : CDTM) (s : Nat) :
    matchITFix i t = mres m (probeStack ⟨t.origin, t.description, s⟩) Ctx.reset := by
  rw [← matchIT_exact i m hi hm t s]
  simp [matchITFix, hi, noSub_litSub m hm]

theorem matchITFix_wrong_eq_fixed :
    matchITFix ⟨"x".toList, .tree (ddmConcrete (cdm "TST" "A" 0xffffffff)), .timeframe, []⟩ (cdtm "TST" "A") = false := by
  decide

theorem matchITFix_wrong_neg_fixed :
    matchITFix ⟨"x".toList, .tree (chain [lo "TST".toList, ld "A".toList, .node .xor (ls 1) ctrue]), .timeframe, []⟩
      (cdtm "TST" "A") = false := by
  decide

-- The type matcher and the origin-only matcher still match the type.
#guard matchITFix ⟨"x".toList, .tree (ddmType (cdtm "TST" "A")), .timeframe, []⟩ (cdtm "TST" "A")
#guard matchITFix ⟨"x".toList, .tree (ddmOrigin "TST".toList), .timeframe, []⟩ (cdtm "TST" "A")

/-! ## M3: a negated left tree includes nothing -/

/-- `DataSpecUtils::includes`, fixed: two trees, `!leftInfo.hasError && ...`. -/
def includesFix (left right : InputSpec) : Bool :=
  match right.matcher, left.matcher with
  | .tree _, .tree lm => !(extractInfo lm).hasError && includes left right
  | _, _ => includes left right

theorem includesFix_le (l r : InputSpec) (h : includesFix l r = true) : includes l r = true := by
  unfold includesFix at h
  split at h
  · simp at h; exact h.2
  · exact h

open Query in
theorem includes_not_fixed :
    includesFix (spec0 "x:TST/A/!1") (spec0 "y:TST/A/1") = false ∧
    includesFix (spec0 "y:TST/A/1") (spec0 "x:TST/A/!1") = false := by decide

-- The replays of unittest_DataSpecUtils "Includes" are unchanged.
open Query in
#guard includesFix wI1 cI1 && !includesFix wI1 cI2 && !includesFix cI1 wI1 && !includesFix cI2 wI1 &&
  includesFix cI1 cI1 && !includesFix cI1 cI2 && !includesFix cI2 cI1 &&
  includesFix wI1 wI1 && !includesFix wI1 wI2 && !includesFix wI2 wI1

end DPL.Data
