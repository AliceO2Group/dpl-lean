import DplLean.DataModel

/-!
# Matching semantics: properties of `DataDescriptorMatcher::match` and DataSpecUtils

* `eval_pure`: a tree without variables (`ContextRef`) evaluates, short-circuits included,
  to its boolean denotation `den` and leaves the context alone; so the boolean-algebra
  laws hold for it (`den_xor_true` is the `!` of the query builder, `den_and_comm`,
  `den_and_assoc` the re-nesting between `fromConcreteMatcher` and `dataDescriptorMatcherFrom`).
* `Std m f`: on a slot context `m` is "fields `f` and the slot's timeslice": on a valid
  slot (variable 0 = `t`) it matches iff `startTime = t ∧ f`, touching nothing; on an
  empty slot it matches iff `f` and, committed, binds variable 0 to `startTime`.
  Proved for the relayer's `fromConcrete`, for `ddmConcrete` / `ddmType` and for every
  query-builder chain (`std_chain`).
* `strnEq_canon`: `strncmp` on canonical (zero padded) descriptors is equality, so the
  concrete matcher is field equality (`fromConcrete_fields`, `matchIC_ddmConcrete`).
* `ddmType_sub_irrel`, `noSub_sub_irrel`, `matchIT_exact`: the type matcher ignores the
  subspec; `DataSpecUtils::match(InputSpec, ConcreteDataTypeMatcher)` (probe subspec
  0xffffffff) is exact for trees without a subspec leaf, and wrong otherwise
  (`matchIT_wrong_eq`, `matchIT_wrong_neg`).
-/

namespace DPL.Data

/-! ## Canonical descriptors and strncmp -/

/-- A canonical descriptor of length `n`: after the first NUL only NULs. -/
def canon : Nat → List Char → Bool
  | 0, [] => true
  | n + 1, x :: d => if x = '\x00' then d == List.replicate n '\x00' else canon n d
  | _, _ => false

theorem strnEq_canon : ∀ (n : Nat) (a b : List Char), canon n a = true → canon n b = true →
    (strnEq n a (cstr b) = true ↔ a = b) := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb
    cases a <;> cases b <;> simp_all [canon, strnEq]
  | succ n ih =>
    intro a b ha hb
    cases a with
    | nil => simp [canon] at ha
    | cons x a =>
      cases b with
      | nil => simp [canon] at hb
      | cons y b =>
        by_cases hy : y = '\x00'
        · subst hy
          simp [canon] at hb
          subst hb
          by_cases hx : x = '\x00'
          · subst hx; simp [canon] at ha; subst ha; simp [cstr, strnEq]
          · simp [cstr, strnEq, hx]
        · have hcb : cstr (y :: b) = y :: cstr b := by simp [cstr, List.takeWhile, hy]
          rw [hcb]
          have hb' : canon n b = true := by simpa [canon, hy] using hb
          by_cases hxy : x = y
          · subst hxy
            have ha' : canon n a = true := by simpa [canon, hy] using ha
            simp [strnEq, hy, ih a b ha' hb']
          · simp [strnEq, hxy]

/-! ## Pure trees -/

def pureL : Leaf → Bool
  | .origin (.lit _) | .desc (.lit _) | .sub (.lit _) | .start (.lit _) _ | .const _ => true
  | _ => false

def pureM : M → Bool
  | .leaf l => pureL l
  | .node _ l r => pureM l && pureM r

def denL (l : Leaf) (h : DataHeader) (p : DPH) : Bool :=
  match l with
  | .origin (.lit s) => strnEq 4 h.dataOrigin s
  | .desc (.lit s) => strnEq 16 h.dataDescription s
  | .sub (.lit n) => h.subSpecification == n
  | .start (.lit x) sc => p.startTime / sc == x
  | .const b => b
  | _ => false

/-- The boolean denotation of a tree. -/
def den : M → DataHeader → DPH → Bool
  | .leaf l, h, p => denL l h p
  | .node op l r, h, p => combine op (den l h p) (den r h p)

theorem eval_pure (m : M) (hm : pureM m = true) (left : Bool) (h : DataHeader) (p : DPH) (c : Ctx) :
    eval left m (stk h p) c = .ok (den m h p, c) := by
  induction m generalizing left c with
  | leaf l =>
    cases l with
    | origin v => cases v <;> simp_all [pureM, pureL, eval, evalLeaf, getDH, stk, strLeaf, den, denL]
    | desc v => cases v <;> simp_all [pureM, pureL, eval, evalLeaf, getDH, stk, strLeaf, den, denL]
    | sub v => cases v <;> simp_all [pureM, pureL, eval, evalLeaf, getDH, stk, subLeaf, den, denL]
    | start v sc => cases v <;> simp_all [pureM, pureL, eval, evalLeaf, getDH, getDPH, stk, startLeaf, den, denL]
    | const b => simp [eval, evalLeaf, den, denL]
  | node op l r ihl ihr =>
    simp only [pureM, Bool.and_eq_true] at hm
    simp only [eval, ihl hm.1, den]
    cases op <;> cases hl : den l h p <;> simp [combine, ihr hm.2]

/-- `!` of the query builder (DataDescriptorQueryBuilder.cxx:170-172): `Xor(x, true)`. -/
theorem den_xor_true (x : M) (h : DataHeader) (p : DPH) :
    den (.node .xor x ctrue) h p = !den x h p := by
  cases hx : den x h p <;> simp [den, ctrue, denL, combine, hx]

theorem den_and_comm (a b : M) (h : DataHeader) (p : DPH) :
    den (.node .and a b) h p = den (.node .and b a) h p := by
  simp [den, combine, Bool.and_comm]

theorem den_and_assoc (a b c : M) (h : DataHeader) (p : DPH) :
    den (.node .and a (.node .and b c)) h p = den (.node .and (.node .and a b) c) h p := by
  simp [den, combine, Bool.and_assoc]

theorem den_just (a b : M) (h : DataHeader) (p : DPH) : den (.node .just a b) h p = den a h p := rfl
theorem den_not (a b : M) (h : DataHeader) (p : DPH) : den (.node .not a b) h p = !den a h p := rfl

/-- On a stack with both headers, whether a child is the left or the right one (which
only changes the error raised on a missing header) does not matter. -/
theorem eval_left_irrel (m : M) (h : DataHeader) (p : DPH) (c : Ctx) (a b : Bool) :
    eval a m (stk h p) c = eval b m (stk h p) c := by
  cases m with
  | leaf l => cases l <;> simp [eval, evalLeaf, getDH, getDPH, stk]
  | node op l r => simp [eval]

/-! ## Standard matchers: fields plus the slot's timeslice -/

/-- `m` is a standard matcher with field predicate `f` (see module doc). -/
structure Std (m : M) (f : DataHeader → DPH → Bool) : Prop where
  valid : ∀ h p (c : Ctx) t, c.ups = [] → c.elems 0 = .u64 t →
    eval true m (stk h p) c = .ok (p.startTime == t && f h p, c)
  fresh : ∀ h p (c : Ctx), c.ups = [] → (∀ x, c.elems 0 ≠ .u64 x) →
    ∃ c', eval true m (stk h p) c = .ok (f h p, c') ∧ c'.elems = c.elems ∧
      (f h p = true → c'.commit.elems 0 = .u64 p.startTime)

/-- The context a binding `StartTimeValueMatcher(ref 0)` leaves (DataDescriptorMatcher.cxx:131-139). -/
def bind0 (c : Ctx) (h : DataHeader) (p : DPH) : Ctx :=
  ((((c.put 0 (.u64 (p.startTime / 1))).put 12 (.u64 p.creation)).put 13
    (.u32 h.runNumber)).put 14 (.u32 h.tfCounter)).put 15 (.u32 h.firstTForbit)

theorem st0_fresh (h : DataHeader) (p : DPH) (c : Ctx) (hu : c.ups = []) (h0 : ∀ x, c.elems 0 ≠ .u64 x)
    (left : Bool) : evalLeaf left (.start (.ref 0) 1) (stk h p) c = .ok (true, bind0 c h p) := by
  have hg : c.get 0 = c.elems 0 := by simp [Ctx.get, hu]
  simp only [evalLeaf, getDH, getDPH, stk, startLeaf, hg, bind0]
  all_goals (split <;> (try rfl) <;> (rename_i x hx; exact absurd hx (h0 x)))

theorem bind0_elems (c : Ctx) (h : DataHeader) (p : DPH) : (bind0 c h p).elems = c.elems := rfl

theorem bind0_commit (c : Ctx) (h : DataHeader) (p : DPH) (hu : c.ups = []) :
    (bind0 c h p).commit.elems 0 = .u64 p.startTime := by
  simp [bind0, Ctx.commit, Ctx.put, hu]

theorem std_base : Std (.node .just ST0 cfalse) (fun _ _ => true) := by
  constructor
  · intro h p c t hu h0
    simp [eval, evalLeaf, ST0, getDH, getDPH, stk, startLeaf, Ctx.get, hu, h0]
  · intro h p c hu h0
    refine ⟨bind0 c h p, ?_, bind0_elems c h p, fun _ => bind0_commit c h p hu⟩
    simp only [eval, ST0]
    rw [st0_fresh h p c hu h0 true]
    simp

/-- One more pure conjunct in front: `And(n, rest)` (the query builder's
`buildMatchingTree`, DataDescriptorQueryBuilder.cxx:143-165, and `dataDescriptorMatcherFrom`). -/
theorem std_cons (n rest : M) (f : DataHeader → DPH → Bool) (hn : pureM n = true) (hr : Std rest f) :
    Std (.node .and n rest) (fun h p => den n h p && f h p) := by
  constructor
  · intro h p c t hu h0
    simp only [eval, eval_pure n hn]
    cases hd : den n h p
    · simp
    · simp [eval_left_irrel rest h p c false true, hr.valid h p c t hu h0, combine]
  · intro h p c hu h0
    cases hd : den n h p
    · exact ⟨c, by simp [eval, eval_pure n hn, hd], rfl, by simp⟩
    · obtain ⟨c', he, hel, hc⟩ := hr.fresh h p c hu h0
      refine ⟨c', ?_, hel, by simpa using hc⟩
      simp [eval, eval_pure n hn, hd, eval_left_irrel rest h p c false true, he, combine]

/-- The chain `And(n₁, And(n₂, … And(nₖ, Just(StartTime(ref 0)))))`. -/
def chain : List M → M
  | [] => .node .just ST0 cfalse
  | n :: ns => .node .and n (chain ns)

def denAll (ns : List M) (h : DataHeader) (p : DPH) : Bool := ns.all fun n => den n h p

theorem std_chain (ns : List M) (hp : ns.all pureM = true) : Std (chain ns) (denAll ns) := by
  induction ns with
  | nil =>
    have e : denAll [] = fun _ _ => true := by funext h p; rfl
    rw [e]; exact std_base
  | cons n ns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    have := std_cons n (chain ns) (denAll ns) hp.1 (ih hp.2)
    have e : denAll (n :: ns) = fun h p => den n h p && denAll ns h p := by
      funext h p; simp [denAll]
    rw [e]; exact this

/-- `And(StartTime(ref 0), body)` with a pure body: the relayer's `fromConcreteMatcher` shape. -/
theorem std_timeFirst (body : M) (hb : pureM body = true) :
    Std (.node .and ST0 body) (fun h p => den body h p) := by
  constructor
  · intro h p c t hu h0
    have hb' : ∀ l c, eval l body [.dh h, .dph p] c = .ok (den body h p, c) := by
      intro l c; exact eval_pure body hb l h p c
    by_cases ht : p.startTime = t
    · simp [eval, evalLeaf, ST0, getDH, getDPH, stk, startLeaf, Ctx.get, hu, h0, ht, hb', combine]
    · simp [eval, evalLeaf, ST0, getDH, getDPH, stk, startLeaf, Ctx.get, hu, h0, ht]
  · intro h p c hu h0
    refine ⟨bind0 c h p, ?_, bind0_elems c h p, fun _ => bind0_commit c h p hu⟩
    simp only [eval, ST0]
    rw [st0_fresh h p c hu h0 true]
    simp [eval_pure body hb, combine]

/-! ### The framework's matchers are standard -/

/-- The fields a concrete matcher looks at (`strncmp` on origin and description, subspec). -/
def fields (c : CDM) (h : DataHeader) : Bool :=
  strnEq 4 h.dataOrigin (cstr c.origin) && strnEq 16 h.dataDescription (cstr c.description) &&
  h.subSpecification == c.subSpec

def typeFields (t : CDTM) (h : DataHeader) : Bool :=
  strnEq 4 h.dataOrigin (cstr t.origin) && strnEq 16 h.dataDescription (cstr t.description)

theorem std_fromConcrete (c : CDM) : Std (fromConcrete c) (fun h _ => fields c h) := by
  have := std_timeFirst (.node .and (lo (cstr c.origin)) (.node .and (ld (cstr c.description))
    (.node .just (ls c.subSpec) cfalse))) (by simp [pureM, pureL, lo, ld, ls, cfalse])
  simpa [fromConcrete, den, denL, lo, ld, ls, ctrue, combine, fields, Bool.and_assoc] using this

theorem std_ddmConcrete (c : CDM) : Std (ddmConcrete c) (fun h _ => fields c h) := by
  have := std_chain [lo (cstr c.origin), ld (cstr c.description), ls c.subSpec]
    (by simp [pureM, pureL, lo, ld, ls])
  have e : denAll [lo (cstr c.origin), ld (cstr c.description), ls c.subSpec] = fun h _ => fields c h := by
    funext h p; simp [denAll, den, denL, lo, ld, ls, fields, Bool.and_assoc]
  rw [e] at this; exact this

theorem std_ddmType (t : CDTM) : Std (ddmType t) (fun h _ => typeFields t h) := by
  have := std_chain [lo (cstr t.origin), ld (cstr t.description)] (by simp [pureM, pureL, lo, ld])
  have e : denAll [lo (cstr t.origin), ld (cstr t.description)] = fun h _ => typeFields t h := by
    funext h p; simp [denAll, den, denL, lo, ld, typeFields]
  rw [e] at this; exact this

/-- The relayer's matcher (`fromConcreteMatcher`) and `dataDescriptorMatcherFrom` give the
same answer and the same context on every slot context the relayer uses. -/
theorem fromConcrete_eq_ddm_valid (c : CDM) (h : DataHeader) (p : DPH) (x : Ctx) (t : Nat)
    (hu : x.ups = []) (h0 : x.elems 0 = .u64 t) :
    eval true (fromConcrete c) (stk h p) x = eval true (ddmConcrete c) (stk h p) x := by
  rw [(std_fromConcrete c).valid h p x t hu h0, (std_ddmConcrete c).valid h p x t hu h0]

/-- **Concrete matcher ≡ field equality**: on canonical descriptors, the relayer's matcher
for `ConcreteDataMatcher c` matches a header on an empty slot iff origin, description and
subspec are equal to `c`'s. -/
theorem fromConcrete_fields (c : CDM) (h : DataHeader)
    (hco : canon 4 c.origin = true) (hcd : canon 16 c.description = true)
    (hho : canon 4 h.dataOrigin = true) (hhd : canon 16 h.dataDescription = true) :
    fields c h = true ↔ (h.dataOrigin = c.origin ∧ h.dataDescription = c.description ∧
      h.subSpecification = c.subSpec) := by
  simp [fields, strnEq_canon 4 _ _ hho hco, strnEq_canon 16 _ _ hhd hcd, and_assoc]

/-- `DataSpecUtils::match(InputSpec, ConcreteDataMatcher)` on the tree form of a concrete
matcher agrees with the concrete form (`==`), on canonical descriptors. -/
theorem matchIC_ddmConcrete (c t : CDM) (b : List Char) (lt : Lifetime) md
    (hco : canon 4 c.origin = true) (hcd : canon 16 c.description = true)
    (hto : canon 4 t.origin = true) (htd : canon 16 t.description = true) :
    matchIC ⟨b, .tree (ddmConcrete c), lt, md⟩ t = matchIC ⟨b, .concrete c, lt, md⟩ t := by
  obtain ⟨c', he, -, -⟩ := (std_ddmConcrete c).fresh (probeHdr t) probeDPH Ctx.reset rfl
    (by intro x h; cases h)
  simp only [matchIC, mres, mmatch, probeStack, he]
  have hf := fromConcrete_fields c (probeHdr t) hco hcd hto htd
  rw [Bool.eq_iff_iff, hf, beq_iff_eq]
  cases c; cases t
  simp only [probeHdr, CDM.mk.injEq]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a.symm, b.symm, c.symm⟩
  · rintro ⟨a, b, c⟩; exact ⟨a.symm, b.symm, c.symm⟩

/-! ## The subspec -/

def noSubL : Leaf → Bool
  | .sub _ => false
  | _ => true

def noSub : M → Bool
  | .leaf l => noSubL l
  | .node _ l r => noSub l && noSub r

/-- A tree without a subspec leaf does not look at the subspec, whatever its variables. -/
theorem noSub_sub_irrel (m : M) (hm : noSub m = true) (left : Bool) (h : DataHeader) (p : DPH) (c : Ctx) (x : Nat) :
    eval left m (stk { h with subSpecification := x } p) c = eval left m (stk h p) c := by
  induction m generalizing left c with
  | leaf l =>
    cases l <;> simp_all [noSub, noSubL, eval, evalLeaf, getDH, getDPH, stk, strLeaf, startLeaf]
  | node op l r ihl ihr =>
    simp only [noSub, Bool.and_eq_true] at hm
    simp only [eval, ihl hm.1]
    split <;> try rfl
    simp only [ihr hm.2]

/-- **The type matcher ignores the subspec.** -/
theorem ddmType_sub_irrel (t : CDTM) (h : DataHeader) (p : DPH) (c : Ctx) (x : Nat) :
    mres (ddmType t) (stk { h with subSpecification := x } p) c = mres (ddmType t) (stk h p) c := by
  simp [mres, mmatch, noSub_sub_irrel (ddmType t) (by simp [ddmType, noSub, noSubL, lo, ld, ST0, cfalse])]

/-- `DataSpecUtils::match(InputSpec, ConcreteDataTypeMatcher)` is exact for a tree with no
subspec leaf: the probe's answer is the answer for every subspec. -/
theorem matchIT_exact (i : InputSpec) (m : M) (hi : i.matcher = .tree m) (hm : noSub m = true)
    (t : CDTM) (s : Nat) :
    matchIT i t = mres m (probeStack ⟨t.origin, t.description, s⟩) Ctx.reset := by
  simp only [matchIT, hi, mres, mmatch, probeStack]
  have := noSub_sub_irrel m hm true (probeHdr ⟨t.origin, t.description, s⟩) probeDPH Ctx.reset 0xffffffff
  simp only [probeHdr] at this ⊢
  rw [this]

/-! ## Executable checks: test_DataDescriptorMatcher (TestMatcherInvariants / TestSimpleMatching) -/

def h0 : DataHeader := hdr "CLUSTERS" "TPC" 1
def h1 : DataHeader := hdr "TRACKLET" "ITS" 2
def h2 : DataHeader := hdr "TRACKLET" "TPC" 1
def h3 : DataHeader := hdr "CLUSTERS" "TPC" 0
def h4 : DataHeader := hdr "TRACKLET" "TRD" 0

/-- `matcher.match(header, context)` on a bare DataHeader (no DataProcessingHeader). -/
def mh (m : M) (h : DataHeader) : Bool := mres m [.dh h] Ctx.reset

def tm1 : M := .node .and (lo "TPC".toList) (.node .and (ld "CLUSTERS".toList) (.node .and (ls 1) ctrue))
def tmOr : M := .node .or (lo "TPC".toList) (lo "ITS".toList)
def tmJust : M := .node .just (ld "TRACKLET".toList) cfalse
def tmNotO : M := .node .not (lo "TPC".toList) cfalse
def tmNotD : M := .node .not (ld "TRACKLET".toList) cfalse
def tmNotS : M := .node .not (ls 1) cfalse

#guard [h0, h1, h2, h3, h4].map (mh tm1) == [true, false, false, false, false]
#guard [h0, h1, h2, h3, h4].map (mh tmOr) == [true, true, true, true, false]
#guard [h0, h1, h2, h3, h4].map (mh tmJust) == [false, true, true, false, true]
#guard [h0, h1, h4].map (mh tmNotO) == [false, true, true]
#guard [h0, h1, h4].map (mh tmNotD) == [true, false, false]
#guard [h0, h1, h4].map (mh tmNotS) == [false, true, true]

/-! ## Findings on the matcher and DataSpecUtils -/

/-- (a) The type probe is wrong for a tree on subspec `0xffffffff`: it claims the tree
matches the type, though subspec 0 is not matched. -/
theorem matchIT_wrong_eq :
    let i : InputSpec := ⟨"x".toList, .tree (ddmConcrete (cdm "TST" "A" 0xffffffff)), .timeframe, []⟩
    matchIT i (cdtm "TST" "A") = true ∧ matchIC i (cdm "TST" "A" 0) = false := by decide

/-- (b) ... and for a negated subspec (`TST/A/!1` from the query builder): it claims the
type, though `TST/A/1` is not matched. -/
theorem matchIT_wrong_neg :
    let i : InputSpec := ⟨"x".toList, .tree (chain [lo "TST".toList, ld "A".toList, .node .xor (ls 1) ctrue]), .timeframe, []⟩
    matchIT i (cdtm "TST" "A") = true ∧ matchIC i (cdm "TST" "A" 1) = false := by decide

/-- (c) `extractMatcherInfo` (DataSpecUtils.cxx:351) resets `hasError` to false on a second
origin, so `And(TST, ITS)` — which matches nothing — is reported as the concrete origin TST. -/
def twoOrigins : M := chain [lo "TST".toList, lo "ITS".toList]

theorem twoOrigins_info :
    asConcreteOrigin ⟨"x".toList, .tree twoOrigins, .timeframe, []⟩ = some (mkDesc 4 "TST".toList) ∧
    (extractInfo twoOrigins).hasError = false := by decide

theorem twoOrigins_never (h : DataHeader) (p : DPH) (c : Ctx) (hu : c.ups = []) :
    ∀ c', eval true twoOrigins (stk h p) c = .ok (true, c') → False := by
  intro c' he
  have hs := std_chain [lo "TST".toList, lo "ITS".toList] (by decide)
  have key : denAll [lo "TST".toList, lo "ITS".toList] h p = false := by
    simp only [denAll, List.all_cons, List.all_nil, den, denL, lo]
    generalize h.dataOrigin = o
    cases o with
    | nil => simp [strnEq]
    | cons x o => by_cases hx : x = 'T' <;> simp_all [strnEq]
  cases h0 : c.elems 0 with
  | u64 t =>
    rw [twoOrigins, hs.valid h p c t hu h0, key] at he; simp at he
  | _ =>
    obtain ⟨c'', he', -, -⟩ := hs.fresh h p c hu (by intro x hx; rw [h0] at hx; cases hx)
    rw [twoOrigins, he', key] at he; cases he

/-- (d) The right child of a node dereferences a missing DataHeader (undefined behaviour,
DataDescriptorMatcher.cxx:322-338) where the left child throws (:278-280). -/
def errOf (r : R) : Option Err := match r with | .error e => some e | .ok _ => none

theorem right_child_nullDeref (p : DPH) :
    errOf (mmatch (.node .or (.leaf (.const false)) (lo "TST".toList)) [.dph p] Ctx.reset) = some .nullDeref ∧
    errOf (mmatch (.node .or (lo "TST".toList) (.leaf (.const false))) [.dph p] Ctx.reset) = some .noHeader := by
  simp [errOf, mmatch, eval, evalLeaf, getDH, lo]

/-- (e) A non-canonical descriptor (bytes after the first NUL): `strncmp` stops at the NUL,
so the tree matcher matches where `ConcreteDataMatcher::operator==` (full bytes) does not. -/
theorem noncanonical_origin :
    let h : DataHeader := { dataDescription := mkDesc 16 "A".toList, dataOrigin := ['T', '\x00', 'X', 'Y'] }
    let c : CDM := ⟨mkDesc 4 "T".toList, mkDesc 4 "A".toList |>.take 0 |>.append (mkDesc 16 "A".toList), 0⟩
    fields c h = true ∧ (h.dataOrigin = c.origin) = False := by
  refine ⟨by decide, ?_⟩
  simp [mkDesc]

end DPL.Data
