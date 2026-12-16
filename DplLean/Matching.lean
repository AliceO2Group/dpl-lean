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
  (`matchIT_wrong_eq`, `matchIT_wrong_neg`). That is the code before #16360; on dev since
  8da2545d0085 a tree with a literal subspec leaf matches no type (`MatchFix.matchITFix`).
* `extractFix_perm`, `extractFix_hasError`, `extractFix_uniqueOrigin`: `extractMatcherInfo`
  as revised by O2 #16343 (finding (c); on dev since 0c22ed2a901e) does not depend on the order of the leaves, has an
  error iff the leaves cannot hold together, and a unique origin iff the literal origins
  pin exactly one; wildcards (`ContextRef`) never make an error.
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
origin, so `And(TST, ITS)` — which matches nothing — is reported as the concrete origin TST.
O2 #16343 revises it: see `extractFix_hasError` below. -/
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


/-! ## (c) revised: `extractMatcherInfo` of O2 #16343 (merged as 0c22ed2a901e, on dev)

`extractFix` (DataModel) reads the leaves outside any Or / Xor / Not and a mark per Or /
Xor (`evs`), in the order the walker meets them; one leaf updates the state by `stepFix`,
and any two steps commute. So the walk is the fold of `stepFix` over `evs` (`walkFix_eq`)
and the result does not depend on the order of the leaves (`extractFix_perm`,
`extractFix_chain_perm`). The fields are `Pin.add` folded over the literals
(`extractFix_fields`); with NUL-free literals (`strncpy` and `mkDesc` agree) on canonical
header fields: `extractFix_hasError` (an error iff an Or / Xor, or literals of one kind
that no header field matches together) and `extractFix_uniqueOrigin` (a unique origin iff
the literal origins pin exactly one canonical origin). A `ContextRef` leaf matches any
value on a fresh context (`OriginValueMatcher::match`): it never makes an error and
never pins. `fix_cases` replays the cases of the C++ test `TwoOriginsAreAnError`. -/

/-- What the revised walker reads. -/
inductive InfoEv where
  | leaf (l : Leaf)
  | orMark
  deriving DecidableEq, Repr

def stepFix (st : InfoFix) : InfoEv → InfoFix
  | .leaf l => leafFix st l
  | .orMark => { st with orErr := true }

def evs : M → List InfoEv
  | .leaf l => [.leaf l]
  | .node op l r =>
    if op = .or ∨ op = .xor then [.orMark]
    else if op = .not then []
    else if op = .just then evs l
    else evs l ++ evs r

theorem Pin.add_comm {α : Type} [DecidableEq α] (p : Pin α) (a b : α) :
    (p.add a).add b = (p.add b).add a := by
  cases p with
  | none => by_cases h : a = b <;> simp [Pin.add, h] <;> exact fun e => h e.symm
  | one o => by_cases ha : o = a <;> by_cases hb : o = b <;> simp_all [Pin.add]
  | many => rfl

theorem stepFix_comm (st : InfoFix) (x y : InfoEv) :
    stepFix (stepFix st x) y = stepFix (stepFix st y) x := by
  cases x with
  | orMark => cases y with
    | orMark => rfl
    | leaf l => cases l with
      | origin v => cases v <;> rfl
      | desc v => cases v <;> rfl
      | sub v => cases v <;> rfl
      | _ => rfl
  | leaf l => cases y with
    | orMark => cases l with
      | origin v => cases v <;> rfl
      | desc v => cases v <;> rfl
      | sub v => cases v <;> rfl
      | _ => rfl
    | leaf l' =>
      cases l <;> cases l' <;> (try rename_i v w; cases v <;> cases w) <;>
        (try rename_i v; cases v) <;> simp [stepFix, leafFix, Pin.add_comm]


theorem foldl_stepFix_perm {L₁ L₂ : List InfoEv} (h : L₁.Perm L₂) (st : InfoFix) :
    L₁.foldl stepFix st = L₂.foldl stepFix st :=
  h.foldl_eq' (fun _ _ _ _ _ => stepFix_comm _ _ _) st

def ssize (stack : List M) : Nat := (stack.map msize).sum

theorem msize_pos (m : M) : 1 ≤ msize m := by cases m <;> simp [msize]

set_option linter.unusedSimpArgs false in
theorem walkFix_eq : ∀ (fuel : Nat) (stack : List M) (st : InfoFix), ssize stack ≤ fuel →
    walkFix fuel stack st = (stack.flatMap evs).foldl stepFix st := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack st h
    cases stack with
    | nil => simp [walkFix]
    | cons m rest => have := msize_pos m; simp [ssize] at h; omega
  | succ fuel ih =>
    intro stack st h
    cases stack with
    | nil => simp [walkFix]
    | cons m rest =>
      have hr : ssize rest + msize m ≤ fuel + 1 := by simp [ssize] at h ⊢; omega
      cases m with
      | leaf l =>
        simp only [walkFix]
        rw [ih rest _ (by simp [msize] at hr; omega)]
        simp [evs, stepFix]
      | node op l r =>
        simp only [msize] at hr
        have hl := msize_pos l
        have hrr := msize_pos r
        cases op with
        | or =>
          simp only [walkFix, reduceCtorEq, or_self, ne_eq, not_true_eq_false, not_false_eq_true, eq_self, ↓reduceIte]; rw [ih rest _ (by simp [ssize] at hr ⊢; omega)]; simp [evs, stepFix]
        | xor =>
          simp only [walkFix, reduceCtorEq, or_self, ne_eq, not_true_eq_false, not_false_eq_true, eq_self, ↓reduceIte]; rw [ih rest _ (by simp [ssize] at hr ⊢; omega)]; simp [evs, stepFix]
        | not =>
          simp only [walkFix, reduceCtorEq, or_self, ne_eq, not_true_eq_false, not_false_eq_true, eq_self, ↓reduceIte]; rw [ih rest st (by simp [ssize] at hr ⊢; omega)]; simp [evs]
        | just =>
          cases l with
          | leaf a =>
            simp only [walkFix, reduceCtorEq, or_self, ne_eq, not_true_eq_false, not_false_eq_true, eq_self, ↓reduceIte]; rw [ih rest (leafFix st a) (by simp [ssize] at hr ⊢; omega)]
            simp [evs, stepFix]
          | node o x y =>
            simp only [walkFix, reduceCtorEq, or_self, ne_eq, not_true_eq_false, not_false_eq_true, eq_self, ↓reduceIte]; rw [ih (.node o x y :: rest) st (by simp [ssize, msize] at hr ⊢; omega)]
            simp [evs]
        | and =>
          cases l with
          | leaf a =>
            cases r with
            | leaf b =>
              simp only [walkFix, reduceCtorEq, or_self, ne_eq, not_true_eq_false, not_false_eq_true, eq_self, ↓reduceIte]; rw [ih rest (leafFix (leafFix st b) a) (by simp [ssize] at hr ⊢; omega)]
              have := foldl_stepFix_perm (List.Perm.swap (InfoEv.leaf a) (InfoEv.leaf b) []) st
              simp only [List.foldl_cons, List.foldl_nil, stepFix] at this
              simp [evs, stepFix, this]
            | node o x y =>
              simp only [walkFix, reduceCtorEq, or_self, ne_eq, not_true_eq_false, not_false_eq_true, eq_self, ↓reduceIte]; rw [ih (.node o x y :: rest) (leafFix st a) (by simp [ssize, msize] at hr ⊢; omega)]
              simp [evs, stepFix]
          | node o x y =>
            cases r with
            | leaf b =>
              simp only [walkFix, reduceCtorEq, or_self, ne_eq, not_true_eq_false, not_false_eq_true, eq_self, ↓reduceIte]; rw [ih (.node o x y :: rest) (leafFix st b) (by simp [ssize, msize] at hr ⊢; omega)]
              have := foldl_stepFix_perm (List.perm_middle (a := InfoEv.leaf b) (l₁ := evs (.node o x y)) (l₂ := [])) st
              simp only [List.append_nil, List.foldl_cons, stepFix] at this
              simp only [List.flatMap_cons, List.foldl_append, ← this]
              simp [evs]
            | node o' x' y' =>
              simp only [walkFix, reduceCtorEq, or_self, ne_eq, not_true_eq_false, not_false_eq_true, eq_self, ↓reduceIte]; rw [ih (.node o x y :: .node o' x' y' :: rest) st (by simp [ssize, msize] at hr ⊢; omega)]
              simp [evs, List.foldl_append]

theorem extractFix_eq (m : M) : extractFix m = (evs m).foldl stepFix {} := by
  unfold extractFix
  rw [walkFix_eq _ [m] _ (by simp [ssize]; omega)]
  simp

/-- **The result does not depend on the order of the leaves**: two matchers whose leaves
(outside any Or / Xor / Not) and Or / Xor marks are permutations of each other, e.g. the
same leaves ANDed in any order or nesting, give the same `MatcherInfo`. -/
theorem extractFix_perm (m m' : M) (h : (evs m).Perm (evs m')) : extractFix m = extractFix m' := by
  rw [extractFix_eq, extractFix_eq, foldl_stepFix_perm h]

theorem evs_chain (ns : List M) : evs (chain ns) = ns.flatMap evs ++ [.leaf (.start (.ref 0) 1)] := by
  induction ns with
  | nil => simp [chain, evs, ST0]
  | cons n ns ih => simp [chain, evs, ih]

theorem extractFix_chain_perm (ns ns' : List M) (h : ns.Perm ns') :
    extractFix (chain ns) = extractFix (chain ns') :=
  extractFix_perm _ _ (by rw [evs_chain, evs_chain]; exact (h.flatMap_right evs).append_right _)

/-! The fields, from the leaves -/

/-- The literal origins, descriptions and subspecs among the leaves. -/
def oStrs : List InfoEv → List (List Char) := List.filterMap fun | .leaf (.origin (.lit s)) => some s | _ => none
def dStrs : List InfoEv → List (List Char) := List.filterMap fun | .leaf (.desc (.lit s)) => some s | _ => none
def sNums : List InfoEv → List Nat := List.filterMap fun | .leaf (.sub (.lit n)) => some n | _ => none

theorem foldl_fields (es : List InfoEv) (st : InfoFix) :
    (es.foldl stepFix st).origin = ((oStrs es).map (mkDesc 4)).foldl Pin.add st.origin ∧
    (es.foldl stepFix st).description = ((dStrs es).map (mkDesc 16)).foldl Pin.add st.description ∧
    (es.foldl stepFix st).subSpec = (sNums es).foldl Pin.add st.subSpec ∧
    (es.foldl stepFix st).orErr = (st.orErr || es.contains .orMark) := by
  induction es generalizing st with
  | nil => simp [oStrs, dStrs, sNums]
  | cons e es ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (stepFix st e)
    simp only [List.foldl_cons, h1, h2, h3, h4]
    cases e with
    | orMark => simp [stepFix, oStrs, dStrs, sNums]
    | leaf l =>
      cases l with
      | origin v => cases v <;> simp [stepFix, leafFix, oStrs, dStrs, sNums]
      | desc v => cases v <;> simp [stepFix, leafFix, oStrs, dStrs, sNums]
      | sub v => cases v <;> simp [stepFix, leafFix, oStrs, dStrs, sNums]
      | start v sc => simp [stepFix, leafFix, oStrs, dStrs, sNums]
      | const b => simp [stepFix, leafFix, oStrs, dStrs, sNums]

/-! `Pin.add` folded over a list: none, the one value, or two different ones -/

def pins {α : Type} [DecidableEq α] (vs : List α) : Pin α := vs.foldl Pin.add .none

theorem foldl_add_many {α : Type} [DecidableEq α] (vs : List α) : vs.foldl Pin.add .many = .many := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simpa [Pin.add] using ih

theorem foldl_add_one {α : Type} [DecidableEq α] (o : α) (vs : List α) :
    vs.foldl Pin.add (.one o) = if ∀ v ∈ vs, v = o then .one o else .many := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    by_cases h : o = v
    · subst h; simp [Pin.add, ih]
    · simp only [List.foldl_cons, Pin.add, h, ite_false, foldl_add_many, List.mem_cons, forall_eq_or_imp]
      simp only [eq_false (fun hc : v = o ∧ _ => h hc.1.symm), ↓reduceIte]

theorem pins_one {α : Type} [DecidableEq α] (vs : List α) (o : α) :
    pins vs = .one o ↔ vs ≠ [] ∧ ∀ v ∈ vs, v = o := by
  cases vs with
  | nil => simp [pins]
  | cons v vs =>
    simp only [pins, List.foldl_cons, Pin.add, foldl_add_one]
    by_cases h : ∀ w ∈ vs, w = v
    · simp only [eq_true h, ↓reduceIte]; simp only [Pin.one.injEq]
      constructor
      · intro e; subst e; simpa using h
      · intro ⟨_, h'⟩; exact h' v (by simp) ▸ rfl
    · simp only [eq_false h, ↓reduceIte]; simp only [reduceCtorEq, false_iff]
      intro ⟨_, h'⟩
      apply h; intro w hw
      rw [h' w (by simp [hw]), h' v (by simp)]

theorem pins_many {α : Type} [DecidableEq α] (vs : List α) :
    pins vs = .many ↔ ∃ a ∈ vs, ∃ b ∈ vs, a ≠ b := by
  cases vs with
  | nil => simp [pins]
  | cons v vs =>
    simp only [pins, List.foldl_cons, Pin.add, foldl_add_one]
    by_cases h : ∀ w ∈ vs, w = v
    · simp only [eq_true h, ↓reduceIte]; simp only [reduceCtorEq, false_iff]
      intro ⟨a, ha, b, hb, hab⟩
      have ea : a = v := by rcases List.mem_cons.mp ha with e | e; exact e; exact h a e
      have eb : b = v := by rcases List.mem_cons.mp hb with e | e; exact e; exact h b e
      exact hab (ea.trans eb.symm)
    · simp only [eq_false h, ↓reduceIte]; simp only [true_iff]
      simp only [Classical.not_forall] at h
      obtain ⟨w, hw, hne⟩ := h
      exact ⟨w, by simp [hw], v, by simp, hne⟩


/-! What a literal origin (description) pins: on a canonical header field, `strncmp`
against a NUL-free literal is equality with its `Descriptor` (`strncpy` / `mkDesc`). -/

theorem mkDesc_zero (s : List Char) : mkDesc 0 s = [] := by simp [mkDesc]

theorem mkDesc_nil_succ (n : Nat) : mkDesc (n + 1) [] = '\x00' :: mkDesc n [] := by
  simp [mkDesc, List.replicate_succ]

theorem mkDesc_cons_succ (n : Nat) (c : Char) (s : List Char) :
    mkDesc (n + 1) (c :: s) = c :: mkDesc n s := by
  simp [mkDesc, List.take_succ_cons]

theorem canon_mkDesc_nil (n : Nat) : canon n (mkDesc n []) = true := by
  induction n with
  | zero => simp [mkDesc, canon]
  | succ n ih => rw [mkDesc_nil_succ]; simp [canon, mkDesc]

theorem canon_mkDesc : ∀ (n : Nat) (s : List Char), '\x00' ∉ s → canon n (mkDesc n s) = true := by
  intro n
  induction n with
  | zero => intro s _; simp [mkDesc, canon]
  | succ n ih =>
    intro s hs
    cases s with
    | nil => exact canon_mkDesc_nil _
    | cons c s =>
      rw [mkDesc_cons_succ]
      have hc : c ≠ '\x00' := fun e => hs (e ▸ List.mem_cons_self ..)
      simp only [canon, hc, ite_false]
      exact ih s (fun h => hs (List.mem_cons_of_mem _ h))

theorem strnEq_mkDesc : ∀ (n : Nat) (h s : List Char), canon n h = true → '\x00' ∉ s →
    (strnEq n h s = true ↔ h = mkDesc n s) := by
  intro n
  induction n with
  | zero =>
    intro h s hh _
    cases h with
    | nil => simp [strnEq, mkDesc]
    | cons x h => simp [canon] at hh
  | succ n ih =>
    intro h s hh hs
    cases h with
    | nil => simp [canon] at hh
    | cons x h =>
      cases s with
      | nil =>
        rw [mkDesc_nil_succ]
        by_cases hx : x = '\x00'
        · subst hx
          simp only [canon, ite_true, beq_iff_eq] at hh
          subst hh
          have : mkDesc n [] = List.replicate n '\x00' := by simp [mkDesc]
          simp [strnEq, this]
        · simp [strnEq, hx]
      | cons c s =>
        rw [mkDesc_cons_succ]
        have hc : c ≠ '\x00' := fun e => hs (e ▸ List.mem_cons_self ..)
        by_cases hxc : x = c
        · subst hxc
          have hh' : canon n h = true := by simpa [canon, hc] using hh
          simp [strnEq, hc, ih h s hh' (fun e => hs (List.mem_cons_of_mem _ e))]
        · simp [strnEq, hxc]

/-- Literals `S` of width `n` are jointly satisfiable: some canonical field matches them all. -/
def Sat (n : Nat) (S : List (List Char)) : Prop := ∃ o, canon n o = true ∧ ∀ s ∈ S, strnEq n o s = true

theorem pins_mkDesc_many (n : Nat) (S : List (List Char)) (hS : ∀ s ∈ S, '\x00' ∉ s) :
    pins (S.map (mkDesc n)) = .many ↔ ¬ Sat n S := by
  rw [pins_many]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩ ⟨o, hoc, hos⟩
    obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp ha
    obtain ⟨sb, hsb, rfl⟩ := List.mem_map.mp hb
    have ea := (strnEq_mkDesc n o sa hoc (hS sa hsa)).mp (hos sa hsa)
    have eb := (strnEq_mkDesc n o sb hoc (hS sb hsb)).mp (hos sb hsb)
    exact hab (ea.symm.trans eb)
  · intro hns
    apply Classical.byContradiction
    intro hall
    apply hns
    cases S with
    | nil => exact ⟨mkDesc n [], canon_mkDesc_nil n, by simp⟩
    | cons s0 S =>
      have h0 : '\x00' ∉ s0 := hS s0 (by simp)
      refine ⟨mkDesc n s0, canon_mkDesc n s0 h0, fun s hs => ?_⟩
      rw [strnEq_mkDesc n _ s (canon_mkDesc n s0 h0) (hS s hs)]
      apply Classical.byContradiction
      intro hne
      exact hall ⟨mkDesc n s0, List.mem_map.mpr ⟨s0, by simp, rfl⟩, mkDesc n s,
        List.mem_map.mpr ⟨s, hs, rfl⟩, hne⟩

theorem pins_mkDesc_one (n : Nat) (S : List (List Char)) (o : List Char) (hS : ∀ s ∈ S, '\x00' ∉ s) :
    pins (S.map (mkDesc n)) = .one o ↔
      S ≠ [] ∧ canon n o = true ∧ ∀ o', canon n o' = true → ((∀ s ∈ S, strnEq n o' s = true) ↔ o' = o) := by
  rw [pins_one]
  constructor
  · rintro ⟨hne, hall⟩
    have hne' : S ≠ [] := by intro e; subst e; simp at hne
    obtain ⟨s0, S', rfl⟩ := List.exists_cons_of_ne_nil hne'
    have e0 : mkDesc n s0 = o := hall _ (by simp)
    refine ⟨hne', e0 ▸ canon_mkDesc n s0 (hS s0 (by simp)), fun o' ho' => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [← e0]; exact (strnEq_mkDesc n o' s0 ho' (hS s0 (by simp))).mp (h s0 (by simp))
    · intro s hs
      rw [strnEq_mkDesc n o' s ho' (hS s hs), h]
      exact (hall _ (List.mem_map.mpr ⟨s, hs, rfl⟩)).symm
  · rintro ⟨hne, hoc, hiff⟩
    refine ⟨by simpa using hne, fun v hv => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
    exact ((strnEq_mkDesc n o s hoc (hS s hs)).mp (((hiff o hoc).mpr rfl) s hs)).symm

/-! The revised `extractMatcherInfo`, from the leaves it reads -/

theorem extractFix_fields (m : M) :
    (extractFix m).origin = pins ((oStrs (evs m)).map (mkDesc 4)) ∧
    (extractFix m).description = pins ((dStrs (evs m)).map (mkDesc 16)) ∧
    (extractFix m).subSpec = pins (sNums (evs m)) ∧
    (extractFix m).orErr = (evs m).contains .orMark := by
  rw [extractFix_eq]
  obtain ⟨h1, h2, h3, h4⟩ := foldl_fields (evs m) {}
  exact ⟨h1, h2, h3, by simpa using h4⟩

/-- **hasError iff the leaves cannot hold together**: an Or / Xor, or literal origins no
origin matches (two different ones), or literal descriptions no description matches, or
two different literal subspecs. Wildcards (`ContextRef`) never make an error. -/
theorem extractFix_hasError (m : M) (hO : ∀ s ∈ oStrs (evs m), '\x00' ∉ s)
    (hD : ∀ s ∈ dStrs (evs m), '\x00' ∉ s) :
    (extractFix m).hasError = true ↔
      (evs m).contains .orMark ∨ ¬ Sat 4 (oStrs (evs m)) ∨ ¬ Sat 16 (dStrs (evs m)) ∨
      ∃ a ∈ sNums (evs m), ∃ b ∈ sNums (evs m), a ≠ b := by
  obtain ⟨h1, h2, h3, h4⟩ := extractFix_fields m
  simp only [InfoFix.hasError, h1, h2, h3, h4, Bool.or_eq_true, beq_iff_eq,
    pins_mkDesc_many 4 _ hO, pins_mkDesc_many 16 _ hD, pins_many, or_assoc]

/-- **hasUniqueOrigin iff the conjunction pins exactly one origin**: there is a literal
origin, and `o` is the one canonical origin that matches all of them. -/
theorem extractFix_uniqueOrigin (m : M) (o : List Char) (hO : ∀ s ∈ oStrs (evs m), '\x00' ∉ s) :
    (extractFix m).uniqueOrigin = some o ↔
      oStrs (evs m) ≠ [] ∧ canon 4 o = true ∧
      ∀ o', canon 4 o' = true → ((∀ s ∈ oStrs (evs m), strnEq 4 o' s = true) ↔ o' = o) := by
  rw [← pins_mkDesc_one 4 _ o hO, ← (extractFix_fields m).1]
  unfold InfoFix.uniqueOrigin
  split <;> simp_all


/-! The cases of O2 #16343's test `TwoOriginsAreAnError`, both orders -/

def lr (k : Nat) : M := .leaf (.origin (.ref k))
def notO (s : List Char) : M := .node .not (lo s) cfalse
def tst : List Char := "TST".toList
def its : List Char := "ITS".toList

theorem fix_cases :
    -- two different origins: an error, no origin
    (extractFix (chain [lo tst, lo its])).hasError = true ∧
    (extractFix (chain [lo tst, lo its])).uniqueOrigin = none ∧
    (extractFix (chain [lo its, lo tst, lo tst])).uniqueOrigin = none ∧
    -- the same origin twice, or an origin and a wildcard, either order: that origin
    (extractFix (chain [lo tst, lo tst])).uniqueOrigin = some (mkDesc 4 tst) ∧
    (extractFix (chain [lo tst, lr 1])).uniqueOrigin = some (mkDesc 4 tst) ∧
    (extractFix (chain [lr 1, lo tst])).uniqueOrigin = some (mkDesc 4 tst) ∧
    (extractFix (chain [lr 1, lo tst])).hasError = false ∧
    -- two wildcards, the same variable or not: no origin, no error
    (extractFix (chain [lr 1, lr 2])).uniqueOrigin = none ∧
    (extractFix (chain [lr 1, lr 2])).hasError = false ∧
    (extractFix (chain [lr 1, lr 1])).hasError = false ∧
    -- a negated origin pins none
    (extractFix (chain [notO tst])).uniqueOrigin = none ∧
    (extractFix (chain [notO tst, lo its])).uniqueOrigin = some (mkDesc 4 its) := by
  decide

end DPL.Data
