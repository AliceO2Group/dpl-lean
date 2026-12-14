import DplLean.Routing
import DplLean.Cost

/-!
# Cost of routing, and a faster lookup with the same answer

**Cost model.** One unit is one `DataDescriptorMatcher::match` call on a route's matcher
inside `matchToContext` (DataRelayer.cxx:282-288); it is charged to `Cost.steps`
(Cost.lean: "other O(1) work ... named where used").  The leaves a call walks are not
counted: `fromConcreteMatcher` puts `StartTime` first, so on a slot of another
timeslice it stops after one leaf; a query-builder tree walks origin/description/subspec
first.  The arenacost benchmark (~/src/sw/AGENTS/arenacost.report.md) measured about
23 ns × K per relay.

* `mtcN_valid`, `mtcN_fresh`: on one slot, the scan makes `i + 1` calls when route `i` is
  the first match (`K` when none matches, or when the slot holds another timeslice).
* `relayN_le`: a whole `relay` makes at most `K · (V + S + 1)` calls, `V` the valid slots,
  `S` all slots (pass 2 is bounded per slot here; it stops at the first free slot);
  `relayN_example`: `K · V + i + 1` is reached (every valid slot of another timeslice
  costs `K`).

**Fast lookup** (`fastRoute`): a map from the key `(origin, description, subspec)` (the
strings cut at the first NUL, as `strncmp` compares them) to the *least* concrete route
with that key, plus the list of the other routes (type, origin-only, query trees) in
route order.  The answer is the smaller of the map hit and the first matching other route
that comes before it.

* `fast_eq`: `fastRoute = firstFrom` (the relayer's scan) for every header, every route
  list — overlaps included.
* `naive_ne` (finding C1): "map first, fall back on a miss" differs from the scan exactly
  when a non-concrete route before the hit matches (the overlap of Routing.`overlap`);
  `naive_eq`: it agrees when every non-concrete route comes after every concrete one.
* `fastN_le`: the fast lookup costs one map probe plus at most the number `F` of
  non-concrete routes, against up to `K` for the scan.

**On dev.** The fast lookup is O2 #16353 (5866582c71d2, merged unchanged as 48d52e16c427 on
remote/dev 73f2b83c8f62): `InputRouteIndex` (`createInputRouteIndex`,
DataRelayerHelpers.cxx:75-94: the first route per concrete key, the other routes in order)
and `matchToContext` (DataRelayer.cxx:273-316 there: the other routes before the hit, the
hit, the other routes after it). The scan whose cost `mtcN` counts (DataRelayer.cxx:282-288)
is the code of e0117406d359 and before.
-/

namespace DPL.Data.RC

/-! ## Counting matcher calls -/

/-- Matcher calls made by `matchToContext`. -/
def mtcN : List M → Stack → Ctx → Nat
  | [], _, _ => 0
  | m :: ms, s, c =>
    match mmatch m s c with
    | .error _ => 1
    | .ok (true, _) => 1
    | .ok (false, c') => 1 + mtcN ms s c'.discard

/-- Calls of the first match `i` (`i + 1`), or `K` when none. -/
def callsOf (K : Nat) : Option Nat → Nat
  | some i => i + 1
  | none => K

theorem firstFrom_shift (fs : List (DataHeader → DPH → Bool)) (ri : Nat) (h : DataHeader) (p : DPH) :
    firstFrom fs (ri + 1) h p = (firstFrom fs ri h p).map (· + 1) := by
  induction fs generalizing ri with
  | nil => rfl
  | cons f fs ih => simp only [firstFrom]; split <;> simp [ih]

theorem mtcN_valid (L : List (M × (DataHeader → DPH → Bool))) (hL : ∀ x ∈ L, Std x.1 x.2)
    (h : DataHeader) (p : DPH) (c : Ctx) (t : Nat) (hu : c.ups = []) (h0 : c.elems 0 = .u64 t) :
    mtcN (L.map Prod.fst) (stk h p) c =
      if p.startTime = t then callsOf L.length (firstFrom (L.map Prod.snd) 0 h p) else L.length := by
  induction L with
  | nil => simp [mtcN, firstFrom, callsOf]
  | cons x L ih =>
    have hx := hL x (by simp)
    have ih' := ih (fun y hy => hL y (by simp [hy]))
    simp only [List.map_cons, mtcN, mmatch, hx.valid h p c t hu h0, firstFrom, List.length_cons]
    by_cases ht : p.startTime = t
    · cases hf : x.2 h p
      · simp only [ht, beq_self_eq_true, hf, Bool.and_false, discard_eq c c hu rfl, ih', if_true,
          firstFrom_shift]
        cases firstFrom (L.map Prod.snd) 0 h p <;> simp [callsOf] <;> omega
      · simp [ht, hf, callsOf]
    · have hb : (p.startTime == t) = false := by simp [ht]
      simp [hb, ht, discard_eq c c hu rfl, ih']; omega

theorem mtcN_fresh (L : List (M × (DataHeader → DPH → Bool))) (hL : ∀ x ∈ L, Std x.1 x.2)
    (h : DataHeader) (p : DPH) (c : Ctx) (hu : c.ups = []) (h0 : ∀ x, c.elems 0 ≠ .u64 x) :
    mtcN (L.map Prod.fst) (stk h p) c = callsOf L.length (firstFrom (L.map Prod.snd) 0 h p) := by
  induction L with
  | nil => simp [mtcN, firstFrom, callsOf]
  | cons x L ih =>
    have hx := hL x (by simp)
    obtain ⟨c1, he, hel, -⟩ := hx.fresh h p c hu h0
    have ih' := ih (fun y hy => hL y (by simp [hy]))
    simp only [List.map_cons, mtcN, mmatch, he, firstFrom, List.length_cons]
    cases hf : x.2 h p
    · simp only [discard_eq c c1 hu hel, ih', firstFrom_shift]
      cases firstFrom (L.map Prod.snd) 0 h p <;> simp [callsOf] <;> omega
    · simp [callsOf]

/-- Matcher calls of one pass of `relay` (as `pass`). -/
def passN (ms : List M) (s : Stack) (wantValid : Bool) : List Ctx → Nat
  | [] => 0
  | c :: cs =>
    if (vld c).isSome = wantValid then
      match mtc ms 0 s c with
      | .error _ => mtcN ms s c
      | .ok (some _, c') => match vld c' with
        | some _ => mtcN ms s c
        | none => mtcN ms s c + passN ms s wantValid cs
      | .ok (none, _) => mtcN ms s c + passN ms s wantValid cs
    else passN ms s wantValid cs

/-- Matcher calls of `relay`: both passes, then the pristine context. -/
def relayN (ms : List M) (slots : List Ctx) (s : Stack) : Nat :=
  match pass ms s true 0 slots with
  | .ok (some _) | .error _ => passN ms s true slots
  | .ok none =>
    match pass ms s false 0 slots with
    | .ok (some _) | .error _ => passN ms s true slots + passN ms s false slots
    | .ok none => passN ms s true slots + passN ms s false slots + mtcN ms s Ctx.reset

def nValid (cs : List Ctx) : Nat := (cs.filter fun c => (vld c).isSome).length

theorem callsOf_le (L : List (M × (DataHeader → DPH → Bool))) (h : DataHeader) (p : DPH) :
    callsOf L.length (firstFrom (L.map Prod.snd) 0 h p) ≤ L.length := by
  cases hf : firstFrom (L.map Prod.snd) 0 h p with
  | none => simp [callsOf]
  | some i =>
    obtain ⟨-, hi, -⟩ := firstFrom_ge _ 0 h p i hf
    simp only [callsOf]; simp at hi; omega

theorem passN_le (L : List (M × (DataHeader → DPH → Bool))) (hL : ∀ x ∈ L, Std x.1 x.2)
    (h : DataHeader) (p : DPH) (w : Bool) (cs : List Ctx) (hcs : ∀ c ∈ cs, SlotOk c) :
    passN (L.map Prod.fst) (stk h p) w cs ≤ L.length * (if w then nValid cs else cs.length) := by
  induction cs with
  | nil => simp [passN]
  | cons c cs ih =>
    have hu : c.ups = [] := hcs c (by simp)
    have ih' := ih (fun c hc => hcs c (by simp [hc]))
    have hc1 : mtcN (L.map Prod.fst) (stk h p) c ≤ L.length := by
      cases hv : vld c with
      | some t =>
        rw [mtcN_valid L hL h p c t hu ((vld_some c hu t).1 hv)]
        split
        · exact callsOf_le L h p
        · exact Nat.le_refl _
      | none => rw [mtcN_fresh L hL h p c hu ((vld_none c hu).1 hv)]; exact callsOf_le L h p
    simp only [passN]
    split
    · rename_i hw
      have hcount : (if w then nValid (c :: cs) else (c :: cs).length) =
          (if w then nValid cs else cs.length) + 1 := by
        cases w <;> simp_all [nValid, List.filter_cons]
      rw [hcount, Nat.mul_add, Nat.mul_one]
      split
      · omega
      · split <;> omega
      · omega
    · rename_i hw
      have hcount : (if w then nValid (c :: cs) else (c :: cs).length) ≥ (if w then nValid cs else cs.length) := by
        cases w <;> simp_all [nValid, List.filter_cons]
      exact Nat.le_trans ih' (Nat.mul_le_mul_left _ hcount)

theorem nValid_le (cs : List Ctx) : nValid cs ≤ cs.length := List.length_filter_le _ _

/-- **Routing cost of one relay**: at most `K · (V + S + 1)` matcher calls, `V` the valid
slots and `S` all slots (pass 1 costs up to `K` per valid slot, pass 2 up to `K` per
free slot it looks at, the pristine context `K`). -/
theorem relayN_le (L : List (M × (DataHeader → DPH → Bool))) (hL : ∀ x ∈ L, Std x.1 x.2)
    (h : DataHeader) (p : DPH) (cs : List Ctx) (hcs : ∀ c ∈ cs, SlotOk c) :
    relayN (L.map Prod.fst) cs (stk h p) ≤ L.length * (nValid cs + cs.length + 1) := by
  have h1 := passN_le L hL h p true cs hcs
  have h2 := passN_le L hL h p false cs hcs
  have h3 : mtcN (L.map Prod.fst) (stk h p) Ctx.reset ≤ L.length := by
    rw [mtcN_fresh L hL h p Ctx.reset rfl (by intro x hx; cases hx)]; exact callsOf_le L h p
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  unfold relayN
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  split
  · omega
  · omega
  · split
    · omega
    · omega
    · omega

/-- The bound is reached: K = 4 concrete routes, 3 valid slots of other timeslices and one
free slot; the header matches route 2: pass 1 costs 3·4, pass 2 costs 3. -/
def routes4 : List M := [0, 1, 2, 3].map fun n => fromConcrete (cdm "TST" "A" n)

theorem relayN_example :
    relayN routes4 [Ctx.at0 1, Ctx.at0 2, Ctx.at0 3, Ctx.reset] (stk (hdr "A" "TST" 2) ⟨9, 0, 0, false⟩) = 3 * 4 + 3 := by
  decide

/-- The routing cost in the cost record (`steps`). -/
def routingCost (ms : List M) (slots : List Ctx) (s : Stack) : DPL.Cost.Cost := { steps := relayN ms slots s }

/-! ## The fast lookup -/

/-- A route as the fast lookup sees it: a concrete matcher (key) or anything else (its
field predicate). -/
inductive RK where
  | concrete (c : CDM)
  | other (f : DataHeader → DPH → Bool)

def RK.pred : RK → DataHeader → DPH → Bool
  | .concrete c => fun h _ => fields c h
  | .other f => f

/-- The key `strncmp` compares: the string up to the first NUL, at most N chars. -/
def keyS (n : Nat) (s : List Char) : List Char := cstr (s.take n)

def hkey (h : DataHeader) : List Char × List Char × Nat :=
  (keyS 4 h.dataOrigin, keyS 16 h.dataDescription, h.subSpecification)

def ckey (c : CDM) : List Char × List Char × Nat :=
  (keyS 4 (cstr c.origin), keyS 16 (cstr c.description), c.subSpec)

theorem keyS_nil (n : Nat) : keyS n [] = [] := by cases n <;> rfl

theorem keyS_succ (n : Nat) (a : List Char) :
    keyS (n + 1) a = if a.headD '\x00' = '\x00' then [] else a.headD '\x00' :: keyS n a.tail := by
  cases a with
  | nil => simp [keyS_nil]
  | cons x a => by_cases hx : x = '\x00' <;> simp [keyS, cstr, List.takeWhile, hx]

theorem strnEq_key : ∀ (n : Nat) (a b : List Char), strnEq n a b = (keyS n a == keyS n b) := by
  intro n
  induction n with
  | zero => intro a b; simp [strnEq, keyS, cstr]
  | succ n ih =>
    intro a b
    have e : strnEq (n + 1) a b = (a.headD '\x00' == b.headD '\x00' &&
        (a.headD '\x00' == '\x00' || strnEq n a.tail b.tail)) := rfl
    rw [e, keyS_succ n a, keyS_succ n b, ih]
    generalize a.headD '\x00' = x
    generalize b.headD '\x00' = y
    by_cases hx : x = '\x00' <;> by_cases hy : y = '\x00'
    · subst hx; subst hy; simp
    · subst hx; simp [hy, Ne.symm hy]
    · subst hy; simp [hx]
    · have h0 : (x == '\x00') = false := by simp [hx]
      simp only [hx, hy, if_false, h0, Bool.false_or, List.cons_beq_cons]

theorem fields_key (c : CDM) (h : DataHeader) : fields c h = (hkey h == ckey c) := by
  simp only [fields, hkey, ckey, strnEq_key]
  cases h1 : (keyS 4 h.dataOrigin == keyS 4 (cstr c.origin)) <;>
  cases h2 : (keyS 16 h.dataDescription == keyS 16 (cstr c.description)) <;>
  cases h3 : (h.subSpecification == c.subSpec) <;> simp_all

/-- The map: key ↦ least concrete route with that key (`insert` keeps the first). -/
def buildMap : List RK → Nat → List ((List Char × List Char × Nat) × Nat)
  | [], _ => []
  | .concrete c :: rs, i => (ckey c, i) :: buildMap rs (i + 1)
  | .other _ :: rs, i => buildMap rs (i + 1)

def lookup (m : List ((List Char × List Char × Nat) × Nat)) (k : List Char × List Char × Nat) : Option Nat :=
  (m.find? (·.1 == k)).map (·.2)

/-- The other routes with their positions. -/
def others : List RK → Nat → List ((DataHeader → DPH → Bool) × Nat)
  | [], _ => []
  | .concrete _ :: rs, i => others rs (i + 1)
  | .other f :: rs, i => (f, i) :: others rs (i + 1)

def firstOther : List ((DataHeader → DPH → Bool) × Nat) → DataHeader → DPH → Option Nat
  | [], _, _ => none
  | (f, i) :: os, h, p => if f h p then some i else firstOther os h p

def omin : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- **The fast lookup**: map hit or first matching other route, whichever comes first.
(An implementation scans the others only up to the hit; the answer is the same.) -/
def fastRoute (rs : List RK) (h : DataHeader) (p : DPH) : Option Nat :=
  omin (lookup (buildMap rs 0) (hkey h)) (firstOther (others rs 0) h p)

/-- "Hash first, scan the others only on a miss". -/
def naiveRoute (rs : List RK) (h : DataHeader) (p : DPH) : Option Nat :=
  match lookup (buildMap rs 0) (hkey h) with
  | some i => some i
  | none => firstOther (others rs 0) h p

theorem lookup_ge (h : DataHeader) (rs : List RK) (i j : Nat) :
    lookup (buildMap rs i) (hkey h) = some j → i ≤ j := by
  induction rs generalizing i with
  | nil => simp [lookup, buildMap]
  | cons r rs ih =>
    cases r with
    | concrete c =>
      by_cases hk : (ckey c == hkey h) = true
      · simp [lookup, buildMap, List.find?_cons, hk]; omega
      · simp only [Bool.not_eq_true] at hk
        intro hj
        have := ih (i + 1) (by simpa [lookup, buildMap, List.find?_cons, hk] using hj); omega
    | other f => intro hj; have := ih (i + 1) (by simpa [lookup, buildMap] using hj); omega

theorem firstOther_ge (h : DataHeader) (p : DPH) (rs : List RK) (i j : Nat) :
    firstOther (others rs i) h p = some j → i ≤ j := by
  induction rs generalizing i with
  | nil => simp [others, firstOther]
  | cons r rs ih =>
    cases r with
    | concrete c => intro hj; have := ih (i + 1) (by simpa [others] using hj); omega
    | other f =>
      by_cases hf : f h p = true
      · simp [others, firstOther, hf]; omega
      · intro hj; have := ih (i + 1) (by simpa [others, firstOther, hf] using hj); omega

/-- **The fast lookup returns the scan's route**, for every route list and header. -/
theorem fast_eq (rs : List RK) (h : DataHeader) (p : DPH) :
    fastRoute rs h p = firstFrom (rs.map RK.pred) 0 h p := by
  suffices ∀ i, omin (lookup (buildMap rs i) (hkey h)) (firstOther (others rs i) h p) = firstFrom (rs.map RK.pred) i h p from this 0
  induction rs with
  | nil => intro i; rfl
  | cons r rs ih =>
    intro i
    cases r with
    | concrete c =>
      have hl : lookup (buildMap (.concrete c :: rs) i) (hkey h) =
          if (ckey c == hkey h) then some i else lookup (buildMap rs (i + 1)) (hkey h) := by
        by_cases hk : (ckey c == hkey h) = true <;> simp [lookup, buildMap, List.find?_cons, hk]
      have ho : others (.concrete c :: rs) i = others rs (i + 1) := rfl
      have hpred : RK.pred (.concrete c) h p = (ckey c == hkey h) := by
        show fields c h = (ckey c == hkey h)
        rw [fields_key]
        by_cases e : hkey h = ckey c
        · simp [e]
        · have e' : ckey c ≠ hkey h := fun x => e x.symm
          rw [beq_eq_false_iff_ne.mpr e, beq_eq_false_iff_ne.mpr e']
      rw [hl, ho, List.map_cons]
      simp only [firstFrom, hpred]
      by_cases hk : (ckey c == hkey h) = true
      · simp only [hk, if_true]
        cases hfo : firstOther (others rs (i + 1)) h p with
        | none => rfl
        | some j => have := firstOther_ge h p rs (i + 1) j hfo; simp [omin]; omega
      · simp only [Bool.not_eq_true] at hk; simp only [hk]; exact ih (i + 1)
    | other f =>
      have hl : lookup (buildMap (.other f :: rs) i) (hkey h) = lookup (buildMap rs (i + 1)) (hkey h) := rfl
      rw [hl, List.map_cons]
      simp only [others, firstOther, firstFrom, RK.pred]
      by_cases hf : f h p = true
      · simp only [hf, if_true]
        cases hlk : lookup (buildMap rs (i + 1)) (hkey h) with
        | none => rfl
        | some j => have := lookup_ge h rs (i + 1) j hlk; simp [omin]; omega
      · simp only [Bool.not_eq_true] at hf; simp only [hf]; exact ih (i + 1)

theorem fastN_bound (rs : List RK) : (others rs 0).length ≤ rs.length := by
  suffices ∀ i, (others rs i).length ≤ rs.length from this 0
  induction rs with
  | nil => intro i; simp [others]
  | cons r rs ih => intro i; cases r <;> simp [others] <;> have := ih (i + 1) <;> omega

/-- Cost of the fast lookup: one map probe plus the others scanned (at most `F`). -/
def fastN (rs : List RK) : Nat := 1 + (others rs 0).length

theorem fastN_le (rs : List RK) : fastN rs ≤ 1 + rs.length := by
  unfold fastN; have := fastN_bound rs; omega

/-! ### When the naive version agrees -/

/-- **C1**: with a wildcard before a concrete route (Routing.`overlap`), "hash first" picks
the concrete route 1 where the relayer picks the wildcard 0. -/
theorem naive_ne :
    let rs := [RK.other (fun h _ => typeFields (cdtm "TST" "A") h), RK.concrete (cdm "TST" "A" 1)]
    naiveRoute rs (hdr "A" "TST" 1) ⟨0, 0, 0, false⟩ = some 1 ∧
    firstFrom (rs.map RK.pred) 0 (hdr "A" "TST" 1) ⟨0, 0, 0, false⟩ = some 0 := by decide

/-- Concrete routes first: all of `rs` concrete, then the others. -/
def ConcreteFirst : List RK → Prop
  | [] => True
  | .concrete _ :: rs => ConcreteFirst rs
  | .other _ :: rs => ∀ r ∈ rs, ∃ f, r = .other f

theorem buildMap_others_nil (rs : List RK) (h : ∀ r ∈ rs, ∃ f, r = .other f) (i : Nat) : buildMap rs i = [] := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨f, rfl⟩ := h r (by simp)
    simp only [buildMap]; exact ih (fun r hr => h r (by simp [hr])) _

theorem concreteFirst_order (h : DataHeader) (p : DPH) (rs : List RK) (hc : ConcreteFirst rs) (i j m : Nat) :
    lookup (buildMap rs i) (hkey h) = some j → firstOther (others rs i) h p = some m → j ≤ m := by
  induction rs generalizing i with
  | nil => simp [lookup, buildMap]
  | cons r rs ih =>
    cases r with
    | concrete c =>
      intro hj hm
      have hm' : firstOther (others rs (i + 1)) h p = some m := hm
      by_cases hk : (ckey c == hkey h) = true
      · simp [lookup, buildMap, List.find?_cons, hk] at hj
        have := firstOther_ge h p rs (i + 1) m hm'; omega
      · simp only [Bool.not_eq_true] at hk
        exact ih hc (i + 1) (by simpa [lookup, buildMap, List.find?_cons, hk] using hj) hm'
    | other f =>
      intro hj
      rw [buildMap_others_nil (.other f :: rs) (by
        intro r hr; rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨f, rfl⟩
        · exact hc r hr) i] at hj
      simp [lookup] at hj

/-- With every non-concrete route after every concrete one, the naive lookup is the scan. -/
theorem naive_eq (rs : List RK) (hc : ConcreteFirst rs) (h : DataHeader) (p : DPH) :
    naiveRoute rs h p = firstFrom (rs.map RK.pred) 0 h p := by
  rw [← fast_eq]
  simp only [naiveRoute, fastRoute]
  cases hl : lookup (buildMap rs 0) (hkey h) with
  | none => simp [omin]
  | some j =>
    cases hm : firstOther (others rs 0) h p with
    | none => rfl
    | some m => have := concreteFirst_order h p rs hc 0 j m hl hm; simp [omin]; omega

-- the relayer's routes of test_DataRelayer and the overlap: fast = scan
#guard [hdr "CLUSTERS" "TPC" 0, hdr "CLUSTERS" "ITS" 0, hdr "CLUSTERS" "TRD" 0].map
  (fun h => fastRoute [.concrete tpcCl, .concrete itsCl] h ⟨0, 0, 0, false⟩) == [some 0, some 1, none]
#guard [hdr "A" "TST" 0, hdr "A" "TST" 1, hdr "B" "TST" 1].map
  (fun h => fastRoute [.other (fun h _ => typeFields (cdtm "TST" "A") h), .concrete (cdm "TST" "A" 1)] h ⟨0, 0, 0, false⟩) ==
  [some 0, some 0, none]

end DPL.Data.RC
