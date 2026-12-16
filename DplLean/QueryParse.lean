import DplLean.Matching

/-!
# DataDescriptorQueryBuilder::parse (Framework/Core/src/DataDescriptorQueryBuilder.cxx:55-366)

The parser is a stack machine over `QueryBuilderState`s with two cursors `cur`/`next`
into the C string.  The model follows it state by state:

* the `states` vector is a list with its top first; `pushState x` conses;
* `error(...)` pushes `IN_ERROR`, which in every reachable case is popped next and
  throws (`:355-357`), so the model returns `.error` at once;
* `strpbrk`, `strtoll(cur, &endptr, 0)` (decimal, `0x` hex, `0` octal, sign, leading
  space; no overflow) and `memchr("\0;", *next, 2)` are modelled on `List Char` with
  `'\x00'` past the end.

`fixed = true` replaces the `strpbrk(cur, "!")` of `checkModifier` (:89) by
`*cur == '!'`, the fix the survey proposes. It is merged as 600f9b8b6176 (#16339,
2026-12-12): at 0d267ec5d787 `checkModifier` tests `*cur != '\0' && strchr(mod, *cur)`
(DataDescriptorQueryBuilder.cxx:89), which for `mod = "!"` is `*cur == '!'`. So
`parseFixed` is the current parser and `parse` (Q1) is **historical**.

Finding Q1 (`strpbrk_corrupts`, `strpbrk_throws`, `strpbrk_attr`): a `!` anywhere later in the
string negates the current subspec and drops its first digit.
-/

namespace DPL.Data.Query

/-- `QueryBuilderState` (:28-53), the states used. -/
inductive St where
  | beginQuery | beginMatcher | beginBinding | endBinding | beginOrigin | endOrigin
  | beginDescription | endDescription | beginSubspec | endSubspec | beginTimemodulo
  | endTimemodulo | endMatcher | endQuery | string | number | negation | error
  | beginAttributes | endAttributes | beginKey | endKey | beginValue | endValue
  deriving DecidableEq, Repr

structure PS where
  st : List St
  cur : Nat := 0
  next : Nat := 0
  seps : List Char := []
  nodes : List M := []
  binding : Option (List Char) := none
  origin : Option (List Char) := none
  desc : Option (List Char) := none
  key : Option (List Char) := none
  value : Option (List Char) := none
  sub : Option Nat := none
  tmod : Option Nat := none
  num : Int := 0
  attrs : List (List Char × List Char) := []
  result : List InputSpec := []

abbrev E := Except String PS

def at' (s : List Char) (i : Nat) : Char := s.getD i '\x00'

/-- `strpbrk(s + cur, seps)`. -/
def strpbrk (s : List Char) (cur : Nat) (seps : List Char) : Option Nat :=
  ((List.range (s.length - cur)).map (· + cur)).find? fun j => seps.contains (at' s j)

def digitVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 55
  else 99

def readDigits (s : List Char) (base : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, i, acc => (acc, i)
  | fuel + 1, i, acc =>
    let d := digitVal (at' s i)
    if d < base then readDigits s base fuel (i + 1) (acc * base + d) else (acc, i)

def isSpace (c : Char) : Bool := c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c.toNat = 11 ∨ c.toNat = 12 ∨ c = '\r'

/-- `strtoll(s + cur, &endptr, 0)`: value and endptr (`cur` itself when nothing converts). -/
def strtoll (s : List Char) (cur : Nat) : Int × Nat :=
  let i := cur + ((s.drop cur).takeWhile isSpace).length
  let (neg, i) := if at' s i = '-' then (true, i + 1) else if at' s i = '+' then (false, i + 1) else (false, i)
  let sign (v : Nat) : Int := if neg then -(v : Int) else v
  let fuel := s.length + 1
  if at' s i = '0' ∧ (at' s (i + 1) = 'x' ∨ at' s (i + 1) = 'X') ∧ digitVal (at' s (i + 2)) < 16 then
    let (v, e) := readDigits s 16 fuel (i + 2) 0; (sign v, e)
  else if at' s i = '0' then
    let (v, e) := readDigits s 8 fuel i 0; (sign v, e)
  else if digitVal (at' s i) < 10 then
    let (v, e) := readDigits s 10 fuel i 0; (sign v, e)
  else (0, cur)

/-- `memchr("\0;", *next, 2)`. -/
def endsMatcher (c : Char) : Bool := c = '\x00' ∨ c = ';'

def push (p : PS) (x : St) : PS := { p with st := x :: p.st }

/-- `assignLastStringMatch` (:108-122): the string `[cur, next)` (1..maxSize chars). -/
def assignStr (s : List Char) (p : PS) (maxSize : Nat) (nextState : St) : Option (PS × List Char) :=
  if p.next - p.cur = 0 ∨ p.next - p.cur > maxSize then none else
  let str := (s.drop p.cur).take (p.next - p.cur)
  if endsMatcher (at' s p.next) then some ({ push p .endMatcher with cur := p.next }, str)
  else some ({ push p nextState with cur := p.next + 1 }, str)

/-- `assignLastNumericMatch` (:124-139). -/
def assignNum (s : List Char) (p : PS) (nextState : St) : Option PS :=
  if p.next - p.cur = 0 then none else
  if endsMatcher (at' s p.next) then some { push p .endMatcher with cur := p.next }
  else some { push p nextState with cur := p.next + 1 }

/-- `currentSubSpec = currentNumber`: `long long` → `size_t` → `uint32_t`. -/
def toU32 (v : Int) : Nat := (v % 4294967296).toNat

/-- `pushMatcher` (:167-177): `!` makes `Xor(matcher, true)`. -/
def pushMatcher (p : PS) (m : M) : PS :=
  match p.st with
  | .negation :: rest => { p with st := rest, nodes := p.nodes ++ [.node .xor m ctrue] }
  | _ => { p with nodes := p.nodes ++ [m] }

/-- `buildMatchingTree` (:143-165): `And(n₁, … And(nₖ, Just(StartTime(ref 0))))`, the
lifetime from the `lifetime` attribute (condition / sporadic). -/
def build (binding : List Char) (nodes : List M) (attrs : List (List Char × List Char)) : InputSpec :=
  let lt := attrs.foldl (fun lt a =>
    if a.1 = "lifetime".toList ∧ a.2 = "condition".toList then Lifetime.condition
    else if a.1 = "lifetime".toList ∧ a.2 = "sporadic".toList then .sporadic else lt) Lifetime.timeframe
  ⟨binding, .tree (chain nodes), lt, attrs⟩

/-- One state of the `while` loop (:179-364). -/
def step (fixed : Bool) (s : List Char) (p : PS) : St → E
  | .string => .ok { p with next := (strpbrk s p.cur p.seps).getD s.length }
  | .number =>
    let (v, e) := strtoll s p.cur
    if e = p.cur then .error "Expected a number" else .ok { p with num := v, next := e }
  | .beginQuery => .ok (if at' s p.cur = '\x00' then push p .endQuery else push p .beginMatcher)
  | .beginMatcher =>
    .ok (push { p with nodes := [], attrs := [], binding := none, origin := none, desc := none,
                       sub := none, tmod := none, key := none, value := none } .beginBinding)
  | .beginBinding => .ok { push (push p .endBinding) .string with seps := ":/;,".toList }
  | .endBinding =>
    let c := at' s p.next
    if c = '\x00' ∨ c = '/' ∨ c = ';' then .ok (push p .endOrigin)
    else if p.next - p.cur = 0 then .error "empty binding string"
    else .ok { push p .beginOrigin with binding := some ((s.drop p.cur).take (p.next - p.cur)), cur := p.next + 1 }
  | .beginOrigin => .ok { push (push p .endOrigin) .string with seps := "/;?".toList }
  | .endOrigin =>
    let c := at' s p.next
    let ns := if c = '/' then some St.beginDescription else if c = ';' then some .endMatcher
      else if c = '?' then some .beginAttributes else if c = '\x00' then some .endMatcher else none
    match ns with
    | none => .error "origin needs to be between 1 and 4 char long"
    | some ns => match assignStr s p 4 ns with
      | none => .error "origin needs to be between 1 and 4 char long"
      | some (p', o) => .ok { p' with origin := some o, nodes := p'.nodes ++ [lo o] }
  | .beginDescription => .ok { push (push p .endDescription) .string with seps := "/;?".toList }
  | .endDescription =>
    let c := at' s p.next
    let ns := if c = '/' then some St.beginSubspec else if c = ';' then some .endMatcher
      else if c = '?' then some .beginAttributes else if c = '\x00' then some .endMatcher else none
    match ns with
    | none => .error "description needs to be between 1 and 16 char long"
    | some ns => match assignStr s p 16 ns with
      | none => .error "description needs to be between 1 and 16 char long"
      | some (p', d) => .ok { p' with desc := some d, nodes := p'.nodes ++ [ld d] }
  | .beginSubspec =>
    -- checkModifier(IN_END_SUBSPEC, "!") (:87-101), then token(IN_NUMBER, ";%?")
    let neg := if fixed then at' s p.cur = '!' else (strpbrk s p.cur ['!']).isSome
    let p := if neg then { push p .negation with cur := p.cur + 1, next := p.cur + 1 } else p
    .ok { push (push p .endSubspec) .number with seps := ";%?".toList }
  | .endSubspec =>
    let c := at' s p.next
    let ns := if c = '%' then some St.beginTimemodulo else if c = '?' then some .beginAttributes
      else if c = ';' then some .endMatcher else if c = '\x00' then some .endMatcher else none
    match ns with
    | none => .error "Expected a number"
    | some ns => match assignNum s p ns with
      | none => .error "Expected a number"
      | some p' =>
        -- backup = states.back(); pop; pushMatcher(Sub); push backup (:280-283)
        match p'.st with
        | b :: rest =>
          let q := pushMatcher { p' with st := rest, sub := some (toU32 p'.num) } (ls (toU32 p'.num))
          .ok (push q b)
        | [] => .error "unreachable"
  | .beginTimemodulo => .ok { push (push p .endTimemodulo) .number with seps := ";?".toList }
  | .endTimemodulo =>
    match assignNum s p .error with
    | none => .error "number expected"
    | some p' => match p'.st with
      | .error :: _ => .error ""
      | _ => .ok { p' with tmod := some (toU32 p.num) }
  | .endMatcher =>
    if at' s p.cur = ';' ∧ at' s (p.cur + 1) = '\x00' then .error "Remove trailing ;" else
    let r := build (p.binding.getD (p.origin.getD [])) p.nodes p.attrs
    let p := { p with result := p.result ++ [r] }
    if at' s p.cur = '\x00' then .ok (push p .endQuery)
    else if at' s p.cur = ';' then .ok { push p .beginMatcher with cur := p.cur + 1 }
    else .error "Unexpected character"
  | .beginAttributes => .ok (push p .beginKey)
  | .beginKey => .ok { push (push p .endKey) .string with seps := ['='] }
  | .endKey =>
    if at' s p.next = '=' then
      match assignStr s p 1000 .beginValue with
      | none => .error "key"
      | some (p', k) => .ok { p' with key := some k }
    else .error "missing value for attribute key"
  | .beginValue => .ok { push (push p .endValue) .string with seps := ['&', ';'] }
  | .endValue =>
    let c := at' s p.next
    let ns := if c = '&' then some St.beginKey else if c = ';' ∨ c = '\x00' then some .endAttributes else none
    match ns with
    | none => .error "missing value for string value"
    | some ns => match assignStr s p 1000 ns with
      | none => .error "value"
      | some (p', v) => .ok { p' with value := some v, attrs := p'.attrs ++ [(p.key.getD [], v)] }
  | .endAttributes => .ok (push p .endMatcher)
  | .negation => .error "property modifiers should have been handled before when inserting previous matcher"
  | .error => .error "Parse error"
  | .endQuery => .ok p

def loop (fixed : Bool) (s : List Char) : Nat → PS → Except String (List InputSpec)
  | 0, _ => .error "fuel"
  | fuel + 1, p =>
    match p.st with
    | [] => .ok p.result
    | x :: rest =>
      match step fixed s { p with st := rest } x with
      | .error e => .error e
      | .ok p' => loop fixed s fuel p'

/-- `DataDescriptorQueryBuilder::parse(config)`; `fixed` = with `*cur == '!'`. -/
def parseWith (fixed : Bool) (q : String) : Except String (List InputSpec) :=
  loop fixed q.toList (40 * (q.length + 4)) { st := [.beginQuery] }

def parse := parseWith false
def parseFixed := parseWith true

def ok? (r : Except String (List InputSpec)) : Bool := match r with | .ok _ => true | .error _ => false
def specs (r : Except String (List InputSpec)) : List InputSpec := match r with | .ok l => l | .error _ => []
def spec0 (q : String) : InputSpec := (specs (parse q)).headD ⟨[], .tree cfalse, .timeframe, []⟩

/-- `DataSpecUtils::asConcreteDataTypeMatcher(InputSpec)` (DataSpecUtils.cxx:437-451); `none` = throws. -/
def asCDTM (i : InputSpec) : Option CDTM :=
  match i.matcher with
  | .concrete c => some ⟨c.origin, c.description⟩
  | .tree m =>
    let st := extractInfo m
    if st.hasUniqueOrigin ∧ st.hasUniqueDescription then
      match st.origin, st.description with
      | some o, some d => some ⟨o, d⟩
      | _, _ => none
    else none

/-! ## Replays: test_DataDescriptorQueryBuilder, test_DataDescriptorMatcher (DataQuery*) -/

def tpcClusters (s : Nat) := cdm "TPC" "CLUSTERS" s

#guard (specs (parse "A:TPC/CLUSTERS/1;B:ITS/CLUSTERS/1")).length == 2
#guard matchIC (spec0 "A:TPC/CLUSTERS/1;B:ITS/CLUSTERS/1") (tpcClusters 1)
#guard !matchIC (spec0 "A:TPC/CLUSTERS/1;B:ITS/CLUSTERS/1") (tpcClusters 2)
#guard matchIC ((specs (parse "A:TPC/CLUSTERS/1;B:ITS/CLUSTERS/1")).getD 1 (spec0 "")) (cdm "ITS" "CLUSTERS" 1)
#guard !matchIC (spec0 "A:TPC/CLUSTERS/!1;B:ITS/CLUSTERS/1") (tpcClusters 1)
#guard matchIC (spec0 "A:TPC/CLUSTERS/!1;B:ITS/CLUSTERS/1") (tpcClusters 2)
#guard matchIC ((specs (parse "A:TPC/CLUSTERS/!1;B:ITS/CLUSTERS/1")).getD 1 (spec0 "")) (cdm "ITS" "CLUSTERS" 1)

-- TestDataDescriptorQueryBuilder: throws / does not throw
#guard ["", "x:TST", "x:TST/A1", "x:TST/A1/0", "x:TST/A1/0%1", "x:TST/A1/0%1;x:TST/A2", "x:TST/A1/0xccdb"].all
  (fun q => ok? (parse q))
#guard [":", "x:", "x:bacjasbjkca", "x:TST/", "x:TST/cdjancajncjancjkancjkadncancnacaklmcak", "x:TST/A1/",
  "x:TST/A1/a0", "x:TST/A1/0%", "x:TST/A1/0%oabdian", "x:TST/A1/0%1;:", "x:TST/A1/0%1;",
  "x:TST/A1/0?lifetime=", "x:TST/A1/0?"].all (fun q => !ok? (parse q))
-- result0: (and origin:TST (and description:A1 (and subSpec:77 (just startTime:$0))))
#guard (spec0 "x:TST/A1/77").matcher == .tree (ddmConcrete (cdm "TST" "A1" 77))
#guard (spec0 "x:TST/A1/77").binding == "x".toList
#guard (specs (parse "x:TST/A1/0%1;y:TST/A2")).length == 2
#guard (spec0 "x:TST/A1/0?lifetime=condition").lifetime == .condition
#guard (spec0 "x:TST/A1/0?key=value&key2=value2").metadata.length == 2
#guard (spec0 "x:TST/A1/0?lifetime=condition&ccdb-path=GLO/Config/GRPECS&key3=value3").metadata ==
  [("lifetime".toList, "condition".toList), ("ccdb-path".toList, "GLO/Config/GRPECS".toList), ("key3".toList, "value3".toList)]
#guard (spec0 "x:TST/A1/0?lifetime=sporadic&ccdb-path=GLO/Config/GRPECS&key3=value3").lifetime == .sporadic
-- DataQueryNoBinding
#guard (spec0 "TST/A1").binding == "TST".toList
#guard asCDTM (spec0 "TST/A1") == some (cdtm "TST" "A1")
#guard (spec0 "TST").binding == "TST".toList
#guard ((specs (parse "TST;x:FOO/BAR")).map (·.binding)) == ["TST".toList, "x".toList]
-- DataQueryLifetime
#guard ["x:TST/A1?lifetime=timeframe", "x:TST/A1?lifetime=sporadic", "x:TST/A1?lifetime=condition",
  "x:TST/A1/1?lifetime=timeframe", "x:TST/A1/2?lifetime=sporadic"].map (fun q => (spec0 q).lifetime) ==
  [.timeframe, .sporadic, .condition, .timeframe, .sporadic]
#guard asCDTM (spec0 "noiseMap:TRD/NOISEMAP?lifetime=condition&ccdb-path=TRD/Calib/NoiseMapMCM") == some (cdtm "TRD" "NOISEMAP")
-- the fixed parser passes the same tests
#guard ["", "x:TST", "x:TST/A1", "x:TST/A1/0", "x:TST/A1/0%1", "x:TST/A1/0%1;x:TST/A2", "x:TST/A1/0xccdb"].all
  (fun q => ok? (parseFixed q))
#guard [":", "x:", "x:TST/", "x:TST/A1/", "x:TST/A1/a0", "x:TST/A1/0%", "x:TST/A1/0%1;", "x:TST/A1/0?"].all
  (fun q => !ok? (parseFixed q))
#guard (specs (parseFixed "A:TPC/CLUSTERS/!1;B:ITS/CLUSTERS/1")).map (fun i => matchIC i (tpcClusters 1)) == [false, false]

/-! ## Finding Q1: `strpbrk(cur, "!")` (:89) sees a `!` anywhere later in the string -/

/-- The first query `TST/A/12` is parsed as `NOT(subspec == 2)` because the second query
has a `!`: it now matches every `TST/A` subspec except 2 (e.g. `TST/A/5`), instead of only 12. -/
theorem strpbrk_corrupts :
    (spec0 "a:TST/A/12;b:TST/B/!3").matcher =
      .tree (chain [lo "TST".toList, ld "A".toList, .node .xor (ls 2) ctrue]) ∧
    matchIC (spec0 "a:TST/A/12;b:TST/B/!3") (cdm "TST" "A" 5) = true ∧
    matchIC (spec0 "a:TST/A/12;b:TST/B/!3") (cdm "TST" "A" 2) = false ∧
    matchIC (spec0 "a:TST/A/12;b:TST/B/!3") (cdm "TST" "A" 12) = true := by decide

/-- With the fix the first query is `subspec == 12`. -/
theorem strpbrk_fixed :
    (specs (parseFixed "a:TST/A/12;b:TST/B/!3")).map (·.matcher) =
      [.tree (chain [lo "TST".toList, ld "A".toList, ls 12]),
       .tree (chain [lo "TST".toList, ld "B".toList, .node .xor (ls 3) ctrue])] := by decide

/-- The survey's example `a:TPC/X/10;b:ITS/Y/!2`: query a becomes `NOT(subspec == 0)`. -/
theorem strpbrk_survey :
    (spec0 "a:TPC/X/10;b:ITS/Y/!2").matcher =
      .tree (chain [lo "TPC".toList, ld "X".toList, .node .xor (ls 0) ctrue]) := by decide

/-- A one-digit subspec before a later `!` makes the whole parse throw. -/
theorem strpbrk_throws :
    ok? (parse "a:TST/A/1;b:TST/B/!2") = false ∧ ok? (parseFixed "a:TST/A/1;b:TST/B/!2") = true := by decide

/-- A `!` in an attribute value does the same to the subspec of its own query. -/
theorem strpbrk_attr :
    (spec0 "x:TST/A/10?ccdb-path=A!B").matcher =
      .tree (chain [lo "TST".toList, ld "A".toList, .node .xor (ls 0) ctrue]) := by decide

/-! ## Finding: `DataSpecUtils::includes` ignores the negation -/

/-- `includes("TST/A/!1", "TST/A/1")` is true (DataSpecUtils.cxx:790-794: the left tree's
info has no subspec because the walk stops at the Xor), though no header matched by the
right one is matched by the left one. Fixed on dev by #16360 (3504e7a8dbca): `IncludesPR.pr_fixed`. -/
theorem includes_ignores_not :
    includes (spec0 "x:TST/A/!1") (spec0 "y:TST/A/1") = true ∧
    matchIC (spec0 "y:TST/A/1") (cdm "TST" "A" 1) = true ∧
    matchIC (spec0 "x:TST/A/!1") (cdm "TST" "A" 1) = false := by decide

/-! ## Replays: unittest_DataSpecUtils "Includes" -/

def cI1 : InputSpec := ⟨"binding".toList, .concrete (cdm "TSET" "FOOO" 1), .timeframe, []⟩
def cI2 : InputSpec := ⟨"binding".toList, .concrete (cdm "TSET" "BAAAR" 1), .timeframe, []⟩
def wI1 : InputSpec := ⟨"binding".toList, .tree (ddmType (cdtm "TSET" "FOOO")), .timeframe, []⟩
def wI2 : InputSpec := ⟨"binding".toList, .tree (ddmType (cdtm "TSET" "BAAAR")), .timeframe, []⟩

#guard includes wI1 cI1 && !includes wI1 cI2 && !includes cI1 wI1 && !includes cI2 wI1
#guard includes cI1 cI1 && !includes cI1 cI2 && !includes cI2 cI1
#guard includes wI1 wI1 && !includes wI1 wI2 && !includes wI2 wI1

end DPL.Data.Query
