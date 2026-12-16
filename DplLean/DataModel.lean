/-!
# The O2 / DPL data model: headers, specs, matchers (O2 remote/dev 10d9842c85ca)

C++ copies (read-only) are in ~/src/data/datamodel-20261211/src/.  Every definition
cites the C++ it models.

## Abstractions
* Byte strings (`DataOrigin` = 4 bytes, `DataDescription` = 16 bytes,
  `Descriptor<N>` in DataHeader.h) are `List Char` of length `N`; a matcher's
  `std::string` is a `List Char` without the terminating NUL; reading past the end
  of a list gives `'\x00'` (the C string terminator).
* Integers are `Nat`; the 32-bit `subSpecification` is a `Nat` (`< 2^32` where it matters).
* The header stack (`o2::header::Stack`, Stack.h) is the list of its headers in order;
  `o2::header::get<T*>` is "the first header of type T" — on a stack with
  `headerSize ≥ 32` that is what `MultipartStack.getT_stack` proves the byte walk does.
* Payloads, FairMQ, `flagsNextHeader` / `headerSize` layout (see Multipart*.lean) are
  left out here.

## On remote/dev 73f2b83c8f62
Two of the functions modelled here changed on dev since; both models are kept:
* `DataDescriptorMatcher::match`: #16352 (f28ca846483c) checks the headers of the right
  child too (finding M4). `eval` is the code before (its `nullDeref` is no longer
  reachable on dev), `MatchFix.evalFix` the code on dev; they agree wherever `eval` does
  not return `nullDeref` (`evalFix_agree`).
* `extractMatcherInfo`: #16343 (0c22ed2a901e) is the revised walker `extractFix` below;
  `extractInfo` is the code before.

## On remote/dev ed96b9425bee
#16360 (8da2545d0085, 3504e7a8dbca) changed two more; both models are kept:
* `DataSpecUtils::match(InputSpec, ConcreteDataTypeMatcher)` answers false for a tree with
  a literal subspec leaf (finding M1). `matchIT` (and `matchIO` on a type output) is the
  code before, `MatchFix.matchITFix` the code on dev; it only turns answers to false
  (`matchITFix_le`) and agrees on trees without a subspec leaf (`matchITFix_exact`).
* `DataSpecUtils::includes`: a left tree whose info has an error includes nothing (M3).
  `includes` is the code before (over `extractInfo`), `IncludesPR.includesV true` the code
  on dev (`pr_sound`, `pr_le_dev`).
-/

namespace DPL.Data

/-! ## Byte strings -/

/-- `Descriptor<N>(const char*)` (DataHeader.h, `Descriptor` ctor via `String2`): the
first `N` chars of the string, zero padded. -/
def mkDesc (n : Nat) (s : List Char) : List Char :=
  (s.take n) ++ List.replicate (n - (s.take n).length) '\x00'

/-- A descriptor as the framework writes it: length `N`, nothing but NULs after the first NUL. -/
def Canonical (n : Nat) (d : List Char) : Prop :=
  d.length = n ∧ ∀ i j, i < j → j < n → d.getD i 'a' = '\x00' → d.getD j 'a' = '\x00'

/-- `strncmp(a, b, n) == 0` on NUL-terminated strings: compares up to `n` chars and
stops at the first NUL common to both. Reading past a list gives `'\x00'`. -/
def strnEq : Nat → List Char → List Char → Bool
  | 0, _, _ => true
  | n + 1, a, b =>
    let x := a.headD '\x00'
    let y := b.headD '\x00'
    x == y && (x == '\x00' || strnEq n a.tail b.tail)

/-- `std::string(desc.str, strnlen(desc.str, N))`, i.e. `Descriptor::as<std::string>()`
(DataHeader.h) and the `strnlen` copies in DataDescriptorMatcher.cxx:81,97. -/
def cstr (d : List Char) : List Char := d.takeWhile (· ≠ '\x00')

/-! ## Headers (DataFormats/Headers/include/Headers/DataHeader.h, Framework DataProcessingHeader.h) -/

/-- `o2::header::DataHeader` (DataHeader.h `struct DataHeader : public BaseHeader`):
the BaseHeader fields that matter for routing are in `BaseHeader` below; the
DataHeader-specific fields are all here. -/
structure DataHeader where
  dataDescription : List Char       -- DataDescription, 16 bytes
  dataOrigin : List Char            -- DataOrigin, 4 bytes
  splitPayloadParts : Nat := 1
  payloadSerializationMethod : Nat := 0
  subSpecification : Nat := 0       -- uint32_t
  splitPayloadIndex : Nat := 0
  payloadSize : Nat := 0
  firstTForbit : Nat := 0
  tfCounter : Nat := 0
  runNumber : Nat := 0
  deriving DecidableEq, Repr

/-- `o2::framework::DataProcessingHeader` (DataProcessingHeader.h): `startTime`
(the timeslice), `duration`, `creation`, and `flagsDerivedHeader` (KEEP_AT_EOS_FLAG). -/
structure DPH where
  startTime : Nat
  duration : Nat := 0
  creation : Nat := 0
  keepAtEos : Bool := false
  deriving DecidableEq, Repr

/-- One header of a stack, identified by its `BaseHeader::description`
("DataHead", "DataProc", anything else). -/
inductive Hdr where
  | dh (h : DataHeader)
  | dph (p : DPH)
  | other (descr : Nat)
  deriving DecidableEq, Repr

/-- `o2::header::Stack` (Stack.h): the headers in order. -/
abbrev Stack := List Hdr

/-- `o2::header::get<DataHeader*>(stack)`: the first DataHeader, or nullptr. -/
def getDH : Stack → Option DataHeader
  | [] => none
  | .dh h :: _ => some h
  | _ :: s => getDH s

/-- `o2::header::get<DataProcessingHeader*>(stack)`. -/
def getDPH : Stack → Option DPH
  | [] => none
  | .dph p :: _ => some p
  | _ :: s => getDPH s

/-- The usual stack of a DPL message: `Stack{DataHeader, DataProcessingHeader}`. -/
def stk (h : DataHeader) (p : DPH) : Stack := [.dh h, .dph p]

/-- A DataHeader as built by `DataHeader{"DESC", "ORIG", subSpec}` in the tests. -/
def hdr (desc orig : String) (sub : Nat) : DataHeader :=
  { dataDescription := mkDesc 16 desc.toList, dataOrigin := mkDesc 4 orig.toList, subSpecification := sub }

/-! ## Lifetime (Framework/Core/include/Framework/Lifetime.h) -/

/-- `enum struct Lifetime` (Lifetime.h), in declaration order. -/
inductive Lifetime where
  | timeframe | condition | qa | transient | timer | enumeration | signal | optional
  | outOfBand | sporadic
  deriving DecidableEq, Repr

/-! ## Concrete matchers and OutputSpec (ConcreteDataMatcher.h, OutputSpec.h) -/

/-- `ConcreteDataMatcher`: `operator==` compares origin, description (full descriptor
bytes) and subSpec. -/
structure CDM where
  origin : List Char
  description : List Char
  subSpec : Nat
  deriving DecidableEq, Repr

/-- `ConcreteDataTypeMatcher`. -/
structure CDTM where
  origin : List Char
  description : List Char
  deriving DecidableEq, Repr

def cdm (orig desc : String) (sub : Nat) : CDM := ⟨mkDesc 4 orig.toList, mkDesc 16 desc.toList, sub⟩
def cdtm (orig desc : String) : CDTM := ⟨mkDesc 4 orig.toList, mkDesc 16 desc.toList⟩

/-- `OutputSpec::matcher` is `std::variant<ConcreteDataMatcher, ConcreteDataTypeMatcher>`. -/
inductive OMatcher where
  | concrete (c : CDM)
  | type (t : CDTM)
  deriving DecidableEq, Repr

structure OutputSpec where
  binding : List Char := []
  matcher : OMatcher
  lifetime : Lifetime := .timeframe
  deriving DecidableEq, Repr

/-! ## DataDescriptorMatcher trees (DataDescriptorMatcher.h / .cxx) -/

/-- `ValueHolder<T>::mValue : std::variant<T, ContextRef>`. -/
inductive Val (α : Type) where
  | lit (a : α)
  | ref (k : Nat)
  deriving DecidableEq, Repr

/-- The leaf alternatives of `data_matcher::Node`. -/
inductive Leaf where
  | origin (v : Val (List Char))
  | desc (v : Val (List Char))
  | sub (v : Val Nat)
  /-- `StartTimeValueMatcher(v, scale)` -/
  | start (v : Val Nat) (scale : Nat)
  | const (b : Bool)
  deriving DecidableEq, Repr

/-- `DataDescriptorMatcher::Op`. -/
inductive MOp where
  | just | not | or | and | xor
  deriving DecidableEq, Repr

/-- `data_matcher::Node`: a leaf or `std::unique_ptr<DataDescriptorMatcher>` (`node`).
A `DataDescriptorMatcher` itself is a `node`. A null unique_ptr (moved-from) is not
represented. -/
inductive M where
  | leaf (l : Leaf)
  | node (op : MOp) (l r : M)
  deriving DecidableEq, Repr

/-- `InputSpec::matcher` is `std::variant<ConcreteDataMatcher, DataDescriptorMatcher>`. -/
inductive IMatcher where
  | concrete (c : CDM)
  | tree (m : M)
  deriving DecidableEq, Repr

/-- `InputSpec` (InputSpec.h): binding, matcher, lifetime, metadata (key/value strings). -/
structure InputSpec where
  binding : List Char
  matcher : IMatcher
  lifetime : Lifetime := .timeframe
  metadata : List (List Char × List Char) := []
  deriving DecidableEq, Repr

/-! ## VariableContext (DataDescriptorMatcher.h/.cxx) -/

/-- `ContextElement::Value = std::variant<uint32_t, uint64_t, std::string, None>`. -/
inductive CV where
  | none
  | u32 (n : Nat)
  | u64 (n : Nat)
  | str (s : List Char)
  deriving DecidableEq, Repr

/-- `VariableContext`: the committed elements and the pending updates (`mUpdates`,
`mPerformedUpdates`). The fixed capacities (16 elements, 16 updates) are not modelled. -/
structure Ctx where
  elems : Nat → CV := fun _ => .none
  ups : List (Nat × CV) := []

namespace Ctx

/-- `VariableContext::get`: the first pending update for `pos`, else the element. -/
def get (c : Ctx) (pos : Nat) : CV :=
  match c.ups.find? (·.1 == pos) with
  | some u => u.2
  | none => c.elems pos

/-- `VariableContext::put`: append an update. -/
def put (c : Ctx) (pos : Nat) (v : CV) : Ctx := { c with ups := c.ups ++ [(pos, v)] }

/-- `VariableContext::commit`: apply the updates in order. -/
def commit (c : Ctx) : Ctx :=
  { elems := c.ups.foldl (fun e u => fun k => if k = u.1 then u.2 else e k) c.elems, ups := [] }

/-- `VariableContext::discard` (DataDescriptorMatcher.inc): drop the pending updates. -/
def discard (c : Ctx) : Ctx := { c with ups := [] }

/-- `VariableContext::reset` (= `TimesliceIndex::markAsInvalid`): every element None. -/
def reset : Ctx := {}

/-- A valid slot's context as `TimesliceIndex::associate` or a successful standard
match leaves it: `startTime` committed at position 0. -/
def at0 (t : Nat) : Ctx := { elems := fun k => if k = 0 then .u64 t else .none }

end Ctx

/-! ## Matching (DataDescriptorMatcher.cxx) -/

/-- What can go wrong when matching. -/
inductive Err where
  /-- `throw runtime_error("Cannot find DataHeader")` / `"Cannot find DataProcessingHeader"`
  (left child, DataDescriptorMatcher.cxx:279,285,291,302) -/
  | noHeader
  /-- `*dh` with `dh == nullptr` (right child, :324-338, and the DataHeader of a
  StartTimeValueMatcher, :299/:304): undefined behaviour -/
  | nullDeref
  deriving DecidableEq, Repr

abbrev R := Except Err (Bool × Ctx)

/-- `OriginValueMatcher::match` / `DescriptionValueMatcher::match`
(DataDescriptorMatcher.cxx:74-104): a literal compares with `strncmp(.., N)`; a
`ContextRef` compares with the string in the variable if there is one, otherwise binds
the variable (`put`) to the header's string and matches. -/
def strLeaf (n : Nat) (v : Val (List Char)) (field : List Char) (c : Ctx) : Bool × Ctx :=
  match v with
  | .lit s => (strnEq n field s, c)
  | .ref k =>
    match c.get k with
    | .str s => (strnEq n field s, c)
    | _ => (true, c.put k (.str (cstr field)))

/-- `SubSpecificationTypeValueMatcher::match` (:106-119). -/
def subLeaf (v : Val Nat) (h : DataHeader) (c : Ctx) : Bool × Ctx :=
  match v with
  | .lit x => (h.subSpecification == x, c)
  | .ref k =>
    match c.get k with
    | .u32 x => (h.subSpecification == x, c)
    | _ => (true, c.put k (.u32 h.subSpecification))

/-- `StartTimeValueMatcher::match` (:124-145): compares `startTime / scale`; when binding
it also puts creation (12), runNumber (13), tfCounter (14), firstTForbit (15). -/
def startLeaf (v : Val Nat) (scale : Nat) (h : DataHeader) (p : DPH) (c : Ctx) : Bool × Ctx :=
  match v with
  | .lit x => (p.startTime / scale == x, c)
  | .ref k =>
    match c.get k with
    | .u64 x => (p.startTime / scale == x, c)
    | _ => (true, ((((c.put k (.u64 (p.startTime / scale))).put 12 (.u64 p.creation)).put 13
              (.u32 h.runNumber)).put 14 (.u32 h.tfCounter)).put 15 (.u32 h.firstTForbit))

/-- One leaf child of `DataDescriptorMatcher::match(char const*, ..)`. `left`: the left
child checks for a missing header and throws (:276-306); the right child does not
(:322-339) and dereferences null. -/
def evalLeaf (left : Bool) (l : Leaf) (s : Stack) (c : Ctx) : R :=
  let miss : Err := if left then .noHeader else .nullDeref
  match l with
  | .const b => .ok (b, c)
  | .origin v => match getDH s with
    | some h => .ok (strLeaf 4 v h.dataOrigin c)
    | none => .error miss
  | .desc v => match getDH s with
    | some h => .ok (strLeaf 16 v h.dataDescription c)
    | none => .error miss
  | .sub v => match getDH s with
    | some h => .ok (subLeaf v h c)
    | none => .error miss
  | .start v sc => match getDPH s with
    | none => .error miss
    | some p => match getDH s with
      | none => .error .nullDeref
      | some h => .ok (startLeaf v sc h p c)

/-- `Op::Or/And/Xor` on two values (:342-353). -/
def combine : MOp → Bool → Bool → Bool
  | .or, a, b => a || b
  | .and, a, b => a && b
  | .xor, a, b => a != b
  | .just, a, _ => a
  | .not, a, _ => !a

/-- `DataDescriptorMatcher::match(char const* d, VariableContext&)` (:245-355): evaluate
the left child; `And` with false / `Or` with true short-circuit; `Just` / `Not` look at
the left child only; otherwise evaluate the right child and combine.  A `leaf` at the
top stands for a lone leaf (only used as a child). -/
def eval (left : Bool) : M → Stack → Ctx → R
  | .leaf l, s, c => evalLeaf left l s c
  | .node op l r, s, c =>
    match eval true l s c with
    | .error e => .error e
    | .ok (lv, c1) =>
      if op = .and ∧ lv = false then .ok (false, c1)
      else if op = .or ∧ lv = true then .ok (true, c1)
      else if op = .just then .ok (lv, c1)
      else if op = .not then .ok (!lv, c1)
      else match eval false r s c1 with
        | .error e => .error e
        | .ok (rv, c2) => .ok (combine op lv rv, c2)

/-- `DataDescriptorMatcher::match(Stack const&, VariableContext&)`. -/
def mmatch (m : M) (s : Stack) (c : Ctx) : R := eval true m s c

/-- The result only (`false` on an exception; the callers below say when that matters). -/
def mres (m : M) (s : Stack) (c : Ctx) : Bool :=
  match mmatch m s c with
  | .ok (b, _) => b
  | .error _ => false

/-! ## The matchers the framework builds -/

def ST0 : M := .leaf (.start (.ref 0) 1)
def lo (s : List Char) : M := .leaf (.origin (.lit s))
def ld (s : List Char) : M := .leaf (.desc (.lit s))
def ls (n : Nat) : M := .leaf (.sub (.lit n))
def ctrue : M := .leaf (.const true)
/-- `ConstantValueMatcher{false}`: the default right child of a `DataDescriptorMatcher` (DataDescriptorMatcher.h ctor). -/
def cfalse : M := .leaf (.const false)

/-- `fromConcreteMatcher` (DataRelayerHelpers.cxx:24-38): what the relayer uses for a
ConcreteDataMatcher route: `And(StartTime(ref 0), And(Origin, And(Desc, Just(Sub))))`. -/
def fromConcrete (c : CDM) : M :=
  .node .and ST0 (.node .and (lo (cstr c.origin)) (.node .and (ld (cstr c.description)) (.node .just (ls c.subSpec) cfalse)))

/-- `DataSpecUtils::dataDescriptorMatcherFrom(ConcreteDataMatcher)` (DataSpecUtils.cxx:504-518):
`And(Origin, And(Desc, And(Sub, Just(StartTime(ref 0)))))`. -/
def ddmConcrete (c : CDM) : M :=
  .node .and (lo (cstr c.origin)) (.node .and (ld (cstr c.description)) (.node .and (ls c.subSpec) (.node .just ST0 cfalse)))

/-- `dataDescriptorMatcherFrom(ConcreteDataTypeMatcher)` (:520-531), the "type" or
subspec wildcard matcher: `And(Origin, And(Desc, Just(StartTime(ref 0))))`. -/
def ddmType (t : CDTM) : M :=
  .node .and (lo (cstr t.origin)) (.node .and (ld (cstr t.description)) (.node .just ST0 cfalse))

/-- `dataDescriptorMatcherFrom(DataOrigin)` (:533-549): origin only; the description and
the subspec are bound to variables 1 and 2 of the slot. -/
def ddmOrigin (o : List Char) : M :=
  .node .and (lo (cstr o)) (.node .and (.leaf (.desc (.ref 1)))
    (.node .and (.leaf (.sub (.ref 2))) (.node .just ST0 cfalse)))

/-- `createInputMatchers` (DataRelayerHelpers.cxx:57-71): the relayer's matcher for a route. -/
def routeMatcher : IMatcher → M
  | .concrete c => fromConcrete c
  | .tree m => m

/-- The `Stack{dh, DataProcessingHeader{0,0,0}}` that `DataDescriptorMatcher::match(ConcreteDataMatcher)`
builds (:203-215): a default DataHeader with the matcher's fields. -/
def probeHdr (c : CDM) : DataHeader :=
  { dataDescription := c.description, dataOrigin := c.origin, subSpecification := c.subSpec }

def probeDPH : DPH := ⟨0, 0, 0, false⟩

def probeStack (c : CDM) : Stack := stk (probeHdr c) probeDPH

/-! ## DataSpecUtils (DataSpecUtils.cxx) -/

/-- `DataSpecUtils::match(InputSpec const&, ConcreteDataMatcher const&)` (:229-239). -/
def matchIC (i : InputSpec) (t : CDM) : Bool :=
  match i.matcher with
  | .concrete c => c == t
  | .tree m => mres m (probeStack t) Ctx.reset

/-- `DataSpecUtils::match(InputSpec const&, ConcreteDataTypeMatcher const&)` (:207-227):
a concrete input never matches a type; a tree is probed with subspec `0xffffffff`. The code
before #16360; on dev it is `matchITFix` (MatchFix). -/
def matchIT (i : InputSpec) (t : CDTM) : Bool :=
  match i.matcher with
  | .concrete _ => false
  | .tree m => mres m (probeStack ⟨t.origin, t.description, 0xffffffff⟩) Ctx.reset

/-- `DataSpecUtils::match(InputSpec const&, OutputSpec const&)` (:268-274). -/
def matchIO (i : InputSpec) (o : OutputSpec) : Bool :=
  match o.matcher with
  | .concrete c => matchIC i c
  | .type t => matchIT i t

/-- `DataSpecUtils::match(OutputSpec const&, ConcreteDataMatcher const&)` (:241-252). -/
def matchOC (o : OutputSpec) (t : CDM) : Bool :=
  match o.matcher with
  | .concrete c => c == t
  | .type ty => ty.origin == t.origin && ty.description == t.description

/-- `DataSpecUtils::validate(InputSpec const&)` (:182-195): binding non empty and, for a
concrete matcher, origin and description neither empty nor Invalid. -/
def validateI (i : InputSpec) : Bool :=
  !i.binding.isEmpty &&
  match i.matcher with
  | .concrete c => c.description != mkDesc 16 [] && c.description != mkDesc 16 "INVALID_DESC".toList &&
                   c.origin != mkDesc 4 [] && c.origin != mkDesc 4 "NIL".toList
  | .tree _ => true

/-! ### extractMatcherInfo (DataSpecUtils.cxx:305-392) and the walker (DataMatcherWalker.h)

The code before #16343 (on remote/dev up to e0117406d359); on dev since 73f2b83c8f62 it is
`extractFix` (next section). -/

/-- `MatcherInfo` (:305-316). `origin/description` stay "Invalid" (`none`) unless unique. -/
structure Info where
  origin : Option (List Char) := none
  description : Option (List Char) := none
  subSpec : Nat := 0
  hasOrigin : Bool := false
  hasDescription : Bool := false
  hasSubSpec : Bool := false
  hasUniqueOrigin : Bool := false
  hasUniqueDescription : Bool := false
  hasUniqueSubSpec : Bool := false
  hasError : Bool := false
  deriving DecidableEq, Repr

/-- The leaf walker of `extractMatcherInfo` (:340-389). Note `:351` sets
`hasError = false` on a second origin, where description (`:365`) and subspec (`:378`)
set it to `true`. -/
def infoLeaf (st : Info) : Leaf → Info
  | .origin v =>
    if st.hasOrigin then { st with hasError := false } else
    match v with
    | .lit s => { st with hasOrigin := true, origin := some (mkDesc 4 s), hasUniqueOrigin := true }
    | .ref _ => { st with hasOrigin := true, hasUniqueOrigin := false }
  | .desc v =>
    if st.hasDescription then { st with hasError := true } else
    match v with
    | .lit s => { st with hasDescription := true, description := some (mkDesc 16 s), hasUniqueDescription := true }
    | .ref _ => { st with hasDescription := true, hasUniqueDescription := false }
  | .sub v =>
    if st.hasSubSpec then { st with hasError := true } else
    match v with
    | .lit n => { st with hasSubSpec := true, subSpec := n, hasUniqueSubSpec := true }
    | .ref _ => { st with hasSubSpec := true, hasUniqueSubSpec := false }
  | _ => st

/-- `DataMatcherWalker::walk` with the node walker of `extractMatcherInfo` (:323-338):
an explicit stack of nodes; at a node the walker answers VisitNone after an error or on
Or/Xor (setting the error), VisitLeft on Just/Not, VisitBoth otherwise; the right child
is handled before the left one: a leaf child is walked at once, a subtree is pushed. -/
def walkInfo : Nat → List M → Info → Info
  | 0, _, st => st
  | _, [], st => st
  | fuel + 1, m :: rest, st =>
    match m with
    | .leaf l => walkInfo fuel rest (infoLeaf st l)
    | .node op l r =>
      if st.hasError then walkInfo fuel rest st
      else if op = .or ∨ op = .xor then walkInfo fuel rest { st with hasError := true }
      else
        let visitRight := !(op = .just ∨ op = .not)
        -- right child first
        let (st, stack) := if visitRight then
            match r with
            | .leaf l => (infoLeaf st l, rest)
            | t => (st, t :: rest)
          else (st, rest)
        let (st, stack) := match l with
            | .leaf l => (infoLeaf st l, stack)
            | t => (st, t :: stack)
        walkInfo fuel stack st

def msize : M → Nat
  | .leaf _ => 1
  | .node _ l r => msize l + msize r + 1

def extractInfo (m : M) : Info := walkInfo (2 * msize m + 2) [m] {}

/-- `DataSpecUtils::asConcreteOrigin(InputSpec)` (:453-467); `none` = throws. -/
def asConcreteOrigin (i : InputSpec) : Option (List Char) :=
  match i.matcher with
  | .concrete c => some c.origin
  | .tree m => let st := extractInfo m; if st.hasUniqueOrigin then st.origin else none

/-! ### extractMatcherInfo as revised by O2 #16343 (on dev)

The revised leaf walker (DataSpecUtils.cxx `extractMatcherInfo`, `pin`, at O2 #16343, b893160489b2,
merged unchanged as 0c22ed2a901e; DataSpecUtils.cxx:318-390 at remote/dev 73f2b83c8f62):
leaves of one kind are ANDed; a literal pins the value, a second, different literal is a
conflict (`conflicts[i]`, `hasError`, no unique value) that no later leaf undoes; a
`ContextRef` (a wildcard, or a variable bound by the message) sets `hasOrigin` and pins
nothing. The node walker no longer stops at an error, and does not enter a `Not`. -/

/-- What the revised walker knows of one kind of value: no literal (`hasUnique* = false`,
`conflicts[i] = false`), one value (`hasUnique* = true`), or two different ones
(`conflicts[i] = true`). -/
inductive Pin (α : Type) where
  | none
  | one (a : α)
  | many
  deriving DecidableEq, Repr

/-- `pin(value, unique, conflict, v)` of the revised `extractMatcherInfo`. -/
def Pin.add {α : Type} [DecidableEq α] : Pin α → α → Pin α
  | .none, v => .one v
  | .one a, v => if a = v then .one a else .many
  | .many, _ => .many

/-- `MatcherInfo` as the revised walker fills it; `orErr` is the `hasError` an Or / Xor sets. -/
structure InfoFix where
  hasOrigin : Bool := false
  hasDescription : Bool := false
  hasSubSpec : Bool := false
  origin : Pin (List Char) := .none
  description : Pin (List Char) := .none
  subSpec : Pin Nat := .none
  orErr : Bool := false
  deriving DecidableEq, Repr

/-- `MatcherInfo::hasError`. -/
def InfoFix.hasError (st : InfoFix) : Bool :=
  st.orErr || st.origin == .many || st.description == .many || st.subSpec == .many

/-- `hasUniqueOrigin ? origin : none`. -/
def InfoFix.uniqueOrigin (st : InfoFix) : Option (List Char) :=
  match st.origin with
  | .one o => some o
  | _ => none

/-- The revised leaf walker. -/
def leafFix (st : InfoFix) : Leaf → InfoFix
  | .origin (.lit s) => { st with hasOrigin := true, origin := st.origin.add (mkDesc 4 s) }
  | .origin (.ref _) => { st with hasOrigin := true }
  | .desc (.lit s) => { st with hasDescription := true, description := st.description.add (mkDesc 16 s) }
  | .desc (.ref _) => { st with hasDescription := true }
  | .sub (.lit n) => { st with hasSubSpec := true, subSpec := st.subSpec.add n }
  | .sub (.ref _) => { st with hasSubSpec := true }
  | _ => st

/-- The revised walk: `DataMatcherWalker::walk` (as `walkInfo`) with a node walker that
answers VisitNone on Or / Xor (setting the error) and on Not, VisitLeft on Just,
VisitBoth otherwise, whatever the error so far. -/
def walkFix : Nat → List M → InfoFix → InfoFix
  | 0, _, st => st
  | _, [], st => st
  | fuel + 1, m :: rest, st =>
    match m with
    | .leaf l => walkFix fuel rest (leafFix st l)
    | .node op l r =>
      if op = .or ∨ op = .xor then walkFix fuel rest { st with orErr := true }
      else if op = .not then walkFix fuel rest st
      else
        let (st, stack) := if op ≠ .just then
            match r with
            | .leaf l => (leafFix st l, rest)
            | t => (st, t :: rest)
          else (st, rest)
        let (st, stack) := match l with
            | .leaf l => (leafFix st l, stack)
            | t => (st, t :: stack)
        walkFix fuel stack st

def extractFix (m : M) : InfoFix := walkFix (2 * msize m + 2) [m] {}

/-- `DataSpecUtils::includes(left, right)` (:776-801). The code before #16343 and #16360; on dev
it is `IncludesPR.includesV true`. -/
def includes (left right : InputSpec) : Bool :=
  match right.matcher with
  | .concrete rc => matchIC left rc
  | .tree rm =>
    let ri := extractInfo rm
    match left.matcher with
    | .concrete lc => ri.hasUniqueOrigin && ri.origin == some lc.origin &&
        ri.hasUniqueDescription && ri.description == some lc.description &&
        ri.hasUniqueSubSpec && ri.subSpec == lc.subSpec
    | .tree lm =>
      let li := extractInfo lm
      (!li.hasOrigin || (ri.hasOrigin && li.origin == ri.origin)) &&
      (!li.hasDescription || (ri.hasDescription && li.description == ri.description)) &&
      (!li.hasSubSpec || (ri.hasSubSpec && li.subSpec == ri.subSpec))

end DPL.Data
