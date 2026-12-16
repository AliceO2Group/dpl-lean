import DplLean.Routing

/-!
# Topology: `WorkflowHelpers::constructGraph` (Framework/Core/src/WorkflowHelpers.cxx:787-866)

Every output of every data processor is enumerated (`enumerateAvailableOutputs`), then for
each consumer and each of its inputs, in order: every *available* output that the input
matches (`DataSpecUtils::match(InputSpec, OutputSpec)`) gives an edge; the matched
outputs are replaced by a *forward* from this consumer; no match at all throws
"No matching output found" (`errorDueToMissingOutputFor`, :824-834).
Pipelining (`maxInputTimeslices`) is 1 here; `forwardedInputsInfo` is not kept.

* `topo_fed`: when `constructGraph` succeeds, every declared input — of any lifetime:
  Timer/Enumeration/Condition inputs are fed by the outputs `injectServiceDevices`
  (:254-346) adds to the clock / CCDB devices, Optional and Sporadic inputs get no
  exemption — has an edge from an output it matches.
* Finding T1 (`overlap_accepted`): two inputs of one processor that overlap are
  accepted; the second gets a *forward from the processor to itself*.  At run time the
  relayer gives every such message to the first (Routing.`overlap_goes_to_a`), so the
  second input never fills (Routing.`shadow_no_consume`). On dev since ed96b9425bee
  `constructGraph` still accepts it, but building the devices rejects an input which only
  accepts what an earlier input of the device accepts, for concrete and data-type
  matchers (`DeviceSpecHelpers::shadowedInputRoutes`, RouteOrder's `shadowedPairs`), as in
  `overlap_accepted`.

`matchIO` is DataModel's, whose type branch is the `matchIT` before #16360; on dev it is
`MatchFix.matchITFix`, which differs only for a tree input with a literal subspec leaf.
`topo_fed` is about the matches `constructGraph` makes, whatever `matchIO` answers, and the
traces match concrete outputs, or a concrete input against a type output, where the two agree.
-/

namespace DPL.Data.Topo

structure DPSpec where
  inputs : List InputSpec := []
  outputs : List OutputSpec := []

/-- `LogicalOutputInfo` (WorkflowHelpers.h): producer, global output index, forward. -/
structure LOI where
  spec : Nat
  uid : Nat
  forward : Bool
  deriving DecidableEq, Repr

/-- `DeviceConnectionEdge` (producer, consumer, outputGlobalIndex, consumerInputIndex, isForward). -/
structure Edge where
  producer : Nat
  consumer : Nat
  uid : Nat
  input : Nat
  forward : Bool
  deriving DecidableEq, Repr

/-- `enumerateAvailableOutputs` (:801-820). -/
def enumerate (w : List DPSpec) : List OutputSpec × List LOI :=
  (w.zipIdx).foldl (fun (acc : List OutputSpec × List LOI) (x : DPSpec × Nat) =>
    x.1.outputs.foldl (fun (acc : List OutputSpec × List LOI) o =>
      (acc.1 ++ [o], acc.2 ++ [⟨x.2, acc.1.length, false⟩])) acc) ([], [])

def defaultOut : OutputSpec := ⟨[], .concrete ⟨[], [], 0⟩, .timeframe⟩

/-- The body of the input loop (:843-863), for input `ii` of consumer `c`. -/
def inputLoop (outs : List OutputSpec) (c : Nat) : List (InputSpec × Nat) → List LOI → List Edge →
    Except String (List LOI × List Edge)
  | [], av, es => .ok (av, es)
  | (inp, ii) :: rest, av, es =>
    let m := fun (info : LOI) => matchIO inp (outs.getD info.uid defaultOut)
    let hits := av.filter m
    if hits = [] then .error "No matching output found"
    else inputLoop outs c rest (av.filter (fun i => !m i) ++ hits.map (fun i => ⟨c, i.uid, true⟩))
      (es ++ hits.map (fun i => ⟨i.spec, c, i.uid, ii, i.forward⟩))

def consumerLoop (outs : List OutputSpec) : List (DPSpec × Nat) → List LOI → List Edge → Except String (List Edge)
  | [], _, es => .ok es
  | (sp, c) :: rest, av, es =>
    match inputLoop outs c sp.inputs.zipIdx av es with
    | .error e => .error e
    | .ok (av', es') => consumerLoop outs rest av' es'

/-- `WorkflowHelpers::constructGraph`: the logical edges, or the error it throws. -/
def constructGraph (w : List DPSpec) : Except String (List Edge) :=
  let (outs, av) := enumerate w
  consumerLoop outs w.zipIdx av []

def outsOf (w : List DPSpec) : List OutputSpec := (enumerate w).1

/-- Fed: an edge into input `ii` of consumer `c` from an output the input matches. -/
def Fed (outs : List OutputSpec) (es : List Edge) (c ii : Nat) (inp : InputSpec) : Prop :=
  ∃ e ∈ es, e.consumer = c ∧ e.input = ii ∧ matchIO inp (outs.getD e.uid defaultOut) = true

theorem inputLoop_spec (outs : List OutputSpec) (c : Nat) (L : List (InputSpec × Nat)) (av : List LOI) (es : List Edge)
    (av' : List LOI) (es' : List Edge) (h : inputLoop outs c L av es = .ok (av', es')) :
    (∀ e ∈ es, e ∈ es') ∧ ∀ x ∈ L, Fed outs es' c x.2 x.1 := by
  induction L generalizing av es with
  | nil => simp [inputLoop] at h; obtain ⟨-, rfl⟩ := h; exact ⟨fun _ h => h, by simp⟩
  | cons x L ih =>
    obtain ⟨inp, ii⟩ := x
    simp only [inputLoop] at h
    split at h
    · cases h
    · rename_i hne
      obtain ⟨hsub, hfed⟩ := ih _ _ h
      refine ⟨fun e he => hsub e (List.mem_append_left _ he), ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
        refine ⟨⟨i.spec, c, i.uid, ii, i.forward⟩, hsub _ (List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩)),
          rfl, rfl, ?_⟩
        exact (List.mem_filter.1 hi).2
      · exact hfed y hy

theorem consumerLoop_spec (outs : List OutputSpec) (L : List (DPSpec × Nat)) (av : List LOI) (es es' : List Edge)
    (h : consumerLoop outs L av es = .ok es') :
    (∀ e ∈ es, e ∈ es') ∧ ∀ x ∈ L, ∀ y ∈ x.1.inputs.zipIdx, Fed outs es' x.2 y.2 y.1 := by
  induction L generalizing av es with
  | nil => simp [consumerLoop] at h; subst h; exact ⟨fun _ h => h, by simp⟩
  | cons x L ih =>
    obtain ⟨sp, c⟩ := x
    simp only [consumerLoop] at h
    split at h
    · cases h
    · rename_i av' es1 hl
      obtain ⟨hsub, hfed⟩ := ih _ _ h
      obtain ⟨hsub1, hfed1⟩ := inputLoop_spec outs c _ av es av' es1 hl
      refine ⟨fun e he => hsub e (hsub1 e he), ?_⟩
      intro z hz y hy
      rcases List.mem_cons.1 hz with rfl | hz
      · obtain ⟨e, he, h1, h2, h3⟩ := hfed1 y hy
        exact ⟨e, hsub e he, h1, h2, h3⟩
      · exact hfed z hz y hy

/-- **Every declared input is fed** when `constructGraph` returns. -/
theorem topo_fed (w : List DPSpec) (es : List Edge) (h : constructGraph w = .ok es) :
    ∀ c (sp : DPSpec), w[c]? = some sp → ∀ ii (inp : InputSpec), sp.inputs[ii]? = some inp →
      Fed (outsOf w) es c ii inp := by
  intro c sp hc ii inp hi
  simp only [constructGraph] at h
  have := (consumerLoop_spec _ _ _ _ _ h).2 (sp, c) (by
      rw [List.mem_iff_getElem?]; exact ⟨c, by simp [List.getElem?_zipIdx, hc]⟩)
    (inp, ii) (by rw [List.mem_iff_getElem?]; exact ⟨ii, by simp [List.getElem?_zipIdx, hi]⟩)
  exact this

/-! ## Replays (test_WorkflowHelpers) -/

def tstA : OutputSpec := ⟨[], .concrete (cdm "TST" "A" 0), .timeframe⟩
def inA : InputSpec := ⟨"y".toList, .concrete (cdm "TST" "A" 0), .timeframe, []⟩

def errOrEdges (r : Except String (List Edge)) : Option (List Edge) := match r with | .ok e => some e | .error _ => none

-- TestSimpleConnection (without the injected clock / sink): A → B
#guard errOrEdges (constructGraph [⟨[], [tstA]⟩, ⟨[inA], []⟩]) == some [⟨0, 1, 0, 0, false⟩]
-- TestSimpleForward: A → B, then B forwards to C, C to D
#guard errOrEdges (constructGraph [⟨[], [tstA]⟩, ⟨[inA], []⟩, ⟨[inA], []⟩, ⟨[inA], []⟩]) ==
  some [⟨0, 1, 0, 0, false⟩, ⟨1, 2, 0, 0, true⟩, ⟨2, 3, 0, 0, true⟩]
-- TestOriginWildcard: B's input `A/*` (origin only) takes A/1 and A/2
#guard errOrEdges (constructGraph [⟨[], [⟨[], .concrete (cdm "A" "1" 0), .timeframe⟩, ⟨[], .concrete (cdm "A" "2" 0), .timeframe⟩]⟩,
    ⟨[⟨"x".toList, .tree (ddmOrigin (mkDesc 4 "A".toList)), .timeframe, []⟩], []⟩]) ==
  some [⟨0, 1, 0, 0, false⟩, ⟨0, 1, 1, 0, false⟩]
-- no producer: throws (whatever the lifetime, Optional included)
#guard errOrEdges (constructGraph [⟨[{ inA with lifetime := .optional }], []⟩]) == none
#guard errOrEdges (constructGraph [⟨[{ inA with lifetime := .sporadic }], []⟩]) == none

/-! ## Finding T1: overlapping inputs are accepted -/

/-- `B` declares `a: TST/A/*` and `b: TST/A/1`; `A` produces `TST/A/1`.  The graph is built:
`a` from A, and `b` from a forward of B to *itself*. -/
theorem overlap_accepted :
    errOrEdges (constructGraph [⟨[], [⟨[], .concrete (cdm "TST" "A" 1), .timeframe⟩]⟩,
      ⟨[⟨"a".toList, .tree (ddmType (cdtm "TST" "A")), .timeframe, []⟩,
        ⟨"b".toList, .concrete (cdm "TST" "A" 1), .timeframe, []⟩], []⟩]) =
    some [⟨0, 1, 0, 0, false⟩, ⟨1, 1, 0, 1, true⟩] := by decide

/-- A concrete input is never fed by a subspec-wildcard output (`match(InputSpec,
ConcreteDataTypeMatcher)` returns false for a concrete input, DataSpecUtils.cxx:210-214),
although the producer may send exactly that subspec. -/
theorem concrete_vs_type_rejected :
    errOrEdges (constructGraph [⟨[], [⟨[], .type (cdtm "TST" "A"), .timeframe⟩]⟩,
      ⟨[⟨"b".toList, .concrete (cdm "TST" "A" 1), .timeframe, []⟩], []⟩]) = none := by decide

end DPL.Data.Topo
