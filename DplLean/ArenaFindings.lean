import DplLean.Arena

/-!
# Why AliceO2Group/AliceO2#16330 (f03b07081aa9) fails CI with "Payload not found"

**Historical.** Fixed before the merge: #16330 is merged as 0d267ec5d787, whose
`processDanglingInputs` re-reads the cell after the append (`auto freshPart =
mArenas[ti].cell(routeIdx);` and the asserts on it, DataRelayer.cxx:258-261). The fixed
step on the merged arena (with cell capacities) is `ArenaCurrent.sexpire`, proved correct
by `ArenaCurrent.sexpire_ok` / `Current.current_expire_assert_ok`; `expireFixed` below is
the same fix on the d02b8fc3be05 layout. The line numbers in this file are those of
f03b07081aa9.

`DataRelayer::processDanglingInputs` (src/DataRelayer.cxx, f03b07081aa9, lines 187-260)
takes the cell of the expiring input **by value**, as a span:

```c++
auto part = mArenas[ti].cell(routeIdx);            // std::span{data + offset, count}
if (!part.empty() && (part | get_header{0}) != nullptr) { headerPresent++; continue; }
...
expirator.handler(services, newRef, variables);
mArenas[ti].clearInput(routeIdx);
auto appender = mArenas[ti].prepareAppend(routeIdx);
appender.push_back(std::move(newRef.header));
appender.push_back(std::move(newRef.payload));
appender.finish();
...
assert((part | get_header{0}) != nullptr);          // `part` still has count 0
assert((part | get_payload{0, 0}) != nullptr);
```

Before the PR `part` was `auto&` to the cell's own `std::vector`, so the asserts saw the
two messages just added. Now `part` is a snapshot taken while the cell was empty (that
is how the handler is reached), so `part | get_header{0}` walks an empty span and
`get_dataref_indices` throws `std::runtime_error("Payload not found")`
(include/Framework/DataModelViews.h:211). The exception is not inside the user-code
try/catch of `tryDispatchComputation`; it unwinds to `doChild` in runDataProcessing.cxx
("error while setting up workflow ...: Payload not found", LOGP(fatal)).

The asserts are compiled only with `-DENABLE_CASSERT=ON`, which alidist's o2.sh sets
exactly when `ALIBUILD_O2_TESTS` is set (the PR checks that run the tests). A default
RELWITHDEBINFO build has `-DNDEBUG`, so the same code runs fine locally. The arena state
the step leaves behind is the same either way (`expire_state_same`): the data structure is
right, the assertion reads a stale view.

Every source fed by a timer or the enumeration (the `producer`s of the failing workflows)
reaches this on its first timeslice, which is why every device that has to expire an
input dies on the first iteration and the EoS / pipelined / options / external-proxy
tests never get to their expected output.

The earlier stack versions (398e948f59ac, 4a0b4be622da) re-read the cell after the
append (`auto freshSpan = mArenas[ti].cell(routeIdx); assert((freshSpan | ...))`);
that line was lost when the change was split into #16330.
-/

namespace DPL.Arena

/-- The asserts' check: header and payload 0 of part 0 can be looked up. -/
def check (r : List Msg) : Except Err Unit :=
  match getHeader r 0, getPayload r 0 with
  | .ok _, .ok _ => .ok ()
  | .error e, _ => .error e
  | _, .error e => .error e

/-- What the expiration handler produces: one `[header, payload]` pair. -/
def expired : List Msg := [.hdr 0 0, .pay 0]

theorem expired_wf : WF expired = true := by simp [expired, WF, width]

/-- `processDanglingInputs` at f03b07081aa9 for input `i`. `cassert` says whether the
asserts are compiled in (ENABLE_CASSERT). The span `part` is the `Cell` read before the
append. Returns the new arena and the outcome. -/
def expireF03b (cassert : Bool) (a : Arena) (i : Nat) : Arena × Except Err Unit :=
  let part := a.cell i
  let a' := append (clearInput a i) i expired
  (a', if cassert then check (view a' part) else .ok ())

/-- The fix (as in the stack's 398e948f59ac): read the cell again after the append. -/
def expireFixed (cassert : Bool) (a : Arena) (i : Nat) : Arena × Except Err Unit :=
  let a' := append (clearInput a i) i expired
  (a', if cassert then check (cellView a' i) else .ok ())

theorem check_nil : check [] = .error .payloadNotFound := by
  simp [check, getHeader_nil]

/-- **The CI failure.** Whenever the cell is empty when the handler runs (which is how
`processDanglingInputs` reaches the handler), the assert throws "Payload not found",
whatever the arena holds. -/
theorem expireF03b_throws (a : Arena) (i : Nat) (h0 : (a.cell i).cnt = 0) :
    (expireF03b true a i).2 = .error .payloadNotFound := by
  have : view (append (clearInput a i) i expired) (a.cell i) = [] := by
    simp [view, h0]
  simp only [expireF03b, ite_true, this, check_nil]

/-- Without ENABLE_CASSERT the same step does not throw (why default builds pass). -/
theorem expireF03b_ndebug (a : Arena) (i : Nat) : (expireF03b false a i).2 = .ok () := rfl

/-- The arena the step leaves behind is the same with or without the fix: only the
assertion is wrong. -/
theorem expire_state_same (c : Bool) (a : Arena) (i : Nat) :
    (expireF03b c a i).1 = (expireFixed c a i).1 := rfl

/-- **The fix is correct.** With the cell re-read, the step keeps the invariant, the
expired input holds exactly the new pair, and the assert passes. -/
theorem expireFixed_ok {a : Arena} (h : Inv a) {i : Nat} (hi : i < a.n) (c : Bool) :
    Inv (expireFixed c a i).1 ∧ cellView (expireFixed c a i).1 i = expired ∧
    (expireFixed c a i).2 = .ok () := by
  obtain ⟨h1, hv1⟩ := clearInput_inv h hi
  have hn : (clearInput a i).n = a.n := by unfold clearInput; dsimp only; split <;> rfl
  obtain ⟨h2, hv2⟩ := append_spec h1 (by rw [hn]; exact hi) expired_wf
  rw [hv1, List.nil_append] at hv2
  refine ⟨h2, hv2, ?_⟩
  cases c
  · rfl
  · show (if true = true then check (cellView (append (clearInput a i) i expired) i) else .ok ()) = .ok ()
    rw [if_pos rfl, hv2]; simp [check, getHeader, getPayload, expired, dr]

/-! ## Relay keeps the invariant: a whole step of the relayer -/

/-- The relayer operations on one slot's arena. `relay i ms` is `saveInSlot`'s
`arena.appendToInput(input, span)` with one header and its payloads. -/
inductive Op where
  | relay (i : Nat) (ms : List Msg)
  | expire (i : Nat)
  | drop (i : Nat)
  | consumeAll
  | prune

/-- One operation on the slot's arena, with the fix; `none` when an operation's
precondition (input in range, whole groups) fails. -/
def stepFixed (a : Arena) : Op → Option Arena
  | .relay i ms => if i < a.n ∧ WF ms = true then some (append a i ms) else none
  | .expire i => if i < a.n then some (expireFixed true a i).1 else none
  | .drop i => if i < a.n then some (dropInput a i) else none
  | .consumeAll => some (consumeAll a).2
  | .prune => some (clear a)

theorem stepFixed_inv {a b : Arena} {o : Op} (h : Inv a) (hs : stepFixed a o = some b) : Inv b := by
  cases o with
  | relay i ms =>
    simp only [stepFixed] at hs; split at hs
    · rename_i hc; cases hs; exact (append_spec h hc.1 hc.2).1
    · cases hs
  | expire i =>
    simp only [stepFixed] at hs; split at hs
    · rename_i hc; cases hs; exact (expireFixed_ok h hc true).1
    · cases hs
  | drop i =>
    simp only [stepFixed] at hs; split at hs
    · rename_i hc; cases hs; exact dropInput_inv h hc
    · cases hs
  | consumeAll => simp only [stepFixed, Option.some.injEq] at hs; subst hs; exact (consumeAll_inv h).2
  | prune => simp only [stepFixed, Option.some.injEq] at hs; subst hs; exact clear_inv a

/-- Any sequence of relayer operations from a fresh slot keeps the invariant, so every
lookup of a part a cell holds succeeds (`lookup_total`). -/
theorem runFixed_inv : ∀ (os : List Op) (a b : Arena), Inv a →
    os.foldlM stepFixed a = some b → Inv b
  | [], a, b, h, hs => by simp at hs; subst hs; exact h
  | o :: os, a, b, h, hs => by
    simp only [List.foldlM_cons] at hs
    cases e : stepFixed a o with
    | none => rw [e] at hs; cases hs
    | some a' => rw [e] at hs; exact runFixed_inv os a' b (stepFixed_inv h e) hs

/-! ## Concrete traces (evaluated) -/

def isPNF : Except Err Unit → Bool
  | .error .payloadNotFound => true
  | _ => false

def isOk : Except Err Unit → Bool
  | .ok _ => true
  | _ => false

-- The failing workflows' `producer`: one enumeration/timer input, first timeslice, asserts on (CI).
#guard isPNF (expireF03b true (fresh 1) 0).2
-- Same with `-DNDEBUG` (a default local build): no exception.
#guard isOk (expireF03b false (fresh 1) 0).2
-- With the fix.
#guard isOk (expireFixed true (fresh 1) 0).2

/-- A consumer with a data input (0) and a timer (1): data relayed first, then the timer
expires into the shared buffer behind it. -/
def mixed : Arena := append (fresh 2) 0 [.hdr 0 0, .pay 7]
#guard isPNF (expireF03b true mixed 1).2
#guard isOk (expireFixed true mixed 1).2
#guard cellView (expireFixed true mixed 1).1 0 == [.hdr 0 0, .pay 7]
#guard cellView (expireFixed true mixed 1).1 1 == expired

/-- The arena itself handles interleaved inputs: input 0 is extended after input 1 was
appended behind it, so it is moved to the tail and both still read whole groups. -/
def interleaved : Arena :=
  append (append (append (fresh 2) 0 [.hdr 0 0, .pay 1]) 1 [.hdr 3 3, .pay 2, .pay 3, .pay 4]) 0 [.hdr 0 0, .pay 5]
#guard cellView interleaved 0 == [.hdr 0 0, .pay 1, .hdr 0 0, .pay 5]
#guard cellView interleaved 1 == [.hdr 3 3, .pay 2, .pay 3, .pay 4]
#guard nparts (cellView interleaved 0) == 2

/-! ## A latent issue, older than the PR: consumeExisting and multi-payload parts

`consumeExistingInputsForTimeslice` copies, for each part, the header and only
`get_payload{pi, 0}`. For a new-style multi-payload part (`splitPayloadParts ==
splitPayloadIndex > 1`) the copy is a header announcing `sp` payloads followed by one:
not whole groups. The code before the PR did the same (`messages[arg].emplace_back(...
get_payload{pi, 0})`), so this is not what breaks CI; it only matters for
Process/ConsumeExisting on multi-payload inputs. -/
def copyExisting (r : List Msg) : List Msg :=
  (List.range (nparts r)).flatMap fun p =>
    match getHeader r p, getPayload r p with
    | .ok h, .ok q => [h, q]
    | _, _ => []

#guard WF (copyExisting [.hdr 0 0, .pay 1, .hdr 0 0, .pay 2])
#guard !WF (copyExisting [.hdr 3 3, .pay 1, .pay 2, .pay 3])

end DPL.Arena
