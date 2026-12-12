import DplLean.ArenaNull

/-!
# Cost semantics: the SlotArena (#16330) vs the per-input vector cache

**Historical.** Both sides of this comparison are gone from remote/dev: #16330 is merged
as 0d267ec5d787 with the two fixes (`ArenaCurrent`, `Current.current_moves_le`,
`Current.current_steady_no_alloc`), so neither the per-input vector cache (`oldAppendC`,
remote/dev up to 6d11296827de) nor the d02b8fc3be05 arena (`appendC`: exact reserves, no
cell slack) is the code any more. The `SlotArena.cxx:` / `SlotArena.h:` lines below are
those of d02b8fc3be05 (= remote/dev 6d11296827de, c9b1f7c42db4), the `DataRelayer.cxx:`
lines those of 6d11296827de (vector cache) unless a revision is given; `citations.json`
lists the ones whose code is gone as historical (not checked). The cost model itself
(`Cost`, `Vec`, `runW`, `msgs`) is what `CostFix1`, `CostFix2` and `ArenaCurrent` use.

## The cost model

A `Cost` counts, per operation, the following (and nothing else):

| field | what it counts | C++ it stands for |
|---|---|---|
| `alloc` | heap allocations of a `std::vector` buffer (growth or `reserve` past capacity), and creation of a fresh vector/arena that allocates | libc++ `vector::__recommend` (`max(2·cap, n)`, `__vector/vector.h:915`), `vector::reserve` (exact, `vector.h:1075`) |
| `moves` | `fair::mq::MessagePtr` (unique_ptr) moves: into a buffer, by relocation of a cell, and by reallocation of a buffer (every element present is relocated) | `ref.push_back(std::move(msg))` (SlotArena.cxx:60), `messages.emplace_back(std::move(messages[c.offset + j]))` (SlotArena.cxx:75), `target.emplace_back(std::move(span[i]))` (DataRelayer.cxx:563 on 4d9629c314bc) |
| `copies` | `newHeader->Copy(*header)` | DataRelayer.cxx:994 (4d9629c314bc), :915 (d02b8fc3be05) |
| `scanned` | slots looked at by a pass over the slots | the `for (li ...)` of `getReadyToProcess`, `for (si ...)` of `hasDirtySlots` |
| `visited` | inputs / cells / headers visited: one per header a `DataModelViews` walk reads, one per cell a per-input loop touches, one per element `clear()` destroys | `count_parts`, `get_dataref_indices`, `get_num_payloads` (DataModelViews.h:69/182/238), `SlotArena::clearInput` offset loop (SlotArena.cxx:102), `SlotArena::clear` (SlotArena.cxx:136) |
| `mutex` | `std::scoped_lock(mMutex)` acquisitions (recursive mutex, re-entry counted) | DataRelayer.cxx, one per public entry point |
| `offers` | `/timeslice-offer`, `/shm-offer` messages queued | `DevicesManager::queueMessage` in `offerResources` (ArrowSupport.cxx) |
| `steps` | other O(1) work the comparison needs to see: a budget recompute, a flag test | named where used |

The libc++ vector model (`Vec`) is exact for the growth policy: `push_back` on a full
vector allocates `max(2·cap, len+1)` and relocates `len` elements; `reserve(n)` with
`n > cap` allocates exactly `n` and relocates `len` elements; nothing else allocates.
A moved-from vector has capacity 0 (true of libc++ and libstdc++ with `std::allocator`),
so a `SlotArena` left behind by `consumeAllInputsForTimeslice` (moved out + `resize`)
starts the next timeslice with capacity 0, while `SlotArena::clear()` (prune paths,
`DataRelayer::clear`) keeps the capacity.

**Not counted.** Constant factors (a move is a pointer copy, an allocation is tens of
ns, a relocation by `__uninitialized_allocator_relocate` may be a memcpy because
`unique_ptr` is trivially relocatable in libc++), caches, the allocator's behaviour
(size classes, reuse of a freed block), shared memory (FairMQ messages themselves are
never copied or allocated here, only their owning pointers), deallocation, destruction
of moved-from (null) pointers, lock contention and waiting, the matcher loop of
`relay` (the same in both versions), logging and signposts. Lean cannot say anything
about time; the micro-benchmark in ~/src/data/arenacost-20261211/ does.

## What this file proves (area 1 of the arenacost brief)

* `appendC_result`, `oldAppendC_result`: the instrumented operations return exactly
  `Arena.append` / the remote/dev `devStep (.relay ..)`; `appendCost_vlen`: the modelled
  buffer length is the arena's `len`.
* Per append, what moves: `append_cell_ne` (other inputs' cells are not touched; their
  messages are only moved by a whole-buffer reallocation), `appendCost_reloc` (a
  relocation moves exactly the `cnt` messages of the input being appended to), and
  `append_len` (the buffer grows by `cnt` when relocating: the old range is left as
  moved-from holes until `clear`).
* `inOrder1_new` / `inOrder1_old`: K inputs × one `[header, payload]` part, arriving in
  input order (the common case: one relay per input per timeslice), from the arena that
  `consumeAll` leaves behind. New: `K` allocations and `K·(K+1)` moves. Old: `2K`
  allocations and `3K` moves. `regression_unbounded`: no constant `c` gives
  `new ≤ old + c`. The quadratic term is the exact-size `ref.reserve(src.size())` on every
  first arrival (SlotArena.cxx:57 → SlotArena.h:59 `messages.reserve(messages.size() + n)`),
  which reallocates the whole shared buffer once per input.
* `alloc_claim`: "one allocation per slot instead of one per input" is, on that trace,
  one allocation per input (`K`) instead of two per input (`2K`); `alloc_claim_clear`:
  it is zero per timeslice when the arena was `clear()`ed with enough capacity.
* `reloc_lower`: for any arrival order in which no two consecutive relays go to the same
  input (e.g. interleaved), every append to an input which already holds `c` messages
  moves those `c` messages again; so a timeslice of `K ≥ 2` inputs × `P` parts of `m`
  messages, interleaved, moves at least `K·m·P(P−1)/2` messages by relocation
  (`relocLB_interleaved`, `interleaved_new_old`; for `m = 2`: `K·P(P−1)`) where the old
  cache moves at most `3` per message whatever the order (`old_moves_le`: `6·K·P`);
  `interleaved_worse`: for `P ≥ 8` the arena moves more.
* `consumeAll` / `clear` / `clearInput` costs (`consumeAllC_*`, `clearC_*`,
  `clearInputC_*`).
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace DPL.Cost

open DPL.Arena

structure Cost where
  alloc : Nat := 0
  moves : Nat := 0
  copies : Nat := 0
  scanned : Nat := 0
  visited : Nat := 0
  mutex : Nat := 0
  offers : Nat := 0
  steps : Nat := 0
  deriving DecidableEq, Repr

instance : Add Cost where
  add a b := ⟨a.alloc + b.alloc, a.moves + b.moves, a.copies + b.copies,
    a.scanned + b.scanned, a.visited + b.visited, a.mutex + b.mutex, a.offers + b.offers,
    a.steps + b.steps⟩

namespace Cost
@[simp] theorem add_alloc (a b : Cost) : (a + b).alloc = a.alloc + b.alloc := rfl
@[simp] theorem add_moves (a b : Cost) : (a + b).moves = a.moves + b.moves := rfl
@[simp] theorem add_copies (a b : Cost) : (a + b).copies = a.copies + b.copies := rfl
@[simp] theorem add_scanned (a b : Cost) : (a + b).scanned = a.scanned + b.scanned := rfl
@[simp] theorem add_visited (a b : Cost) : (a + b).visited = a.visited + b.visited := rfl
@[simp] theorem add_mutex (a b : Cost) : (a + b).mutex = a.mutex + b.mutex := rfl
@[simp] theorem add_offers (a b : Cost) : (a + b).offers = a.offers + b.offers := rfl
@[simp] theorem add_steps (a b : Cost) : (a + b).steps = a.steps + b.steps := rfl

theorem ext' {a b : Cost} (h1 : a.alloc = b.alloc) (h2 : a.moves = b.moves)
    (h3 : a.copies = b.copies) (h4 : a.scanned = b.scanned) (h5 : a.visited = b.visited)
    (h6 : a.mutex = b.mutex) (h7 : a.offers = b.offers) (h8 : a.steps = b.steps) : a = b := by
  cases a; cases b; simp_all

theorem add_assoc (a b c : Cost) : a + b + c = a + (b + c) := by
  apply ext' <;> simp [Nat.add_assoc]

@[simp] theorem zero_add (a : Cost) : ({} : Cost) + a = a := by
  apply ext' <;> simp

@[simp] theorem add_zero (a : Cost) : a + ({} : Cost) = a := by
  apply ext' <;> simp
end Cost

/-! ## `std::vector<fair::mq::MessagePtr>`: length and capacity -/

structure Vec where
  len : Nat
  cap : Nat
  deriving DecidableEq, Repr

namespace Vec

/-- `push_back` / `emplace_back` of one message pointer (libc++: when full, allocate
`__recommend(len+1) = max(2·cap, len+1)` and relocate the `len` elements). -/
def push (v : Vec) : Vec × Cost :=
  if v.len < v.cap then (⟨v.len + 1, v.cap⟩, { moves := 1 })
  else (⟨v.len + 1, max (2 * v.cap) (v.len + 1)⟩, { alloc := 1, moves := v.len + 1 })

def pushN : Vec → Nat → Vec × Cost
  | v, 0 => (v, {})
  | v, n + 1 => ((pushN v.push.1 n).1, v.push.2 + (pushN v.push.1 n).2)

/-- `reserve(n)`: exact. -/
def reserve (v : Vec) (n : Nat) : Vec × Cost :=
  if v.cap < n then (⟨v.len, n⟩, { alloc := 1, moves := v.len }) else (v, {})

@[simp] theorem push_len (v : Vec) : v.push.1.len = v.len + 1 := by
  unfold push; split <;> rfl

theorem pushN_len : ∀ (v : Vec) (n : Nat), (pushN v n).1.len = v.len + n
  | v, 0 => rfl
  | v, n + 1 => by simp only [pushN]; rw [pushN_len]; simp; omega

@[simp] theorem reserve_len (v : Vec) (n : Nat) : (v.reserve n).1.len = v.len := by
  unfold reserve; split <;> rfl

theorem push_moves_ge (v : Vec) : 1 ≤ v.push.2.moves := by
  unfold push; split <;> simp

theorem pushN_moves_ge : ∀ (v : Vec) (n : Nat), n ≤ (pushN v n).2.moves
  | v, 0 => Nat.zero_le _
  | v, n + 1 => by
    simp only [pushN, Cost.add_moves]
    have := pushN_moves_ge v.push.1 n; have := push_moves_ge v; omega

/-- Pushing into spare capacity: no allocation, one move per element. -/
theorem pushN_fit : ∀ (v : Vec) (n : Nat), v.len + n ≤ v.cap →
    pushN v n = (⟨v.len + n, v.cap⟩, { moves := n })
  | v, 0, _ => rfl
  | v, n + 1, h => by
    have hp : v.push = (⟨v.len + 1, v.cap⟩, { moves := 1 }) := by
      unfold push; rw [if_pos (by omega)]
    simp only [pushN, hp]
    rw [pushN_fit ⟨v.len + 1, v.cap⟩ n (by simp; omega)]
    simp only [Prod.mk.injEq]
    refine ⟨by simp; omega, ?_⟩
    apply Cost.ext' <;> simp; omega

/-- A vector grown only by `push_back`: `len ≤ cap ≤ 2·len`. -/
def Good (v : Vec) : Prop := v.len ≤ v.cap ∧ v.cap ≤ 2 * v.len

theorem push_good {v : Vec} (h : Good v) : Good v.push.1 := by
  unfold Good push at *; split
  · simp; omega
  · simp only; constructor <;> (rcases Nat.le_total (2 * v.cap) (v.len + 1) with h' | h' <;>
      simp [Nat.max_def, h'] <;> omega)

/-- Amortisation (potential `len + cap`): the moves of a push are paid by the growth of
`len + cap`. -/
theorem push_pot {v : Vec} (h : Good v) : v.push.2.moves + v.len + v.cap ≤ v.push.1.len + v.push.1.cap := by
  unfold Good at h; unfold push; split
  · simp; omega
  · simp only; rcases Nat.le_total (2 * v.cap) (v.len + 1) with h' | h' <;>
      simp [Nat.max_def, h'] <;> omega

theorem pushN_good : ∀ (v : Vec) (n : Nat), Good v → Good (pushN v n).1
  | v, 0, h => h
  | v, n + 1, h => by simp only [pushN]; exact pushN_good _ n (push_good h)

theorem pushN_pot : ∀ (v : Vec) (n : Nat), Good v →
    (pushN v n).2.moves + v.len + v.cap ≤ (pushN v n).1.len + (pushN v n).1.cap
  | v, 0, _ => by simp [pushN]
  | v, n + 1, h => by
    simp only [pushN, Cost.add_moves]
    have h1 := push_pot h
    have h2 := pushN_pot v.push.1 n (push_good h)
    omega

end Vec

/-! ## The SlotArena, instrumented -/

/-- `SlotArena::appendToInput(i, src)` with `|src| = s` (SlotArena.cxx:43-63), on an
arena whose `messages` vector has capacity `cap`:
1. `prepareAppend` (SlotArena.cxx:65-80): a non-empty cell not at the tail is relocated:
   `messages.reserve(newOffset + c.count)` (exact, :73) then `c.count` ×
   `emplace_back(std::move(messages[c.offset + j]))` (:75);
2. first arrival (`count == 0`): `ref.reserve(src.size())` = `messages.reserve(size + s)`
   (exact, :57 and SlotArena.h:59);
3. `s` × `ref.push_back(std::move(msg))` (:60).
Returns the vector after it and the cost. -/
def appendCost (a : Arena) (cap : Nat) (i s : Nat) : Vec × Cost :=
  let c := a.cell i
  let v0 : Vec := ⟨a.len, cap⟩
  let r1 : Vec × Cost :=
    if c.cnt ≠ 0 ∧ c.off + c.cnt ≠ a.len then
      ((v0.reserve (a.len + c.cnt)).1.pushN c.cnt |>.1,
       (v0.reserve (a.len + c.cnt)).2 + ((v0.reserve (a.len + c.cnt)).1.pushN c.cnt).2)
    else (v0, {})
  let r2 : Vec × Cost := if c.cnt = 0 then r1.1.reserve (r1.1.len + s) else (r1.1, {})
  let r3 := r2.1.pushN s
  (r3.1, r1.2 + r2.2 + r3.2)

/-- One relay of one part into an arena with capacity `cap`: `DataRelayer::relay` takes
`mMutex` once (DataRelayer.cxx:464 on d02b8fc3be05) and `saveInSlot` calls
`arena.appendToInput(input, span)` (:548). -/
def appendC (st : Arena × Nat) (x : Nat × List Msg) : (Arena × Nat) × Cost :=
  ((append st.1 x.1 x.2, (appendCost st.1 st.2 x.1 x.2.length).1.cap),
   (appendCost st.1 st.2 x.1 x.2.length).2 + { mutex := 1 })

theorem appendC_result (st : Arena × Nat) (x : Nat × List Msg) :
    (appendC st x).1.1 = append st.1 x.1 x.2 := rfl

/-! ### Shape lemmas for `append` -/

theorem prepare_cell_ne (a : Arena) {i j : Nat} (h : j ≠ i) : (prepareAppend a i).cell j = a.cell j := by
  unfold prepareAppend
  split
  · simp [h]
  · split
    · rfl
    · simp [h]; rfl

theorem append_cell_ne (a : Arena) {i j : Nat} (ms : List Msg) (h : j ≠ i) :
    (append a i ms).cell j = a.cell j := by
  simp [append, h, prepare_cell_ne a h]

theorem prepare_cnt (a : Arena) (i : Nat) : ((prepareAppend a i).cell i).cnt = (a.cell i).cnt := by
  unfold prepareAppend
  split
  · simp; omega
  · split
    · rfl
    · simp

theorem prepare_len (a : Arena) (i : Nat) : (prepareAppend a i).len =
    a.len + (if (a.cell i).cnt ≠ 0 ∧ (a.cell i).off + (a.cell i).cnt ≠ a.len then (a.cell i).cnt else 0) := by
  unfold prepareAppend
  by_cases h0 : (a.cell i).cnt = 0
  · simp [h0]
  · by_cases ht : (a.cell i).off + (a.cell i).cnt = a.len
    · simp [h0, ht]
    · simp [h0, ht, relocate]

theorem prepare_tail (a : Arena) (i : Nat) :
    ((prepareAppend a i).cell i).off + ((prepareAppend a i).cell i).cnt = (prepareAppend a i).len := by
  unfold prepareAppend
  by_cases h0 : (a.cell i).cnt = 0
  · simp [h0]
  · by_cases ht : (a.cell i).off + (a.cell i).cnt = a.len
    · simp [h0, ht]
    · simp [h0, ht, relocate]

@[simp] theorem append_cnt (a : Arena) (i : Nat) (ms : List Msg) :
    ((append a i ms).cell i).cnt = (a.cell i).cnt + ms.length := by
  simp [append, prepare_cnt]

theorem append_len (a : Arena) (i : Nat) (ms : List Msg) : (append a i ms).len =
    a.len + (if (a.cell i).cnt ≠ 0 ∧ (a.cell i).off + (a.cell i).cnt ≠ a.len then (a.cell i).cnt else 0)
      + ms.length := by
  simp only [append, setCell_len, pushAll_len, prepare_len]

/-- After an append, the cell appended to ends at the end of the buffer. -/
theorem append_tail (a : Arena) (i : Nat) (ms : List Msg) :
    ((append a i ms).cell i).off + ((append a i ms).cell i).cnt = (append a i ms).len := by
  have := prepare_tail a i
  simp only [append, setCell_cell, ite_true, setCell_len, pushAll_len, pushAll_cell] at this ⊢
  omega

/-- The modelled vector has the arena's length after the append (`messages.size()`). -/
theorem appendCost_vlen (a : Arena) (cap i : Nat) (ms : List Msg) :
    (appendCost a cap i ms.length).1.len = (append a i ms).len := by
  rw [append_len]
  unfold appendCost
  by_cases hr : (a.cell i).cnt ≠ 0 ∧ (a.cell i).off + (a.cell i).cnt ≠ a.len
  · have h0 : ¬ (a.cell i).cnt = 0 := hr.1
    simp only [if_pos hr, if_neg h0, Vec.pushN_len, Vec.reserve_len]
  · simp only [if_neg hr]
    by_cases h0 : (a.cell i).cnt = 0 <;> simp [h0, Vec.pushN_len]

/-- **Per append, what is relocated.** A relocation (non-empty cell not at the tail)
moves the `cnt` messages of the input appended to, and no other input's message
(`append_cell_ne`: other cells keep their offset and count, and `Arena.append_spec`
their content). Its cost is at least those `cnt` moves, plus the `s` moves of the new
messages, plus whatever the reallocations relocate (the whole buffer each time). -/
theorem appendCost_reloc (a : Arena) (cap i s : Nat)
    (hr : (a.cell i).cnt ≠ 0 ∧ (a.cell i).off + (a.cell i).cnt ≠ a.len) :
    (a.cell i).cnt + s ≤ (appendCost a cap i s).2.moves := by
  unfold appendCost
  have h0 : ¬ (a.cell i).cnt = 0 := hr.1
  simp only [if_pos hr, if_neg h0, Cost.add_moves]
  have := Vec.pushN_moves_ge (Vec.reserve ⟨a.len, cap⟩ (a.len + (a.cell i).cnt)).1 (a.cell i).cnt
  have := Vec.pushN_moves_ge (Vec.pushN (Vec.reserve ⟨a.len, cap⟩ (a.len + (a.cell i).cnt)).1 (a.cell i).cnt).1 s
  omega

theorem appendCost_ge (a : Arena) (cap i s : Nat) : s ≤ (appendCost a cap i s).2.moves := by
  unfold appendCost
  simp only [Cost.add_moves]
  generalize (if (a.cell i).cnt ≠ 0 ∧ (a.cell i).off + (a.cell i).cnt ≠ a.len then _ else _ : Vec × Cost) = r1
  generalize (if (a.cell i).cnt = 0 then _ else _ : Vec × Cost) = r2
  have := Vec.pushN_moves_ge r2.1 s
  omega

/-! ### Runs -/

/-- Run a list of relays (input, messages of one part) through an instrumented step. -/
def runW {σ : Type} (f : σ → Nat × List Msg → σ × Cost) : σ → List (Nat × List Msg) → σ × Cost
  | s, [] => (s, {})
  | s, x :: t => ((runW f (f s x).1 t).1, (f s x).2 + (runW f (f s x).1 t).2)

theorem runW_append {σ : Type} (f : σ → Nat × List Msg → σ × Cost) :
    ∀ (s : σ) (l1 l2 : List (Nat × List Msg)),
    runW f s (l1 ++ l2) = ((runW f (runW f s l1).1 l2).1, (runW f s l1).2 + (runW f (runW f s l1).1 l2).2)
  | s, [], l2 => by simp [runW]
  | s, x :: t, l2 => by
    simp only [List.cons_append, runW]
    rw [runW_append f (f s x).1 t l2, Cost.add_assoc]

/-- The new relayer: one timeslice in one slot, starting from the arena `consumeAll`
left behind (`fresh n`, capacity 0). -/
def runNew (n : Nat) (t : List (Nat × List Msg)) : (Arena × Nat) × Cost :=
  runW appendC (fresh n, 0) t

/-! ## The remote/dev cache, instrumented -/

/-- One slot of `mCache` (4d9629c314bc): per input the messages (`Cache`, as in
`ArenaNull`) and the vector's shape. -/
structure OldSlot where
  c : Cache
  v : Nat → Vec

/-- `saveInSlot` on remote/dev: `mMutex` once (DataRelayer.cxx:478), then
`target.emplace_back(std::move(span[i]))` for every message of the part (:563). -/
def oldAppendC (st : OldSlot) (x : Nat × List Msg) : OldSlot × Cost :=
  (⟨fun j => if j = x.1 then st.c j ++ x.2 else st.c j,
    fun j => if j = x.1 then ((st.v x.1).pushN x.2.length).1 else st.v j⟩,
   ((st.v x.1).pushN x.2.length).2 + { mutex := 1 })

theorem oldAppendC_result (st : OldSlot) (i : Nat) (ms : List Msg) (h : WF ms = true) :
    devStep st.c (.relay i ms) = some (oldAppendC st (i, ms)).1.c := by
  simp [devStep, h, oldAppendC]

/-- What `consumeAllInputsForTimeslice` leaves (4d9629c314bc:938 moves each vector out,
:950 clears): empty vectors with capacity 0. -/
def oldFresh : OldSlot := ⟨fun _ => [], fun _ => ⟨0, 0⟩⟩

def runOld (t : List (Nat × List Msg)) : OldSlot × Cost := runW oldAppendC oldFresh t

/-! ## Consume, clear, clearInput -/

/-- `consumeAllInputsForTimeslice`, new (d02b8fc3be05:884-898): `mMutex`, `n` metric
stores, the arena moved out (O(1), no message moved), `resize(n)` on the moved-from
arena: `clear()` of an empty vector and `inputs.resize(n)` = one allocation and `n`
cells initialised. -/
def consumeAllC (a : Arena) : (Arena × Arena) × Cost :=
  (consumeAll a, { alloc := 1, visited := 2 * a.n, mutex := 1 })

/-- `consumeAllInputsForTimeslice`, old (4d9629c314bc:911-960): `mMutex`,
`std::vector<std::vector<MessagePtr>> messages(numInputTypes)` = one allocation and `n`
vectors initialised; per input the vector is moved (O(1), no message moved) and the
cache entry cleared. -/
def oldConsumeAllC (n : Nat) (st : OldSlot) : (Cache × OldSlot) × Cost :=
  ((st.c, oldFresh), { alloc := 1, visited := 2 * n, mutex := 1 })

theorem consumeAllC_result (a : Arena) : (consumeAllC a).1 = consumeAll a := rfl

/-- Consuming a slot costs the same in both versions: O(inputs), one allocation, no
message moved. -/
theorem consumeAll_same (a : Arena) (st : OldSlot) : (consumeAllC a).2 = (oldConsumeAllC a.n st).2 := rfl

/-- `SlotArena::clear()` (SlotArena.cxx:136-143), used by `pruneCache` and
`DataRelayer::clear`: destroys all `len` elements of the buffer (holes left by
relocations included) and resets `n` cells; keeps the capacity. -/
def clearC (a : Arena) (cap : Nat) : (Arena × Nat) × Cost :=
  ((clear a, cap), { visited := a.len + a.n })

/-- Old `pruneCache` / `clear`: `cache[ai].clear()` per input, destroying the messages
the cell holds. `held` is Σ cell lengths. -/
def oldClearC (n held : Nat) : Cost := { visited := held + n }

theorem clearC_result (a : Arena) (cap : Nat) : (clearC a cap).1.1 = clear a := rfl

/-- `SlotArena::clearInput(i)` (SlotArena.cxx:92-109): `messages.erase` shifts every
later element (`len - (off + cnt)` moves), then the offset loop visits the `n` cells.
An empty cell returns at once (:96). -/
def clearInputC (a : Arena) (i : Nat) : Arena × Cost :=
  (clearInput a i,
   if (a.cell i).cnt = 0 then {} else { moves := a.len - ((a.cell i).off + (a.cell i).cnt), visited := a.n })

theorem clearInputC_result (a : Arena) (i : Nat) : (clearInputC a i).1 = clearInput a i := rfl

/-- In `processDanglingInputs` `clearInput` is only reached when the cell is empty: a
non-empty cell is `WF` (`Arena.Inv`, kept by every operation, `ArenaNull.runN_inv`), so
its first message is a header and the `headerPresent` branch (`continue`) is taken
(`ArenaNull.danglingHead_wf`). Then `clearInput` is free. -/
theorem clearInputC_empty (a : Arena) (i : Nat) (h : (a.cell i).cnt = 0) : (clearInputC a i).2 = {} := by
  simp [clearInputC, h]

/-! ## Area 1, statement A: K inputs × 1 part, in input order -/

/-- One `[header, payload]` part (old-style pair, `splitPayloadParts = 1`). -/
def part (p : Nat) : List Msg := [.hdr 1 0, .pay p]

def inOrder1 (K : Nat) : List (Nat × List Msg) := (List.range K).map fun i => (i, part 0)

theorem appendCost_first (a : Arena) (cap i : Nat) (h0 : (a.cell i).cnt = 0) (hc : cap = a.len) :
    appendCost a cap i 2 = (⟨a.len + 2, a.len + 2⟩, { alloc := 1, moves := a.len + 2 }) := by
  unfold appendCost
  have hr : ¬ ((a.cell i).cnt ≠ 0 ∧ (a.cell i).off + (a.cell i).cnt ≠ a.len) := by omega
  simp only [if_neg hr, if_pos h0]
  have hres : Vec.reserve ⟨a.len, cap⟩ (a.len + 2) = (⟨a.len, a.len + 2⟩, { alloc := 1, moves := a.len }) := by
    unfold Vec.reserve; rw [if_pos (by simp; omega)]
  simp only [hres]
  rw [Vec.pushN_fit _ 2 (by simp)]
  simp only [Prod.mk.injEq, true_and]
  apply Cost.ext' <;> simp

/-- **New, in order.** K inputs, one part each, into the arena `consumeAll` leaves:
the buffer ends with length and capacity `2K`, after `K` allocations (one exact
`reserve` per input, each reallocating the whole buffer) and `K·(K+1)` moves
(`2K` messages in, `Σ 2i = K(K−1)` relocated by the reallocations). -/
theorem inOrder1_new (n K : Nat) :
    (runNew n (inOrder1 K)).1.1.len = 2 * K ∧ (runNew n (inOrder1 K)).1.2 = 2 * K ∧
    (∀ j, K ≤ j → ((runNew n (inOrder1 K)).1.1.cell j).cnt = 0) ∧
    (runNew n (inOrder1 K)).2.alloc = K ∧ (runNew n (inOrder1 K)).2.moves = K * (K + 1) ∧
    (runNew n (inOrder1 K)).2.mutex = K := by
  induction K with
  | zero => simp [runNew, inOrder1, runW, fresh]
  | succ K ih =>
    obtain ⟨hl, hc, he, ha, hm, hx⟩ := ih
    have e : inOrder1 (K + 1) = inOrder1 K ++ [(K, part 0)] := by
      simp [inOrder1, List.range_succ]
    unfold runNew at *
    rw [e, runW_append]
    generalize runW appendC (fresh n, 0) (inOrder1 K) = R at *
    obtain ⟨⟨a, cap⟩, k⟩ := R
    simp only at hl hc he ha hm hx
    have h0 : (a.cell K).cnt = 0 := he K (Nat.le_refl _)
    have hac := appendCost_first a cap K h0 (by omega)
    simp only [runW, appendC, part, List.length_cons, List.length_nil, hac]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [append_len]; simp [h0]; omega
    · (try simp); omega
    · intro j hj
      rw [append_cell_ne _ _ (by omega)]; exact he j (by omega)
    · (try simp); omega
    · simp [Nat.mul_add, Nat.add_mul] at hm ⊢; omega
    · (try simp); omega

theorem oldAppend_first (st : OldSlot) (i : Nat) (h : st.v i = ⟨0, 0⟩) :
    ((st.v i).pushN 2) = (⟨2, 2⟩, { alloc := 2, moves := 3 }) := by
  rw [h]; simp [Vec.pushN, Vec.push]; apply Cost.ext' <;> simp

/-- **Old, in order.** Each input's vector starts empty with capacity 0: two
`emplace_back`s = allocations of capacity 1 then 2 (one element relocated): `2K`
allocations, `3K` moves. -/
theorem inOrder1_old (K : Nat) :
    (∀ j, K ≤ j → (runOld (inOrder1 K)).1.v j = ⟨0, 0⟩) ∧
    (runOld (inOrder1 K)).2.alloc = 2 * K ∧ (runOld (inOrder1 K)).2.moves = 3 * K ∧
    (runOld (inOrder1 K)).2.mutex = K := by
  induction K with
  | zero => simp [runOld, inOrder1, runW, oldFresh]
  | succ K ih =>
    obtain ⟨he, ha, hm, hx⟩ := ih
    have e : inOrder1 (K + 1) = inOrder1 K ++ [(K, part 0)] := by
      simp [inOrder1, List.range_succ]
    unfold runOld at *
    rw [e, runW_append]
    generalize runW oldAppendC oldFresh (inOrder1 K) = R at *
    obtain ⟨st, k⟩ := R
    simp only at he ha hm hx
    have h1 := oldAppend_first st K (he K (Nat.le_refl _))
    simp only [runW, oldAppendC, part, List.length_cons, List.length_nil, h1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj; simp [show j ≠ K by omega]; exact he j (by omega)
    · (try simp); omega
    · (try simp); omega
    · (try simp); omega

/-- **Regression (asymptotic).** On the in-order trace the arena's moves are not bounded
by the old cache's plus any constant: `K(K+1)` vs `3K`. -/
theorem regression_unbounded (n : Nat) : ∀ c, ∃ K,
    (runOld (inOrder1 K)).2.moves + c < (runNew n (inOrder1 K)).2.moves := by
  intro c
  refine ⟨c + 3, ?_⟩
  rw [(inOrder1_old (c + 3)).2.2.1, (inOrder1_new n (c + 3)).2.2.2.2.1]
  have : (c + 3) * 4 ≤ (c + 3) * (c + 3 + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **The PR's claim** ("a slot costs one allocation rather than one per input"), on the
common trace: the arena allocates once per input (`K`), the old cache twice per input
(`2K`). It halves the allocations; it is not one per slot. -/
theorem alloc_claim (n K : Nat) :
    (runNew n (inOrder1 K)).2.alloc = K ∧ (runOld (inOrder1 K)).2.alloc = 2 * K :=
  ⟨(inOrder1_new n K).2.2.2.1, (inOrder1_old K).2.1⟩

/-- When the arena was `clear()`ed (prune paths, `DataRelayer::clear`) and kept a
capacity of at least `2K`, the same timeslice allocates nothing, and moves `2K`. -/
theorem alloc_claim_clear (n K cap : Nat) (hc : 2 * K ≤ cap) :
    (runW appendC (fresh n, cap) (inOrder1 K)).2.alloc = 0 ∧
    (runW appendC (fresh n, cap) (inOrder1 K)).2.moves = 2 * K := by
  suffices h : ∀ k, k ≤ K →
      (runW appendC (fresh n, cap) (inOrder1 k)).1.1.len = 2 * k ∧
      (runW appendC (fresh n, cap) (inOrder1 k)).1.2 = cap ∧
      (∀ j, k ≤ j → ((runW appendC (fresh n, cap) (inOrder1 k)).1.1.cell j).cnt = 0) ∧
      (runW appendC (fresh n, cap) (inOrder1 k)).2.alloc = 0 ∧
      (runW appendC (fresh n, cap) (inOrder1 k)).2.moves = 2 * k from
    ⟨(h K (Nat.le_refl _)).2.2.2.1, (h K (Nat.le_refl _)).2.2.2.2⟩
  intro k
  induction k with
  | zero => intro _; simp [inOrder1, runW, fresh]
  | succ k ih =>
    intro hk
    obtain ⟨hl, hcap, he, ha, hm⟩ := ih (by omega)
    have e : inOrder1 (k + 1) = inOrder1 k ++ [(k, part 0)] := by
      simp [inOrder1, List.range_succ]
    rw [e, runW_append]
    generalize runW appendC (fresh n, cap) (inOrder1 k) = R at *
    obtain ⟨⟨a, c⟩, q⟩ := R
    simp only at hl hcap he ha hm
    have h0 : (a.cell k).cnt = 0 := he k (Nat.le_refl _)
    have hac : appendCost a c k 2 = (⟨a.len + 2, c⟩, { moves := 2 }) := by
      unfold appendCost
      have hr : ¬ ((a.cell k).cnt ≠ 0 ∧ (a.cell k).off + (a.cell k).cnt ≠ a.len) := by omega
      simp only [if_neg hr, if_pos h0]
      have hres : Vec.reserve ⟨a.len, c⟩ (a.len + 2) = (⟨a.len, c⟩, {}) := by
        unfold Vec.reserve; rw [if_neg (by simp; omega)]
      simp only [hres]
      rw [Vec.pushN_fit _ 2 (by simp; omega)]
      simp only [Prod.mk.injEq, true_and]
      apply Cost.ext' <;> simp
    simp only [runW, appendC, part, List.length_cons, List.length_nil, hac]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [append_len]; simp [h0]; omega
    · (try simp); omega
    · intro j hj
      rw [append_cell_ne _ _ (by omega)]; exact he j (by omega)
    · (try simp); omega
    · (try simp); omega

/-! ## Area 1, statement B: any order without consecutive repeats -/

/-- The relocation moves an arrival order forces, computed from the order alone: an
append to input `i` which already holds `cnt i` messages and was not the previous
append's input pays `cnt i`. -/
def relocLB : Option Nat → (Nat → Nat) → List (Nat × List Msg) → Nat
  | _, _, [] => 0
  | prev, cnt, (i, ms) :: t =>
    (if prev = some i then 0 else cnt i) +
      relocLB (some i) (fun j => if j = i then cnt j + ms.length else cnt j) t

/-- The tail invariant: the last input appended to ends at the end of the buffer, every
other non-empty cell ends strictly before it. -/
def Tail (a : Arena) (prev : Option Nat) : Prop :=
  (∀ j, prev ≠ some j → 0 < (a.cell j).cnt → (a.cell j).off + (a.cell j).cnt < a.len) ∧
  (∀ p, prev = some p → (a.cell p).off + (a.cell p).cnt = a.len)

theorem fresh_tail (n : Nat) : Tail (fresh n) none :=
  ⟨fun j _ h => by simp [fresh] at h, fun p h => by simp at h⟩

theorem append_tail_inv {a : Arena} {prev : Option Nat} (h : Tail a prev) (i : Nat) (ms : List Msg)
    (hne : ms ≠ []) : Tail (append a i ms) (some i) := by
  have hlen := append_len a i ms
  have hms : 0 < ms.length := List.length_pos_iff.mpr hne
  refine ⟨fun j hj hc => ?_, fun p hp => ?_⟩
  · have hji : j ≠ i := fun e => hj (by rw [e])
    rw [append_cell_ne _ _ hji] at hc ⊢
    by_cases hp : prev = some j
    · have := h.2 j hp; omega
    · have := h.1 j hp hc; omega
  · cases hp; exact append_tail a i ms

/-- **Relocation lower bound.** For any arrival order of non-empty parts in which no
two consecutive relays go to the same input, the arena moves at least `relocLB` messages
by relocation (plus the messages themselves). With consecutive repeats it is still a
lower bound on the moves when `prev` is the true last input. -/
theorem reloc_lower : ∀ (t : List (Nat × List Msg)) (st : Arena × Nat) (prev : Option Nat),
    Tail st.1 prev → (∀ x ∈ t, x.2 ≠ []) →
    relocLB prev (fun j => (st.1.cell j).cnt) t ≤ (runW appendC st t).2.moves
  | [], _, _, _, _ => by simp [relocLB, runW]
  | (i, ms) :: t, ⟨a, cap⟩, prev, h, hne => by
    change Tail a prev at h
    have hms : ms ≠ [] := hne (i, ms) (by simp)
    have ih := reloc_lower t (appendC (a, cap) (i, ms)).1 (some i) (append_tail_inv h i ms hms)
      (fun x hx => hne x (by simp [hx]))
    have hcnt : (fun j => ((appendC (a, cap) (i, ms)).1.1.cell j).cnt) =
        (fun j => if j = i then (a.cell j).cnt + ms.length else (a.cell j).cnt) := by
      funext j
      simp only [appendC]
      by_cases e : j = i
      · subst e; simp
      · simp [e, append_cell_ne _ _ e]
    rw [hcnt] at ih
    simp only [relocLB, runW, Cost.add_moves]
    have hfirst : (if prev = some i then 0 else (a.cell i).cnt) ≤ (appendC (a, cap) (i, ms)).2.moves := by
      split
      · exact Nat.zero_le _
      · rename_i hp
        by_cases h0 : (a.cell i).cnt = 0
        · omega
        · have hnt : (a.cell i).off + (a.cell i).cnt ≠ a.len := by
            have := h.1 i hp (by omega); omega
          have := appendCost_reloc a cap i ms.length ⟨h0, hnt⟩
          simp only [appendC, Cost.add_moves]; omega
    omega


/-- K inputs × P parts, interleaved: round `r` relays part `r` of every input in turn. -/
def round (K r : Nat) : List (Nat × List Msg) := (List.range K).map fun i => (i, part r)

def interleaved (K P : Nat) : List (Nat × List Msg) := (List.range P).flatMap fun r => round K r

/-- One round of the interleaved order: every input, holding `2r` messages and not the
previous relay's input, pays `2r`. -/
theorem relocLB_round (r : Nat) (prev : Option Nat) (cnt : Nat → Nat) (t : List (Nat × List Msg))
    (hp : prev ≠ some 0) : ∀ k, (∀ j, j < k → cnt j = 2 * r) →
    relocLB prev cnt (((List.range k).map fun i => (i, part r)) ++ t) =
      2 * r * k + relocLB (if k = 0 then prev else some (k - 1)) (fun j => if j < k then cnt j + 2 else cnt j) t
  | 0, _ => by
    simp
  | k + 1, hc => by
    rw [List.range_succ, List.map_append, List.append_assoc]
    rw [relocLB_round r prev cnt _ hp k (fun j hj => hc j (by omega))]
    simp only [List.map_cons, List.map_nil, List.singleton_append, relocLB]
    have hpk : (if k = 0 then prev else some (k - 1)) ≠ some k := by
      split
      · rename_i h0; subst h0; exact hp
      · simp; omega
    rw [if_neg hpk]
    simp only [show ¬ (k < k) from Nat.lt_irrefl k, if_false, hc k (by omega), Nat.add_one_ne_zero,
      Nat.add_sub_cancel, part, List.length_cons, List.length_nil]
    have e : (fun j => if j = k then (if j < k then cnt j + 2 else cnt j) + (0 + 1 + 1)
        else if j < k then cnt j + 2 else cnt j) = (fun j => if j < k + 1 then cnt j + 2 else cnt j) := by
      funext j
      by_cases h1 : j = k
      · subst h1; simp
      · by_cases h2 : j < k
        · simp [h1, h2, show j < k + 1 by omega]
        · simp [h1, h2, show ¬ j < k + 1 by omega]
    rw [e, Nat.mul_add, Nat.mul_one, Nat.add_assoc]

/-- **Interleaved, closed form.** With `K ≥ 2` inputs and `P` parts each, the relocation
count of the interleaved order is `K·P(P−1)` (stated as `relocLB + K·P = K·P·P`). -/
theorem relocLB_interleaved (K : Nat) (hK : 2 ≤ K) : ∀ (P : Nat) (t : List (Nat × List Msg)),
    relocLB none (fun _ => 0) (interleaved K P ++ t) + K * P =
      K * P * P + relocLB (if P = 0 then none else some (K - 1)) (fun j => if j < K then 2 * P else 0) t
  | 0, t => by
    simp [interleaved]
  | P + 1, t => by
    have e : interleaved K (P + 1) = interleaved K P ++ round K P := by
      simp [interleaved, List.range_succ, List.flatMap_append]
    rw [e, List.append_assoc]
    have ih := relocLB_interleaved K hK P (round K P ++ t)
    have hr := relocLB_round P (if P = 0 then none else some (K - 1)) (fun j => if j < K then 2 * P else 0) t
      (by split <;> simp <;> omega) K (fun j hj => by simp [hj])
    simp only [round] at ih ⊢
    rw [hr] at ih
    have hK0 : K ≠ 0 := by omega
    rw [if_neg hK0] at ih
    simp only [Nat.add_one_ne_zero, if_false]
    have e2 : (fun j => if j < K then (if j < K then 2 * P else 0) + 2 else if j < K then 2 * P else 0) =
        (fun j => if j < K then 2 * (P + 1) else 0) := by
      funext j; by_cases h : j < K <;> simp [h]; omega
    rw [e2] at ih
    have : K * (P + 1) * (P + 1) = K * P * P + K * P + K * P + K := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
    have h2 : 2 * P * K = K * P + K * P := by
      rw [Nat.mul_comm 2 P, Nat.mul_assoc, Nat.mul_comm 2 K, ← Nat.mul_assoc, Nat.mul_two, Nat.mul_comm P K]
    rw [this, Nat.mul_add, Nat.mul_one]
    omega

/-! ### The old cache: amortised O(1) per message, whatever the order -/

/-- Σ over inputs `< K` of `len + cap`, and of `len`. -/
def potK (v : Nat → Vec) : Nat → Nat
  | 0 => 0
  | K + 1 => potK v K + ((v K).len + (v K).cap)

def lenK (v : Nat → Vec) : Nat → Nat
  | 0 => 0
  | K + 1 => lenK v K + (v K).len

theorem potK_congr {v w : Nat → Vec} : ∀ K, (∀ j, j < K → v j = w j) → potK v K = potK w K
  | 0, _ => rfl
  | K + 1, h => by simp only [potK]; rw [potK_congr K (fun j hj => h j (by omega)), h K (by omega)]

theorem lenK_congr {v w : Nat → Vec} : ∀ K, (∀ j, j < K → v j = w j) → lenK v K = lenK w K
  | 0, _ => rfl
  | K + 1, h => by simp only [lenK]; rw [lenK_congr K (fun j hj => h j (by omega)), h K (by omega)]

theorem potK_upd (v : Nat → Vec) (i : Nat) (w : Vec) : ∀ K, i < K →
    potK (fun j => if j = i then w else v j) K + ((v i).len + (v i).cap) = potK v K + (w.len + w.cap)
  | 0, h => by omega
  | K + 1, h => by
    simp only [potK]
    by_cases e : i = K
    · subst e
      rw [potK_congr (w := v) i (fun j hj => by simp [show j ≠ i by omega])]
      simp; omega
    · have := potK_upd v i w K (by omega)
      simp only [show K ≠ i from fun x => e x.symm, if_false]; omega

theorem lenK_upd (v : Nat → Vec) (i : Nat) (w : Vec) : ∀ K, i < K →
    lenK (fun j => if j = i then w else v j) K + (v i).len = lenK v K + w.len
  | 0, h => by omega
  | K + 1, h => by
    simp only [lenK]
    by_cases e : i = K
    · subst e
      rw [lenK_congr (w := v) i (fun j hj => by simp [show j ≠ i by omega])]
      simp; omega
    · have := lenK_upd v i w K (by omega)
      simp only [show K ≠ i from fun x => e x.symm, if_false]; omega

theorem potK_le (v : Nat → Vec) (h : ∀ j, Vec.Good (v j)) : ∀ K, potK v K ≤ 3 * lenK v K
  | 0 => Nat.le_refl _
  | K + 1 => by
    simp only [potK, lenK]; have := potK_le v h K; have := (h K).2; omega

def msgs : List (Nat × List Msg) → Nat
  | [] => 0
  | x :: t => x.2.length + msgs t

theorem old_pot (K : Nat) : ∀ (t : List (Nat × List Msg)) (st : OldSlot), (∀ x ∈ t, x.1 < K) →
    (∀ j, Vec.Good (st.v j)) →
    (runW oldAppendC st t).2.moves + potK st.v K ≤ potK (runW oldAppendC st t).1.v K ∧
    lenK (runW oldAppendC st t).1.v K = lenK st.v K + msgs t ∧
    ∀ j, Vec.Good ((runW oldAppendC st t).1.v j)
  | [], st, _, hg => by simp [runW, msgs]; exact hg
  | (i, ms) :: t, st, hk, hg => by
    have hi : i < K := hk (i, ms) (by simp)
    have hg1 : ∀ j, Vec.Good ((oldAppendC st (i, ms)).1.v j) := by
      intro j; simp only [oldAppendC]; split
      · exact Vec.pushN_good _ _ (hg i)
      · exact hg j
    obtain ⟨h1, h2, h3⟩ := old_pot K t (oldAppendC st (i, ms)).1 (fun x hx => hk x (by simp [hx])) hg1
    have hp := potK_upd st.v i ((st.v i).pushN ms.length).1 K hi
    have hl := lenK_upd st.v i ((st.v i).pushN ms.length).1 K hi
    have hpot := Vec.pushN_pot (st.v i) ms.length (hg i)
    have hlen := Vec.pushN_len (st.v i) ms.length
    simp only [oldAppendC] at h1 h2 hp hl
    simp only [runW, Cost.add_moves, msgs, oldAppendC] at h1 h2 h3 ⊢
    refine ⟨by omega, by omega, h3⟩

/-- **Old cache, any order.** From the state `consumeAll` leaves, a timeslice that relays
`N` messages to inputs `< K` makes at most `3N` moves. -/
theorem old_moves_le (K : Nat) (t : List (Nat × List Msg)) (hk : ∀ x ∈ t, x.1 < K) :
    (runOld t).2.moves ≤ 3 * msgs t := by
  have hg : ∀ j, Vec.Good (oldFresh.v j) := fun j => by simp [oldFresh, Vec.Good]
  obtain ⟨h1, h2, h3⟩ := old_pot K t oldFresh hk hg
  have hz : ∀ K, potK oldFresh.v K = 0 := by
    intro K; induction K with
    | zero => rfl
    | succ K ih => simp only [potK]; rw [ih]; rfl
  have hzl : ∀ K, lenK oldFresh.v K = 0 := by
    intro K; induction K with
    | zero => rfl
    | succ K ih => simp only [lenK]; rw [ih]; rfl
  have := potK_le _ h3 K
  rw [hz] at h1; rw [hzl] at h2
  unfold runOld; omega

theorem msgs_interleaved (K : Nat) : ∀ P, msgs (interleaved K P) = 2 * K * P := by
  have hm : ∀ (l1 l2 : List (Nat × List Msg)), msgs (l1 ++ l2) = msgs l1 + msgs l2 := by
    intro l1 l2; induction l1 with
    | nil => simp [msgs]
    | cons x t ih => simp [msgs, ih]; omega
  have hr : ∀ r k, msgs ((List.range k).map fun i => (i, part r)) = 2 * k := by
    intro r k; induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.map_append, hm, ih]; simp [msgs, part]; omega
  intro P; induction P with
  | zero => rfl
  | succ P ih =>
    have e : interleaved K (P + 1) = interleaved K P ++ round K P := by
      simp [interleaved, List.range_succ, List.flatMap_append]
    rw [e, hm, ih]; unfold round; rw [hr]; simp only [Nat.mul_add, Nat.mul_one]

theorem interleaved_lt (K P : Nat) : ∀ x ∈ interleaved K P, x.1 < K := by
  intro x hx; simp [interleaved, round] at hx; obtain ⟨_, _, i, hi, rfl⟩ := hx; exact hi

theorem interleaved_ne (K P : Nat) : ∀ x ∈ interleaved K P, x.2 ≠ [] := by
  intro x hx; simp [interleaved, round] at hx; obtain ⟨_, _, i, _, rfl⟩ := hx; simp [part]

/-- **Interleaved: new vs old.** K ≥ 2 inputs × P parts, interleaved, one timeslice from
the state `consumeAll` leaves: the arena makes at least `K·P(P−1)` relocation moves
(`+ K·P` below), the old cache at most `6·K·P` moves in all. -/
theorem interleaved_new_old (n K P : Nat) (hK : 2 ≤ K) :
    K * P * P ≤ (runNew n (interleaved K P)).2.moves + K * P ∧
    (runOld (interleaved K P)).2.moves ≤ 6 * K * P := by
  constructor
  · have h1 := reloc_lower (interleaved K P) (fresh n, 0) none (fresh_tail n) (interleaved_ne K P)
    have h2 := relocLB_interleaved K hK P []
    have hf : (fun j => ((fresh n, 0).1.cell j).cnt) = (fun _ => 0) := by funext j; rfl
    rw [hf] at h1
    simp only [List.append_nil, relocLB] at h2
    unfold runNew; omega
  · have := old_moves_le K _ (interleaved_lt K P)
    rw [msgs_interleaved] at this
    have e : 3 * (2 * K * P) = 6 * K * P := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    omega

/-- So for `P ≥ 8` parts the arena moves more than the old cache, and the gap grows as
`K·P²`. -/
theorem interleaved_worse (n K P : Nat) (hK : 2 ≤ K) (hP : 8 ≤ P) :
    (runOld (interleaved K P)).2.moves < (runNew n (interleaved K P)).2.moves := by
  obtain ⟨h1, h2⟩ := interleaved_new_old n K P hK
  have : K * P * 8 ≤ K * P * P := Nat.mul_le_mul_left _ hP
  have hKP : 1 ≤ K * P := Nat.mul_le_mul (by omega : 1 ≤ K) (by omega : 1 ≤ P)
  have e : 6 * K * P = 6 * (K * P) := by rw [Nat.mul_assoc]
  omega

/-! ## A candidate fix: no exact first-arrival reserve -/

/-- `appendToInput` without `ref.reserve(src.size())` on the first arrival
(SlotArena.cxx:56-58 removed; or a geometric reserve, `max(2·cap, size + n)`, which for
these traces behaves the same): the messages are pushed, the vector grows by doubling.
The relocation (when it happens) is unchanged. Not in O2; a candidate for ktf. -/
def appendCostG (a : Arena) (cap : Nat) (i s : Nat) : Vec × Cost :=
  let c := a.cell i
  let v0 : Vec := ⟨a.len, cap⟩
  let r1 : Vec × Cost :=
    if c.cnt ≠ 0 ∧ c.off + c.cnt ≠ a.len then
      ((v0.reserve (a.len + c.cnt)).1.pushN c.cnt |>.1,
       (v0.reserve (a.len + c.cnt)).2 + ((v0.reserve (a.len + c.cnt)).1.pushN c.cnt).2)
    else (v0, {})
  let r3 := r1.1.pushN s
  (r3.1, r1.2 + r3.2)

def appendCG (st : Arena × Nat) (x : Nat × List Msg) : (Arena × Nat) × Cost :=
  ((append st.1 x.1 x.2, (appendCostG st.1 st.2 x.1 x.2.length).1.cap),
   (appendCostG st.1 st.2 x.1 x.2.length).2 + { mutex := 1 })

/-- **With the candidate fix the in-order timeslice is linear again**: at most `3` moves
per message (`6K` for K inputs × one pair), against `K(K+1)` today. -/
theorem inOrder1_geo (n K : Nat) :
    (runW appendCG (fresh n, 0) (inOrder1 K)).1.1.len = 2 * K ∧
    Vec.Good ⟨(runW appendCG (fresh n, 0) (inOrder1 K)).1.1.len, (runW appendCG (fresh n, 0) (inOrder1 K)).1.2⟩ ∧
    (∀ j, K ≤ j → ((runW appendCG (fresh n, 0) (inOrder1 K)).1.1.cell j).cnt = 0) ∧
    (runW appendCG (fresh n, 0) (inOrder1 K)).2.moves ≤
      (runW appendCG (fresh n, 0) (inOrder1 K)).1.1.len + (runW appendCG (fresh n, 0) (inOrder1 K)).1.2 ∧
    (runW appendCG (fresh n, 0) (inOrder1 K)).2.moves ≤ 6 * K := by
  induction K with
  | zero => simp [inOrder1, runW, fresh, Vec.Good]
  | succ K ih =>
    obtain ⟨hl, hg, he, hm, -⟩ := ih
    have e : inOrder1 (K + 1) = inOrder1 K ++ [(K, part 0)] := by
      simp [inOrder1, List.range_succ]
    rw [e, runW_append]
    generalize runW appendCG (fresh n, 0) (inOrder1 K) = R at *
    obtain ⟨⟨a, cap⟩, k⟩ := R
    simp only at hl hg he hm
    have h0 : (a.cell K).cnt = 0 := he K (Nat.le_refl _)
    have hr : ¬ ((a.cell K).cnt ≠ 0 ∧ (a.cell K).off + (a.cell K).cnt ≠ a.len) := by omega
    have hac : appendCostG a cap K 2 = ((Vec.pushN ⟨a.len, cap⟩ 2).1, {} + (Vec.pushN ⟨a.len, cap⟩ 2).2) := by
      unfold appendCostG; simp only [if_neg hr]
    have hpot := Vec.pushN_pot ⟨a.len, cap⟩ 2 hg
    have hgood := Vec.pushN_good ⟨a.len, cap⟩ 2 hg
    have hlen := Vec.pushN_len ⟨a.len, cap⟩ 2
    have hlenA : (append a K (part 0)).len = a.len + 2 := by rw [append_len]; simp [h0, part]
    simp only [runW, appendCG, part, List.length_cons, List.length_nil, hac] at hlenA ⊢
    simp only [Cost.zero_add, Cost.add_moves] at *
    have hG := hgood; unfold Vec.Good at hG
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · unfold Vec.Good; simp only [hlenA]; omega
    · intro j hj
      rw [append_cell_ne _ _ (by omega)]; exact he j (by omega)
    · (try simp); omega
    · (try simp); omega

end DPL.Cost
