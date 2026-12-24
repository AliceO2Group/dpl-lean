import DplLean.Cost

/-!
# Cost of 828b3dec855a: a `ChannelResource` per header and per `ContainerRefObject`

**Where this is.** MT PR 3, O2 #16376 (merged): 828b3dec855a "DPL: give each header and chunk a
memory resource of its own", the bottom of #16376 (60f563fe39f3 on the PR branch); the lines
cited are the same at dev 97ae25d428d9. (First analysed as 4f5a3758460a, the same patch on the local
drafts on 3504e7a8dbca; the cited files are the same.) FairMQ is
`~/src/sw/SOURCES/FairMQ/none/0` (a34fa64d), boost 1.90.0
(`~/src/sw/SOURCES/boost/v1.90.0-alice1/0`).

**The code.**

* `fair::mq::ChannelResource` (fairmq/MemoryResources.h:54-110) is a transport pointer and a
  `boost::container::flat_map<void*, MessagePtr> messageMap` (:61). Constructing one allocates
  nothing. `do_allocate` (MemoryResources.cxx:18-21) creates the transport message and
  `setMessage` inserts it (:82-87); `getMessage` (:75-80) and `do_deallocate` (:95-98) erase.
  The map's storage is a `boost::container::vector`: an insert into a full one allocates
  `growth_factor_60` (boost/container/detail/next_capacity.hpp:72-74, `grow_factor_ratio`
  :33-63: `max(cap + 1, cap·8/5)`), moves the entries and frees the old storage; erase never
  shrinks; the destructor frees it. One entry is a pointer and a `unique_ptr`, 16 bytes.
* Before 828b3dec855a every header went through `o2::pmr::getTransportAllocator(transport)`,
  the transport's own resource, one per transport, alive for the whole device: its map keeps
  its capacity. After, a `ChannelResource` on the stack for each header:
  `DataAllocator::headerMessageFromOutput` (DataAllocator.cxx:135), the end of stream and the
  oldest-possible announcement (DataProcessingHelpers.cxx:62, :163), the headers of
  `LifetimeHelpers::enumerate` and `LifetimeHelpers::dummy` (LifetimeHelpers.cxx:447, :501); and one member `mChannelResource` per
  `ContainerRefObject` (MessageContext.h:270-271, :316), alive as long as the object, through
  which its vector allocates every buffer.

**The model.** `FMap` (size, capacity) with `insert`, `erase`, `destroy`, each returning an
`RCost`: heap allocations and frees of the map storage and their bytes, and `msgs`, transport
messages created (`CreateMessage`, shared memory or not: the payload / header allocations,
which 828b3dec855a does not change). A header: `CreateMessage`, insert, erase (`getMessage`),
and (after) destroy. A `ContainerRefObject` whose vector allocates `v` buffers: insert for the
first, then insert-new / erase-old per reallocation, erase at `finalize`, destroy.
`RCost.toCost` maps the map storage allocations onto `Cost.alloc` (they are vector buffer
allocations, as `Cost` counts them).

**Results.**

1. `header_after`: per header, after: exactly 1 `CreateMessage`, 1 malloc and 1 free of
   `E` (= 16) bytes, whatever the header (`b` bytes) and whatever the state of every other map
   (`header_after_indep`: the messages in flight elsewhere do not enter).
2. `header_before_warm`: before, on a warm shared map (capacity above what is in it), 1
   `CreateMessage` and nothing else; `header_overhead`: the difference is exactly +1 malloc and
   +1 free of `E` bytes; `header_msgs_same`: the message count is the same.
3. `shared_steady`: before, once the shared map's capacity reaches the most messages ever in
   it at once (`k`), any sequence of headers costs 0 mallocs; `shared_total_le`: from empty, a
   whole run with at most `k` in flight costs at most `2k` mallocs in total, whatever its length.
4. `cro_after`: a `ContainerRefObject` whose vector allocates `v` buffers costs `min v 2`
   map mallocs and as many frees (capacity 1, then 2: at most two entries, new and old buffer,
   are ever in its map), so at most its vector's allocations (`cro_le_vec`) and at most 2
   (`cro_le_two`); `v` `CreateMessage`s, as before (`cro_msgs`).
5. Per second at `R` messages of `P` parts each (`perSecond`): `R·P` extra mallocs and `R·P`
   extra frees for the headers, plus at most `2` each per `ContainerRefObject`; at R = 50 kHz,
   P = 1: 50 000 + 50 000 (`at50k`). Time is a parameter (`overheadNs`: `R·P·(tMalloc + tFree)`
   ns per second for the headers).

**Left out.** Which parts are built through a `ContainerRefObject` (make of a vector type,
`adoptContainer`) and how many buffers their vectors allocate (`v`: libc++ growth, `Cost.Vec`);
the allocator (a 16-byte free followed by a 16-byte malloc is likely served from a thread
cache); the transport messages themselves; the announcements and ends of stream per output
channel (one header each, counted as headers).
-/

namespace DPL.CostResource

/-- What a step costs: map storage mallocs, frees, their bytes, transport messages created. -/
structure RCost where
  mallocs : Nat := 0
  frees : Nat := 0
  bytes : Nat := 0
  msgs : Nat := 0
  deriving DecidableEq, Repr

instance : Add RCost where
  add a b := ⟨a.mallocs + b.mallocs, a.frees + b.frees, a.bytes + b.bytes, a.msgs + b.msgs⟩

instance : Zero RCost := ⟨{}⟩

@[simp] theorem add_mallocs (a b : RCost) : (a + b).mallocs = a.mallocs + b.mallocs := rfl
@[simp] theorem add_frees (a b : RCost) : (a + b).frees = a.frees + b.frees := rfl
@[simp] theorem add_bytes (a b : RCost) : (a + b).bytes = a.bytes + b.bytes := rfl
@[simp] theorem add_msgs (a b : RCost) : (a + b).msgs = a.msgs + b.msgs := rfl
@[simp] theorem zero_mallocs : (0 : RCost).mallocs = 0 := rfl
@[simp] theorem zero_frees : (0 : RCost).frees = 0 := rfl
@[simp] theorem zero_bytes : (0 : RCost).bytes = 0 := rfl
@[simp] theorem zero_msgs : (0 : RCost).msgs = 0 := rfl

/-- Onto the cost semantics of `Cost`: the map storage is a vector buffer (`Cost.alloc`). -/
def RCost.toCost (c : RCost) : DPL.Cost.Cost := { alloc := c.mallocs }

/-- The bytes of one `flat_map<void*, MessagePtr>` entry. -/
def E : Nat := 16

/-- `boost::container::vector` with `growth_factor_60`, full, one more element. -/
def nextCap (cap : Nat) : Nat := max (cap + 1) (cap * 8 / 5)

theorem nextCap_gt (c : Nat) : c < nextCap c := by unfold nextCap; omega
theorem nextCap_le (c k : Nat) (h : c < k) : nextCap c ≤ 2 * k := by unfold nextCap; omega

structure FMap where
  size : Nat
  cap : Nat
  deriving DecidableEq, Repr

def FMap.empty : FMap := ⟨0, 0⟩

/-- `messageMap[addr] = ...` for a new key (`setMessage`, MemoryResources.h:82-87). -/
def FMap.insert (m : FMap) : FMap × RCost :=
  if m.size < m.cap then (⟨m.size + 1, m.cap⟩, 0)
  else (⟨m.size + 1, nextCap m.cap⟩,
        { mallocs := 1, frees := if 0 < m.cap then 1 else 0, bytes := E * nextCap m.cap })

/-- `messageMap.erase(p)` (`getMessage`, `do_deallocate`): never shrinks. -/
def FMap.erase (m : FMap) : FMap × RCost := (⟨m.size - 1, m.cap⟩, 0)

/-- The destructor of the resource. -/
def FMap.destroy (m : FMap) : RCost := if 0 < m.cap then { frees := 1 } else 0

/-- A header (`o2::pmr::getMessage(o2::header::Stack{resource, ...})` of `b` bytes):
`do_allocate` = `CreateMessage(b)` + insert, then `getMessage` = erase. -/
def header (m : FMap) (_b : Nat) : FMap × RCost :=
  let (m1, c1) := m.insert
  let (m2, c2) := m1.erase
  (m2, { msgs := 1 } + c1 + c2)

/-- After 828b3dec855a: a fresh resource on the stack, destroyed at the end of the scope. -/
def headerAfter (b : Nat) : RCost :=
  let (m, c) := header FMap.empty b
  c + m.destroy

/-- Before: the transport's shared resource `m`. -/
def headerBefore (m : FMap) (b : Nat) : FMap × RCost := header m b

theorem header_after (b : Nat) : headerAfter b = { mallocs := 1, frees := 1, bytes := E, msgs := 1 } := by
  rfl

/-- Nothing outside the header's own resource enters its cost: whatever any other map holds
(the messages in flight there), the cost is the same. -/
theorem header_after_indep (b b' : Nat) (_others : List FMap) : headerAfter b = headerAfter b' := by
  rw [header_after, header_after]

theorem header_before_warm (m : FMap) (b : Nat) (h : m.size < m.cap) :
    (headerBefore m b).2 = { msgs := 1 } ∧ (headerBefore m b).1 = m := by
  simp only [headerBefore, header, FMap.insert, FMap.erase, h, ↓reduceIte]
  refine ⟨rfl, ?_⟩
  cases m; simp

/-- **The per-header overhead.** Against a warm shared map: exactly +1 malloc and +1 free, of
`E` bytes, for any header size; the transport message count is unchanged. -/
theorem header_overhead (m : FMap) (b : Nat) (h : m.size < m.cap) :
    (headerAfter b).mallocs = (headerBefore m b).2.mallocs + 1 ∧
    (headerAfter b).frees = (headerBefore m b).2.frees + 1 ∧
    (headerAfter b).bytes = (headerBefore m b).2.bytes + E ∧
    (headerAfter b).msgs = (headerBefore m b).2.msgs := by
  rw [header_after, (header_before_warm m b h).1]; decide

theorem header_msgs_same (m : FMap) (b : Nat) : (headerAfter b).msgs = (headerBefore m b).2.msgs := by
  rw [header_after]
  simp only [headerBefore, header, FMap.insert, FMap.erase]
  split <;> simp

/-! ## The shared map before: zero after warm-up -/

inductive Op | ins | era
  deriving DecidableEq, Repr

def apply (m : FMap) : Op → FMap × RCost
  | .ins => m.insert
  | .era => m.erase

def run : FMap → List Op → FMap × RCost
  | m, [] => (m, 0)
  | m, o :: os =>
    let (m1, c1) := apply m o
    let (m2, c2) := run m1 os
    (m2, c1 + c2)

/-- At most `k` messages in the map at any time along the ops. -/
def Bounded (k : Nat) : FMap → List Op → Prop
  | _, [] => True
  | m, o :: os => (apply m o).1.size ≤ k ∧ Bounded k (apply m o).1 os

theorem apply_cap (m : FMap) (o : Op) : m.cap ≤ (apply m o).1.cap := by
  cases o <;> simp only [apply, FMap.insert, FMap.erase] <;> try split
  all_goals simp
  exact Nat.le_of_lt (nextCap_gt _)

/-- **Before, steady state.** Once the shared map's capacity is at least the most messages ever
in it (`k`), any sequence of headers allocates nothing. -/
theorem shared_steady (k : Nat) : ∀ (os : List Op) (m : FMap), k ≤ m.cap → Bounded k m os →
    (run m os).2.mallocs = 0
  | [], _, _, _ => rfl
  | o :: os, m, hk, ⟨h1, h2⟩ => by
    have hc : (apply m o).2.mallocs = 0 := by
      cases o with
      | era => rfl
      | ins =>
        have : m.size < m.cap := by
          simp only [apply, FMap.insert] at h1; split at h1
          · assumption
          · simp at h1; omega
        simp [apply, FMap.insert, this]
    have ih := shared_steady k os (apply m o).1 (Nat.le_trans hk (apply_cap m o)) h2
    simp only [run, add_mallocs, hc, ih]

/-- **Before, the warm-up.** Along a run with at most `k` messages in the map at once, every
malloc raises the capacity, which stays at most `2k`. -/
theorem shared_total_le (k : Nat) : ∀ (os : List Op) (m : FMap), m.cap ≤ 2 * k → Bounded k m os →
    (run m os).2.mallocs + m.cap ≤ (run m os).1.cap ∧ (run m os).1.cap ≤ 2 * k
  | [], m, hc, _ => by simp [run]; exact hc
  | o :: os, m, hc, ⟨h1, h2⟩ => by
    have step : (apply m o).2.mallocs + m.cap ≤ (apply m o).1.cap ∧ (apply m o).1.cap ≤ 2 * k := by
      cases o with
      | era => simp [apply, FMap.erase]; exact hc
      | ins =>
        by_cases hlt : m.size < m.cap
        · simp [apply, FMap.insert, hlt]; exact hc
        · simp [apply, FMap.insert, hlt] at h1 ⊢
          have := nextCap_gt m.cap
          exact ⟨by omega, nextCap_le m.cap k (by omega)⟩
    have ih := shared_total_le k os (apply m o).1 step.2 h2
    simp only [run, add_mallocs]
    constructor <;> omega

/-- From empty, a whole run with at most `k` messages in the shared map at once allocates at
most `2k` times, however many headers it builds. -/
theorem shared_total_from_empty (k : Nat) (os : List Op) (h : Bounded k FMap.empty os) :
    (run FMap.empty os).2.mallocs ≤ 2 * k := by
  have := shared_total_le k os FMap.empty (by simp [FMap.empty]) h
  simp only [FMap.empty] at this ⊢; omega

/-! ## A `ContainerRefObject` after -/

/-- The vector's reallocations: allocate the new buffer (insert), free the old one (erase). -/
def regrow : Nat → FMap → FMap × RCost
  | 0, m => (m, 0)
  | n + 1, m =>
    let (m1, c1) := m.insert
    let (m2, c2) := m1.erase
    let (m3, c3) := regrow n m2
    (m3, { msgs := 1 } + c1 + c2 + c3)

/-- A `ContainerRefObject` whose vector allocates `v` buffers (`v = 0`: never allocated): the
first insert, `v - 1` reallocations, the erase of `finalize` (`getMessage`), the destructor. -/
def cro : Nat → RCost
  | 0 => FMap.empty.destroy
  | v + 1 =>
    let (m1, c1) := FMap.empty.insert
    let (m2, c2) := regrow v m1
    let (m3, c3) := m2.erase
    { msgs := 1 } + c1 + c2 + c3 + m3.destroy

theorem regrow_two (n : Nat) : regrow n ⟨1, 2⟩ = (⟨1, 2⟩, { msgs := n }) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [regrow, FMap.insert, FMap.erase]
    simp only [show (1 : Nat) < 2 from by omega, ↓reduceIte]
    rw [ih]
    show (_, _) = (_, _)
    congr 1
    show RCost.mk _ _ _ _ = RCost.mk _ _ _ _
    simp only [HAdd.hAdd, Add.add]; simp; omega

theorem cro_after (v : Nat) :
    (cro v).mallocs = min v 2 ∧ (cro v).frees = min v 2 ∧ (cro v).msgs = v := by
  match v with
  | 0 => decide
  | 1 => decide
  | n + 2 =>
    have h : regrow (n + 1) ⟨1, 1⟩ = (⟨1, 2⟩, { mallocs := 1, frees := 1, bytes := E * 2, msgs := n + 1 }) := by
      simp only [regrow, FMap.insert, FMap.erase]
      simp only [show ¬ (1 : Nat) < 1 from by omega, ↓reduceIte]
      rw [show nextCap 1 = 2 from rfl, show (1 + 1 - 1 : Nat) = 1 from rfl, regrow_two]
      show (_, _) = (_, _)
      congr 1
      show RCost.mk _ _ _ _ = RCost.mk _ _ _ _
      simp only [HAdd.hAdd, Add.add]; simp [show (0 : RCost) = {} from rfl, E]; omega
    simp only [cro, FMap.empty, FMap.insert, show ¬ (0 : Nat) < 0 from by omega, ↓reduceIte]
    rw [show nextCap 0 = 1 from rfl, show (0 + 1 : Nat) = 1 from rfl, h]
    simp [FMap.erase, FMap.destroy, show (0 : RCost) = {} from rfl]
    omega

theorem cro_le_vec (v : Nat) : (cro v).mallocs ≤ v := by rw [(cro_after v).1]; omega
theorem cro_le_two (v : Nat) : (cro v).mallocs ≤ 2 := by rw [(cro_after v).1]; omega
theorem cro_msgs (v : Nat) : (cro v).msgs = v := (cro_after v).2.2

/-! ## Per second -/

/-- Extra heap operations per second, after against a warm before: `R` messages per second,
`P` header parts each, `C` of them built through a `ContainerRefObject` whose vector allocates
`v` buffers. -/
def perSecond (R P C v : Nat) : RCost :=
  { mallocs := R * P * (headerAfter 0).mallocs + R * C * (cro v).mallocs,
    frees := R * P * (headerAfter 0).frees + R * C * (cro v).frees,
    bytes := R * P * E + R * C * (cro v).bytes }

theorem perSecond_headers (R P : Nat) :
    (perSecond R P 0 0).mallocs = R * P ∧ (perSecond R P 0 0).frees = R * P := by
  simp [perSecond, header_after]

theorem perSecond_bound (R P C v : Nat) :
    (perSecond R P C v).mallocs ≤ R * P + 2 * R * C ∧ (perSecond R P C v).frees ≤ R * P + 2 * R * C := by
  have h1 := (cro_after v).1; have h2 := (cro_after v).2.1
  simp only [perSecond, header_after, h1, h2]
  constructor
  · have : R * C * min v 2 ≤ R * C * 2 := Nat.mul_le_mul_left _ (by omega)
    have e : R * C * 2 = 2 * R * C := by rw [Nat.mul_comm, ← Nat.mul_assoc]
    omega
  · have : R * C * min v 2 ≤ R * C * 2 := Nat.mul_le_mul_left _ (by omega)
    have e : R * C * 2 = 2 * R * C := by rw [Nat.mul_comm, ← Nat.mul_assoc]
    omega

/-- At 50 kHz with one part per message: 50 000 mallocs and 50 000 frees per second more. -/
theorem at50k : (perSecond 50000 1 0 0).mallocs = 50000 ∧ (perSecond 50000 1 0 0).frees = 50000 :=
  perSecond_headers 50000 1

/-- The time the headers add per second, in ns, given the cost of one malloc and one free of
16 bytes (measured elsewhere). -/
def overheadNs (R P tMalloc tFree : Nat) : Nat :=
  (perSecond R P 0 0).mallocs * tMalloc + (perSecond R P 0 0).frees * tFree

theorem overheadNs_eq (R P tMalloc tFree : Nat) :
    overheadNs R P tMalloc tFree = R * P * (tMalloc + tFree) := by
  simp [overheadNs, perSecond_headers, Nat.mul_add]

theorem toCost_header : (headerAfter 0).toCost.alloc = 1 := by rw [header_after]; rfl

end DPL.CostResource
