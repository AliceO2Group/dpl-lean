import DplLean.Topology
import DplLean.RoutingCost

/-!
# Route order: the unstable edge sort and which input wins an overlap

C++ (O2 remote/dev e0117406d359; the sort is fixed on remote/dev 73f2b83c8f62, see below):
* `WorkflowHelpers::sortEdges` (WorkflowHelpers.cxx:937-961): `std::sort` (not stable) of
  the logical edges for the inputs, by `(consumer, timeIndex, producer, producerTimeIndex)`
  (`inSorter`, :952-957).  Edges with the same key — one consumer fed twice by the same
  producer, through two different outputs — come out in an unspecified order.
* `DeviceSpecHelpers::processInEdgeActions` (DeviceSpecHelpers.cxx:1006-1030) walks the
  edges in that order and appends a route for the edge's input unless the device already
  has one for that `consumerInputIndex` (`appendInputRouteToDestDeviceChannel`,
  :955-999).  So a device's routes (`DeviceSpec::inputs`, the relayer's route order,
  `createDistinctRouteIndex`) are its inputs ordered by the key of their first edge — the
  producer index, not the declaration order — ties in any order.
* The relayer gives a message to the first matching route (`Routing.route_first`), so
  the order decides overlaps.

Model: a route is an identity (`inputSpecIndex`), the key of its first edge, and what it
accepts; an order the sort may produce is any permutation sorted by key (`SortOf`).

Theorems:
* (a) `pick_disjoint`: when no two routes accept a common message, every order routes
  every message to the same input (not only sorted ones).
* (b) `pick_minUnique`: the routing of a message `x` is the same in all orders the sort
  may produce when among the routes accepting `x` exactly one has the least key;
  `pick_tie`: conversely, when two routes accepting `x` share the least key, the sort can
  produce an order giving `x` to either.  So the result depends on the tie order exactly
  for messages accepted by two routes fed first by the same producer (the least such).
* `checked_indep`: for concrete and data-type routes, overlapping means containment, and
  every two orders that pass the shadowed-input check of O2 07a85e1d0b02
  (`shadowedInputRoutes`; on dev as ed96b9425bee, the same code) route every message identically.  The verdict of
  the check itself depends on the tie order (`tie_verdict`).
* `selfForward_dead` (O2): the check passes, yet an input fed only by a forward from its
  own consumer starves.
* The fix (O2 fb85e77a02c9, **on dev**: merged unchanged as #16351, 73f2b83c8f62): the
  comparator ends with the declaration
  index, so the sort has one result (`sortKD_perm`, `pick_fixed`), unchanged where there
  was no tie (`pick_fixed_old`), ties to the input declared first (`pick_fixed_decl`,
  `tie_fixed`), and the check's verdict no longer depends on the tie order
  (`fixed_checked`).
* `fast_pick` / `fast_minUnique`: the hashed lookup of O2 5866582c71d2 (on dev: merged
  unchanged as #16353, 48d52e16c427) is the scan for whatever order the sort produced (`RoutingCost.fast_eq`), so it is
  order dependent exactly where the scan is.

Finding O1 (`tie_example`, `tie_verdict`, `tie_routing`): `A` outputs `TST/A/1` and
`TST/A/2`; `B` declares `a: TST/A/1` and `b: TST/A` (any subspec).  `constructGraph` gives
`A→B(a, TST/A/1)`, `A→B(b, TST/A/2)`, `B→B(b, forward of TST/A/1)`; the first two have the
same sort key, so `B`'s routes are `[a, b]` or `[b, a]`.  `[a, b]`: `TST/A/1` → `a`,
`TST/A/2` → `b`, and the check passes.  `[b, a]`: on `dev`, `b` takes both and `a`
starves; with 07a85e1d0b02 the topology is rejected.  Which one happened was up to the
standard library's `std::sort` (both libstdc++ and libc++ use introsort, which does not
keep equal keys in order once the range is above the small-sort cutoff).  On dev since
73f2b83c8f62 (#16351) the order is `[a, b]` whatever the sort (`Tie.tie_fixed`); O2 (the
self-forward) is not on dev; the shadowed-input check 07a85e1d0b02 is, merged as ed96b9425bee
(the same `acceptedData` and `shadowedInputRoutes`, one more test case).
-/

namespace DPL.Data.RO

open DPL.Data

/-! ## Orders and the first match -/

/-- A route: its identity (`InputRoute::inputSpecIndex`), the sort key of its first edge,
and what it accepts. -/
structure R (X : Type) where
  id : Nat
  key : Nat
  acc : X → Bool

/-- The input the relayer gives `x` to: the first route accepting it. -/
def pick {X : Type} (L : List (R X)) (x : X) : Option Nat := (L.find? (·.acc x)).map (·.id)

/-- Sorted by key. -/
def Sorted {X : Type} (L : List (R X)) : Prop := L.Pairwise (fun a b => a.key ≤ b.key)

/-- `L'` is an order `std::sort` may produce from `L`. -/
def SortOf {X : Type} (L L' : List (R X)) : Prop := L'.Perm L ∧ Sorted L'

/-- The element `find?` returns is related to every later element that satisfies `p`. -/
theorem find?_pairwise {α : Type} (r : α → α → Prop) (p : α → Bool) :
    ∀ (L : List α), L.Pairwise r → ∀ a, L.find? p = some a → ∀ c ∈ L, p c = true → c = a ∨ r a c := by
  intro L
  induction L with
  | nil => simp
  | cons b L ih =>
    intro hp a ha c hc hpc
    rw [List.pairwise_cons] at hp
    by_cases hb : p b = true
    · rw [List.find?_cons_of_pos hb] at ha
      cases ha
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (hp.1 c hc)
    · rw [List.find?_cons_of_neg hb] at ha
      rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd hpc hb
      · exact ih hp.2 a ha c hc hpc

theorem find?_none_perm {α : Type} (p : α → Bool) (L L' : List α) (hp : L.Perm L') :
    L.find? p = none ↔ L'.find? p = none := by
  simp only [List.find?_eq_none]
  exact ⟨fun h x hx => h x (hp.mem_iff.2 hx), fun h x hx => h x (hp.mem_iff.1 hx)⟩

/-- **(a) No overlap: the order does not matter.** -/
theorem pick_disjoint {X : Type} (L L' : List (R X)) (hp : L'.Perm L) (x : X)
    (hd : ∀ a ∈ L, ∀ b ∈ L, a.acc x = true → b.acc x = true → a = b) :
    pick L' x = pick L x := by
  unfold pick
  cases h1 : L'.find? (·.acc x) with
  | none => rw [(find?_none_perm _ _ _ hp).1 h1]
  | some a =>
    have ha := List.mem_of_find?_eq_some h1
    have hpa := List.find?_some h1
    cases h2 : L.find? (·.acc x) with
    | none =>
      rw [List.find?_eq_none] at h2
      exact absurd hpa (h2 a (hp.mem_iff.1 ha))
    | some b =>
      have hb := List.mem_of_find?_eq_some h2
      have hpb := List.find?_some h2
      rw [hd a (hp.mem_iff.1 ha) b hb hpa hpb]

/-- Among the routes accepting `x`, exactly one has the least key. -/
def MinUnique {X : Type} (L : List (R X)) (x : X) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a.acc x = true → b.acc x = true → (∀ c ∈ L, c.acc x = true → a.key ≤ c.key) →
    b.key = a.key → a = b

/-- **(b) The tie order does not matter when the least key among the accepting routes is
unique**: every two orders the sort may produce route `x` alike. -/
theorem pick_minUnique {X : Type} (L L1 L2 : List (R X)) (h1 : SortOf L L1) (h2 : SortOf L L2) (x : X)
    (hu : MinUnique L x) : pick L1 x = pick L2 x := by
  unfold pick
  have hp : L1.Perm L2 := h1.1.trans h2.1.symm
  cases e1 : L1.find? (·.acc x) with
  | none => rw [(find?_none_perm _ _ _ hp).1 e1]
  | some a =>
    have ha := List.mem_of_find?_eq_some e1
    have hpa := List.find?_some e1
    cases e2 : L2.find? (·.acc x) with
    | none =>
      rw [List.find?_eq_none] at e2
      exact absurd hpa (e2 a (hp.mem_iff.1 ha))
    | some b =>
      have hb := List.mem_of_find?_eq_some e2
      have hpb := List.find?_some e2
      have m1 := find?_pairwise _ _ L1 h1.2 a e1
      have m2 := find?_pairwise _ _ L2 h2.2 b e2
      have hab : a.key ≤ b.key := by
        rcases m1 b (hp.mem_iff.2 hb) hpb with rfl | h
        · exact Nat.le_refl _
        · exact h
      have hba : b.key ≤ a.key := by
        rcases m2 a (hp.mem_iff.1 ha) hpa with rfl | h
        · exact Nat.le_refl _
        · exact h
      have hmin : ∀ c ∈ L, c.acc x = true → a.key ≤ c.key := by
        intro c hc hpc
        rcases m1 c (h1.1.mem_iff.2 hc) hpc with rfl | h
        · exact Nat.le_refl _
        · exact h
      rw [hu a (h1.1.mem_iff.1 ha) b (h1.1.mem_iff.1 (hp.mem_iff.2 hb)) hpa hpb hmin (by omega)]

theorem disjoint_minUnique {X : Type} (L : List (R X)) (x : X)
    (hd : ∀ a ∈ L, ∀ b ∈ L, a.acc x = true → b.acc x = true → a = b) : MinUnique L x :=
  fun a ha b hb hpa hpb _ _ => hd a ha b hb hpa hpb

/-! ### Conversely: a tie at the least key can go either way -/

/-- The sort with a tie-break putting route `f` first, `s` second. -/
def tb (f s : Nat) (c : R X) : Nat := if c.id = f then 0 else if c.id = s then 1 else 2

def leT (f s : Nat) (a b : R X) : Bool := a.key < b.key || (a.key == b.key && tb f s a ≤ tb f s b)

theorem leT_trans (f s : Nat) (a b c : R X) : leT f s a b = true → leT f s b c = true → leT f s a c = true := by
  simp only [leT, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  intro h1 h2; omega

theorem leT_total (f s : Nat) (a b : R X) : (leT f s a b || leT f s b a) = true := by
  simp only [leT, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem id_inj {X : Type} (L : List (R X)) (hn : (L.map (·.id)).Nodup) (a b : R X) (ha : a ∈ L) (hb : b ∈ L)
    (he : a.id = b.id) : a = b := by
  induction L with
  | nil => simp at ha
  | cons c L ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · rw [h1, h2]
    · exact absurd ⟨b, h2, by rw [← he, h1]⟩ hn.1
    · exact absurd ⟨a, h1, by rw [he, h2]⟩ hn.1
    · exact ih hn.2 h1 h2

/-- The order sorted with `f` first among equal keys sends `x` to `f`'s route. -/
theorem pick_first {X : Type} (L : List (R X)) (hn : (L.map (·.id)).Nodup) (x : X) (a : R X) (ha : a ∈ L)
    (hpa : a.acc x = true) (hmin : ∀ c ∈ L, c.acc x = true → a.key ≤ c.key) (s : Nat) :
    SortOf L (L.mergeSort (leT a.id s)) ∧ pick (L.mergeSort (leT a.id s)) x = some a.id := by
  have hperm := List.mergeSort_perm L (leT a.id s)
  have hsort := List.pairwise_mergeSort (le := leT a.id s) (leT_trans a.id s) (leT_total a.id s) L
  refine ⟨⟨hperm, ?_⟩, ?_⟩
  · refine hsort.imp ?_
    intro u v h
    simp only [leT, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    omega
  · unfold pick
    cases e : (L.mergeSort (leT a.id s)).find? (·.acc x) with
    | none =>
      rw [List.find?_eq_none] at e
      exact absurd hpa (e a (hperm.mem_iff.2 ha))
    | some b =>
      have hb := hperm.mem_iff.1 (List.mem_of_find?_eq_some e)
      have hpb := List.find?_some e
      rcases find?_pairwise _ _ _ hsort b e a (hperm.mem_iff.2 ha) hpa with rfl | h
      · rfl
      · have hk := hmin b hb hpb
        simp only [leT, tb, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        have : b.id = a.id := by
          rcases h with h | ⟨-, h⟩
          · omega
          · by_cases hb' : b.id = a.id
            · exact hb'
            · simp [hb'] at h; split at h <;> omega
        simp [id_inj L hn b a hb ha this]

/-- **(b), conversely**: two routes accepting `x` with the least key: the sort can produce
an order giving `x` to either. -/
theorem pick_tie {X : Type} (L : List (R X)) (hn : (L.map (·.id)).Nodup) (x : X) (a b : R X)
    (ha : a ∈ L) (hb : b ∈ L) (hpa : a.acc x = true) (hpb : b.acc x = true) (hab : a.id ≠ b.id)
    (hk : a.key = b.key) (hmin : ∀ c ∈ L, c.acc x = true → a.key ≤ c.key) :
    ∃ L1 L2, SortOf L L1 ∧ SortOf L L2 ∧ pick L1 x = some a.id ∧ pick L2 x = some b.id ∧
      pick L1 x ≠ pick L2 x := by
  obtain ⟨s1, p1⟩ := pick_first L hn x a ha hpa hmin b.id
  obtain ⟨s2, p2⟩ := pick_first L hn x b hb hpb (fun c hc hpc => hk ▸ hmin c hc hpc) a.id
  exact ⟨_, _, s1, s2, p1, p2, by rw [p1, p2]; simp [hab]⟩

/-! ## The relayer's scan and the hashed lookup, in route identities -/

/-- `Routing.firstFrom` over the routes' predicates, read as route identities. -/
theorem firstFrom_pick (L : List (R (DataHeader × DPH))) (ri : Nat) (h : DataHeader) (p : DPH) :
    (firstFrom (L.map fun r => fun h p => r.acc (h, p)) ri h p).map (fun i => (L.getD (i - ri) ⟨0, 0, fun _ => false⟩).id) =
      (L.find? (·.acc (h, p))).map (·.id) := by
  induction L generalizing ri with
  | nil => rfl
  | cons r L ih =>
    simp only [List.map_cons, firstFrom]
    by_cases hr : r.acc (h, p) = true
    · simp [hr]
    · have hc : (r :: L).find? (·.acc (h, p)) = L.find? (·.acc (h, p)) := List.find?_cons_of_neg hr
      rw [hc, ← ih (ri + 1)]
      simp only [hr, Bool.false_eq_true, ite_false]
      cases hf : firstFrom (List.map (fun r => fun h p => r.acc (h, p)) L) (ri + 1) h p with
      | none => rfl
      | some i =>
        have := (firstFrom_ge _ _ h p i hf).1
        have e : i - ri = (i - (ri + 1)) + 1 := by omega
        simp [e]

/-- A route as the hashed lookup of 5866582c71d2 (#16353, on dev) sees it. -/
structure RR where
  rk : RC.RK
  id : Nat
  key : Nat

def RR.toR (r : RR) : R (DataHeader × DPH) := ⟨r.id, r.key, fun x => r.rk.pred x.1 x.2⟩

def fastPick (L : List RR) (h : DataHeader) (p : DPH) : Option Nat :=
  (RC.fastRoute (L.map (·.rk)) h p).map fun i => ((L.map RR.toR).getD i ⟨0, 0, fun _ => false⟩).id

/-- **The hashed lookup is the scan, in whatever order the sort produced.** -/
theorem fast_pick (L : List RR) (h : DataHeader) (p : DPH) : fastPick L h p = pick (L.map RR.toR) (h, p) := by
  unfold fastPick
  unfold pick
  rw [RC.fast_eq, ← firstFrom_pick (L.map RR.toR) 0 h p]
  simp [List.map_map, Function.comp_def, RR.toR]

/-- So the hashed lookup is order independent exactly where the scan is. -/
theorem fast_minUnique (L L1 L2 : List RR) (h1 : SortOf (L.map RR.toR) (L1.map RR.toR))
    (h2 : SortOf (L.map RR.toR) (L2.map RR.toR)) (h : DataHeader) (p : DPH) (hu : MinUnique (L.map RR.toR) (h, p)) :
    fastPick L1 h p = fastPick L2 h p := by
  rw [fast_pick, fast_pick]; exact pick_minUnique _ _ _ h1 h2 _ hu

/-! ## Concrete and data-type routes, and the shadowed-input check of 07a85e1d0b02 -/

/-- What a concrete or data-type route accepts (`acceptedData` of 07a85e1d0b02): a data
type and, for a concrete matcher, the subspec. -/
structure CR where
  id : Nat
  t : CDTM
  s : Option Nat

/-- A message as these routes see it: its data type and subspec. -/
def CR.acc (c : CR) (x : CDTM × Nat) : Bool := c.t == x.1 && (c.s.isNone || c.s == some x.2)

/-- `e` shadows a later `l`: `l` accepts only what `e` accepts (07a85e1d0b02, the test in
`shadowedInputRoutes`). -/
def shadows (e l : CR) : Prop := e.t = l.t ∧ (e.s = none ∨ e.s = l.s)

/-- The check passes: no route shadows a later one. -/
def NoShadow (L : List CR) : Prop := L.Pairwise fun e l => ¬ shadows e l

def pickC (L : List CR) (x : CDTM × Nat) : Option Nat := (L.find? (·.acc x)).map (·.id)

/-- **The check makes the routing order independent**: any two orders of the same routes
that both pass the shadowed-input check route every message to the same input. -/
theorem checked_indep (L1 L2 : List CR) (hp : L1.Perm L2) (h1 : NoShadow L1) (h2 : NoShadow L2)
    (x : CDTM × Nat) : pickC L1 x = pickC L2 x := by
  unfold pickC
  cases e1 : L1.find? (·.acc x) with
  | none => rw [(find?_none_perm _ _ _ hp).1 e1]
  | some a =>
    have ha := List.mem_of_find?_eq_some e1
    have hpa := List.find?_some e1
    cases e2 : L2.find? (·.acc x) with
    | none =>
      rw [List.find?_eq_none] at e2
      exact absurd hpa (e2 a (hp.mem_iff.1 ha))
    | some b =>
      have hb := List.mem_of_find?_eq_some e2
      have hpb := List.find?_some e2
      by_cases hab : b = a
      · rw [hab]
      · exfalso
        have n1 := (find?_pairwise _ _ L1 h1 a e1 b (hp.mem_iff.2 hb) hpb).resolve_left hab
        have n2 := (find?_pairwise _ _ L2 h2 b e2 a (hp.mem_iff.1 ha) hpa).resolve_left (Ne.symm hab)
        simp only [CR.acc, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hpa hpb
        have ht : a.t = b.t := by rw [hpa.1, hpb.1]
        rcases hpa.2 with ha2 | ha2
        · exact n1 ⟨ht, Or.inl ha2⟩
        · rcases hpb.2 with hb2 | hb2
          · exact n2 ⟨ht.symm, Or.inl hb2⟩
          · exact n1 ⟨ht, Or.inr (by rw [ha2, hb2])⟩

/-! ## The fix: a total sort key

O2 fb85e77a02c9 "DPL: sort topology edges deterministically" (session sortfix, on remote/dev
e0117406d359; merged unchanged as #16351, 73f2b83c8f62, now on dev: WorkflowHelpers.cxx:937-961
there): `inSorter` and `outSorter` (`WorkflowHelpers::sortEdges`) end with
`consumerInputIndex, outputGlobalIndex`.  `constructGraph` adds one edge per (consumer,
input, available output, time indices) and an output is available at most once at a time,
so the whole key is unique to an edge: the comparator is a strict total order, and
`std::sort` (stable or not, whatever the order of the edges it is given) has a single
result.  The first edge of each input therefore comes in the order (key, declaration index),
the declaration index being the route's `id` (`inputSpecIndex = consumerInputIndex`).

* `kd_unique`: two orders of the same elements sorted by a key with an injective last
  component are equal; `sortKD_perm`: the sort of any permutation is the same list.
* `sortOfD_unique` / `pick_fixed`: one order of the routes, so every message goes to the
  same input whatever the order of the edges.
* `pick_fixed_old`: where the least key among the accepting routes is unique (no tie), the
  fix routes as every order the old sort could produce (`sortOfD_sortOf`).
* `pick_fixed_decl`: in a tie, the input declared first wins.
* `fixed_checked`: the verdict of the shadowed-input check of 07a85e1d0b02 and the routing
  are the same for every order the fixed sort may produce; so whenever one passes, every
  pair of them satisfies `checked_indep`'s premise.
* `Tie.tie_fixed`: on O1, every order of the edges sorts to `[e0, e1, e2]`, `B`'s routes
  are `[a, b]`, and the check passes. -/

/-- Lexicographic `(k, d)`. -/
def leKD {α : Type} (k d : α → Nat) (a b : α) : Bool := k a < k b || (k a == k b && d a ≤ d b)

theorem leKD_trans {α : Type} (k d : α → Nat) (a b c : α) :
    leKD k d a b = true → leKD k d b c = true → leKD k d a c = true := by
  simp only [leKD, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  intro h1 h2; omega

theorem leKD_total {α : Type} (k d : α → Nat) (a b : α) : (leKD k d a b || leKD k d b a) = true := by
  simp only [leKD, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem inj_of_nodup_map {α : Type} (d : α → Nat) (L : List α) (hn : (L.map d).Nodup) (a b : α)
    (ha : a ∈ L) (hb : b ∈ L) (he : d a = d b) : a = b := by
  induction L with
  | nil => simp at ha
  | cons c L ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · rw [h1, h2]
    · exact absurd ⟨b, h2, by rw [← he, h1]⟩ hn.1
    · exact absurd ⟨a, h1, by rw [he, h2]⟩ hn.1
    · exact ih hn.2 h1 h2

/-- **A total key has one sorted order**: two permutations of `L` sorted by `(k, d)`, `d`
injective on `L`, are equal. -/
theorem kd_unique {α : Type} (k d : α → Nat) (L L1 L2 : List α) (hn : (L.map d).Nodup)
    (h1 : L1.Perm L) (s1 : L1.Pairwise fun a b => leKD k d a b = true)
    (h2 : L2.Perm L) (s2 : L2.Pairwise fun a b => leKD k d a b = true) : L1 = L2 := by
  apply List.Perm.eq_of_pairwise _ s1 s2 (h1.trans h2.symm)
  intro a b ha hb hab hba
  apply inj_of_nodup_map d L hn a b (h1.mem_iff.1 ha) (h2.mem_iff.1 hb)
  simp only [leKD, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab hba
  omega

/-- The fixed sort. -/
def sortKD {α : Type} (k d : α → Nat) (L : List α) : List α := L.mergeSort (leKD k d)

theorem sortKD_sorted {α : Type} (k d : α → Nat) (L : List α) :
    (sortKD k d L).Perm L ∧ (sortKD k d L).Pairwise fun a b => leKD k d a b = true :=
  ⟨List.mergeSort_perm L _, List.pairwise_mergeSort (leKD_trans k d) (leKD_total k d) L⟩

/-- **Deterministic**: the fixed sort of any permutation of the input is the same. -/
theorem sortKD_perm {α : Type} (k d : α → Nat) (L L' : List α) (hn : (L.map d).Nodup) (hp : L'.Perm L) :
    sortKD k d L' = sortKD k d L :=
  kd_unique k d L _ _ hn ((sortKD_sorted k d L').1.trans hp) (sortKD_sorted k d L').2
    (sortKD_sorted k d L).1 (sortKD_sorted k d L).2

/-- `L'` is an order `std::sort` with the fixed comparator may produce from `L`: the
routes by (key of the first edge, declaration index). -/
def SortOfD {X : Type} (L L' : List (R X)) : Prop :=
  L'.Perm L ∧ L'.Pairwise fun a b => leKD (·.key) (·.id) a b = true

/-- **(c) The fix leaves one order.** -/
theorem sortOfD_unique {X : Type} (L L1 L2 : List (R X)) (hn : (L.map (·.id)).Nodup)
    (h1 : SortOfD L L1) (h2 : SortOfD L L2) : L1 = L2 :=
  kd_unique _ _ L L1 L2 hn h1.1 h1.2 h2.1 h2.2

/-- **Routing is deterministic**: whatever the order of the edges (`L'` any permutation of
`L`), every message goes to the same input. -/
theorem pick_fixed {X : Type} (L L' L1 L2 : List (R X)) (hn : (L.map (·.id)).Nodup) (hp : L'.Perm L)
    (h1 : SortOfD L L1) (h2 : SortOfD L' L2) (x : X) : pick L1 x = pick L2 x := by
  rw [sortOfD_unique L L1 L2 hn h1 ⟨h2.1.trans hp, h2.2⟩]

/-- The fixed order is one the old sort could produce. -/
theorem sortOfD_sortOf {X : Type} (L L' : List (R X)) (h : SortOfD L L') : SortOf L L' := by
  refine ⟨h.1, h.2.imp ?_⟩
  intro a b hab
  simp only [leKD, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab
  omega

/-- **Unchanged without ties**: where among the routes accepting `x` exactly one has the
least key, the fix routes `x` as every order of the old sort. -/
theorem pick_fixed_old {X : Type} (L L1 L2 : List (R X)) (h1 : SortOfD L L1) (h2 : SortOf L L2) (x : X)
    (hu : MinUnique L x) : pick L1 x = pick L2 x :=
  pick_minUnique L L1 L2 (sortOfD_sortOf L L1 h1) h2 x hu

/-- **In a tie, the input declared first wins**: `x` goes to the accepting route least by
(key, declaration index). -/
theorem pick_fixed_decl {X : Type} (L L1 : List (R X)) (hn : (L.map (·.id)).Nodup) (h1 : SortOfD L L1)
    (x : X) (a : R X) (ha : a ∈ L) (hpa : a.acc x = true)
    (hmin : ∀ c ∈ L, c.acc x = true → a.key < c.key ∨ (a.key = c.key ∧ a.id ≤ c.id)) :
    pick L1 x = some a.id := by
  unfold pick
  cases e : L1.find? (·.acc x) with
  | none =>
    rw [List.find?_eq_none] at e
    exact absurd hpa (e a (h1.1.mem_iff.2 ha))
  | some b =>
    have hb := h1.1.mem_iff.1 (List.mem_of_find?_eq_some e)
    have hpb := List.find?_some e
    have hab := hmin b hb hpb
    rcases find?_pairwise _ _ _ h1.2 b e a (h1.1.mem_iff.2 ha) hpa with rfl | h
    · rfl
    · simp only [leKD, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have : b.id = a.id := by omega
      simp [inj_of_nodup_map _ L hn b a hb ha this]

/-- **The check of 07a85e1d0b02 on top of the fix**: routes `CR` with the key `key` of their
first edge; every two orders the fixed sort may produce are equal, so they get the same
verdict and route alike, and when one passes the check the pair satisfies `checked_indep`'s
premise. -/
theorem fixed_checked (key : CR → Nat) (L L1 L2 : List CR) (hn : (L.map (·.id)).Nodup)
    (h1 : L1.Perm L) (s1 : L1.Pairwise fun a b => leKD key (·.id) a b = true)
    (h2 : L2.Perm L) (s2 : L2.Pairwise fun a b => leKD key (·.id) a b = true) :
    L1 = L2 ∧ (NoShadow L1 ↔ NoShadow L2) ∧ (NoShadow L1 → NoShadow L1 ∧ NoShadow L2) ∧
      ∀ x, pickC L1 x = pickC L2 x := by
  have e := kd_unique key (·.id) L L1 L2 hn h1 s1 h2 s2
  subst e
  exact ⟨rfl, Iff.rfl, fun h => ⟨h, h⟩, fun _ => rfl⟩

/-! ## Finding O1: a tie between overlapping inputs -/

namespace Tie
open DPL.Data.Topo

def out1 : OutputSpec := ⟨[], .concrete (cdm "TST" "A" 1), .timeframe⟩
def out2 : OutputSpec := ⟨[], .concrete (cdm "TST" "A" 2), .timeframe⟩
def inA : InputSpec := ⟨"a".toList, .concrete (cdm "TST" "A" 1), .timeframe, []⟩
def inB : InputSpec := ⟨"b".toList, .tree (ddmType (cdtm "TST" "A")), .timeframe, []⟩

/-- `A` (index 0) outputs `TST/A/1`, `TST/A/2`; `B` (index 1) declares `a: TST/A/1`, `b: TST/A`. -/
def W : List DPSpec := [⟨[], [out1, out2]⟩, ⟨[inA, inB], []⟩]

def e0 : Topo.Edge := ⟨0, 1, 0, 0, false⟩
def e1 : Topo.Edge := ⟨0, 1, 1, 1, false⟩
def e2 : Topo.Edge := ⟨1, 1, 0, 1, true⟩

/-- `inSorter` (WorkflowHelpers.cxx:952-957), no pipelining: `(consumer, producer)`. -/
def inLE (a b : Topo.Edge) : Prop := a.consumer < b.consumer ∨ (a.consumer = b.consumer ∧ a.producer ≤ b.producer)

instance : DecidableRel inLE := fun a b => by unfold inLE; infer_instance

/-- An order of the edges `std::sort` may produce. -/
def EdgeOrder (es es' : List Topo.Edge) : Prop := es'.Perm es ∧ es'.Pairwise inLE

instance (es es' : List Topo.Edge) : Decidable (EdgeOrder es es') := by unfold EdgeOrder; infer_instance

/-- `processInEdgeActions` + `appendInputRouteToDestDeviceChannel`: consumer `c`'s routes,
by `consumerInputIndex`, in the order of their first edge. -/
def routesFor (c : Nat) (es : List Topo.Edge) : List Nat :=
  (es.filter (·.consumer == c)).foldl (fun acc e => if acc.contains e.input then acc else acc ++ [e.input]) []

/-- **O1**: the graph has the three edges; both `[e0, e1, e2]` and `[e1, e0, e2]` are orders
the sort may produce; they give `B` the routes `[a, b]` and `[b, a]`. -/
theorem tie_example :
    errOrEdges (constructGraph W) = some [e0, e1, e2] ∧
    EdgeOrder [e0, e1, e2] [e0, e1, e2] ∧ EdgeOrder [e0, e1, e2] [e1, e0, e2] ∧
    routesFor 1 [e0, e1, e2] = [0, 1] ∧ routesFor 1 [e1, e0, e2] = [1, 0] := by
  decide

/-- `acceptedData` (07a85e1d0b02): concrete matchers, and trees equal to
`dataDescriptorMatcherFrom` of a ConcreteDataMatcher or a ConcreteDataTypeMatcher. -/
def acceptedData (i : InputSpec) : Option (CDTM × Option Nat) :=
  match i.matcher with
  | .concrete c => some (⟨c.origin, c.description⟩, some c.subSpec)
  | .tree (.node .and (.leaf (.origin (.lit o))) (.node .and (.leaf (.desc (.lit d)))
      (.node .and (.leaf (.sub (.lit n))) (.node .just (.leaf (.start (.ref 0) 1)) (.leaf (.const false)))))) =>
      some (⟨mkDesc 4 o, mkDesc 16 d⟩, some n)
  | .tree (.node .and (.leaf (.origin (.lit o))) (.node .and (.leaf (.desc (.lit d)))
      (.node .just (.leaf (.start (.ref 0) 1)) (.leaf (.const false))))) =>
      some (⟨mkDesc 4 o, mkDesc 16 d⟩, none)
  | _ => none

/-- `DeviceSpecHelpers::shadowedInputRoutes` (07a85e1d0b02): pairs (earlier, later). -/
def shadowedPairs (acc : List (Option (CDTM × Option Nat))) : List (Nat × Nat) :=
  (List.range acc.length).filterMap fun ri =>
    match acc.getD ri none with
    | none => none
    | some r => ((List.range ri).find? fun pi => match acc.getD pi none with
        | some e => e.1 == r.1 && (e.2.isNone || e.2 == r.2)
        | none => false).map (·, ri)

def specs : List InputSpec := [inA, inB]

def deviceRoutes (order : List Nat) : List InputSpec := order.map fun i => specs.getD i inA

/-- **O1, the verdict**: with `[a, b]` the check passes; with `[b, a]` it rejects the
topology ("Input a of B never receives data"). -/
theorem tie_verdict :
    shadowedPairs ((deviceRoutes [0, 1]).map acceptedData) = [] ∧
    shadowedPairs ((deviceRoutes [1, 0]).map acceptedData) = [(0, 1)] := by
  decide

/-- The relayer's predicates for the two orders. -/
def preds (order : List Nat) : List (DataHeader → DPH → Bool) :=
  order.map fun i => if i = 0 then (fun h _ => fields (cdm "TST" "A" 1) h) else (fun h _ => typeFields (cdtm "TST" "A") h)

/-- **O1, the routing**: `[a, b]`: `TST/A/1` → `a` (route 0), `TST/A/2` → `b` (route 1).
`[b, a]` (dev, no check): both → `b` (route 0); `a` (route 1) never gets anything
(`Routing.shadowed_never`).  The hashed lookup agrees in each order. -/
theorem tie_routing :
    firstFrom (preds [0, 1]) 0 (hdr "A" "TST" 1) ⟨0, 0, 0, false⟩ = some 0 ∧
    firstFrom (preds [0, 1]) 0 (hdr "A" "TST" 2) ⟨0, 0, 0, false⟩ = some 1 ∧
    firstFrom (preds [1, 0]) 0 (hdr "A" "TST" 1) ⟨0, 0, 0, false⟩ = some 0 ∧
    firstFrom (preds [1, 0]) 0 (hdr "A" "TST" 2) ⟨0, 0, 0, false⟩ = some 0 ∧
    RC.fastRoute [.concrete (cdm "TST" "A" 1), .other fun h _ => typeFields (cdtm "TST" "A") h] (hdr "A" "TST" 1) ⟨0, 0, 0, false⟩ = some 0 ∧
    RC.fastRoute [.other fun h _ => typeFields (cdtm "TST" "A") h, .concrete (cdm "TST" "A" 1)] (hdr "A" "TST" 1) ⟨0, 0, 0, false⟩ = some 0 := by
  decide

theorem tie_a_starves (h : DataHeader) (p : DPH) : firstFrom (preds [1, 0]) 0 h p ≠ some 1 := by
  apply shadowed_never _ 0 1 (by decide)
  intro h p
  show fields (cdm "TST" "A" 1) h = true → typeFields (cdtm "TST" "A") h = true
  intro hb
  simp only [fields, typeFields, cdm, cdtm, Bool.and_eq_true] at hb ⊢
  exact ⟨hb.1.1, hb.1.2⟩

/-- In `CR` form: `a` = (TST/A, 1), `b` = (TST/A, any).  `[a, b]` passes the check, `[b, a]`
does not (`a` is shadowed). -/
def crA : CR := ⟨0, cdtm "TST" "A", some 1⟩
def crB : CR := ⟨1, cdtm "TST" "A", none⟩

theorem tie_noShadow : NoShadow [crA, crB] ∧ ¬ NoShadow [crB, crA] := by
  refine ⟨?_, ?_⟩
  · simp only [NoShadow, List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq,
      List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true, shadows, crA, crB]
    simp
  · simp only [NoShadow, List.pairwise_cons, shadows, crA, crB]
    simp

/-! ### O1 with the fix -/

/-- The fixed `inSorter` (no pipelining): `(consumer, producer, consumerInputIndex,
outputGlobalIndex)`. -/
def inLEFix (a b : Topo.Edge) : Bool :=
  a.consumer < b.consumer || (a.consumer == b.consumer && (a.producer < b.producer ||
    (a.producer == b.producer && (a.input < b.input || (a.input == b.input && a.uid ≤ b.uid)))))

/-- An order of the edges `std::sort` with the fixed comparator may produce. -/
def EdgeOrderFix (es es' : List Topo.Edge) : Prop := es'.Perm es ∧ es'.Pairwise fun a b => inLEFix a b = true

/-- **O1 fixed**: whatever the order in which the edges are given (`es` any permutation of
the graph's edges), the sort gives `[e0, e1, e2]`, `B`'s routes are `[a, b]` (declaration
order), and the check passes (`tie_verdict`, `tie_noShadow`). -/
theorem tie_fixed (es es' : List Topo.Edge) (hp : es.Perm [e0, e1, e2]) (h : EdgeOrderFix es es') :
    es' = [e0, e1, e2] ∧ routesFor 1 es' = [0, 1] ∧
    shadowedPairs ((deviceRoutes [0, 1]).map acceptedData) = [] := by
  have anti : ∀ a ∈ [e0, e1, e2], ∀ b ∈ [e0, e1, e2], inLEFix a b = true → inLEFix b a = true → a = b := by
    decide
  have sorted : [e0, e1, e2].Pairwise fun a b => inLEFix a b = true := by decide
  have hp' := h.1.trans hp
  have e : es' = [e0, e1, e2] :=
    List.Perm.eq_of_pairwise (fun a b ha _ hab hba => anti a (hp'.mem_iff.1 ha) b (by assumption) hab hba)
      h.2 sorted hp'
  subst e
  exact ⟨rfl, by decide, by decide⟩

/-! ### O2: an input fed only by a forward to itself passes the check and starves

`B` declares `b: TST/A/1` then `a: TST/A`; `A` outputs only `TST/A/1`.  `a`'s only edge is
the forward of `TST/A/1` from `B` to itself (Topology T1); the routes are `[b, a]` (keys
`A` < `B`), `a` is not contained in `b`, so 07a85e1d0b02's check passes, and every
`TST/A/1` goes to `b`.  An input all of whose edges are forwards from its own consumer is
dead; that is decidable on the edges. -/
def W2 : List DPSpec := [⟨[], [out1]⟩, ⟨[⟨"b".toList, .concrete (cdm "TST" "A" 1), .timeframe, []⟩, inB], []⟩]

theorem selfForward_dead :
    errOrEdges (constructGraph W2) = some [⟨0, 1, 0, 0, false⟩, ⟨1, 1, 0, 1, true⟩] ∧
    routesFor 1 [⟨0, 1, 0, 0, false⟩, ⟨1, 1, 0, 1, true⟩] = [0, 1] ∧
    shadowedPairs [acceptedData ⟨"b".toList, .concrete (cdm "TST" "A" 1), .timeframe, []⟩, acceptedData inB] = [] ∧
    firstFrom [fun h _ => fields (cdm "TST" "A" 1) h, fun h _ => typeFields (cdtm "TST" "A") h] 0
      (hdr "A" "TST" 1) ⟨0, 0, 0, false⟩ = some 0 := by
  decide

end Tie

end DPL.Data.RO
