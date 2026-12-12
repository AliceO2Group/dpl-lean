import DplLean.Cost

/-!
# The SlotArena with geometric growth and a capacity hint (arenafix1)

**Status.** Folded into #16330 together with arenafix2 and merged as 0d267ec5d787. On
`dev`, `SlotArena::grow` (0d267ec5d787 SlotArena.cxx:97-102) serves only the cold paths
(`prepareAppend`'s relocation and `AppendRef::reserve`), because the hot path
`appendToInput` is arenafix2's (`CostFix2.sappend`), which never calls it; and the capacity
hint (`consumeAllHintC`, 0d267ec5d787 DataRelayer.cxx:895-897) is current. So
`appendCostF` (d02b8fc3be05's relocations with `grow`) is **historical**, and the steady
state of the merged code is `ArenaCurrent.current_steady`, proved the same way as `steady`
below (`ArenaCurrent.sfit_run` is `fit_run` for the arena with cell capacities).

The fix to regression 1 of O2 #16330 (`Cost.inOrder1_new`, `Cost.regression_unbounded`),
as committed on top of d02b8fc3be05 in the arenafix1 session:

1. **Geometric growth.** `SlotArena::grow(messages, n)` makes room for `n` more messages:
   when `size + n > capacity` it reserves `max(size + n, 2·capacity)`, otherwise nothing.
   Both reserves of the arena go through it: the first-arrival `ref.reserve(src.size())`
   (`AppendRef::reserve`, SlotArena.h) and the relocation's reserve in `prepareAppend`
   (SlotArena.cxx), which reserved exactly `newOffset + c.count` before. The layout
   (which messages go where, the relocation to the tail, the holes) is unchanged: the
   arena (`Arena.append`) is the same function as before, only the capacity differs.
2. **Capacity hint.** `consumeAllInputsForTimeslice` leaves behind a fresh arena with
   `messages.reserve(consumed.arenaSize())`: the slot's next timeslice starts with the
   capacity the last one ended with (its size, holes included), instead of 0.

What this file proves:
* `vlen`: the modelled vector's length is the arena's length after any append, and
  `fold_eq`: the arena a run produces does not depend on the capacity (the fix changes
  only allocations and moves, not the layout).
* `k1_any`: K inputs × 1 part, **in any arrival order** (any duplicate-free list of
  inputs) and from **any** starting capacity (0 after a consume without hint, or the
  hint): at most `3` moves per message, `≤ 6K`, against `K(K+1)` before
  (`Cost.inOrder1_new`). Holds for any part size `s` (`≤ 3·K·s`).
* `k1_hint`: same trace with a starting capacity `≥ 2K`: no allocation, exactly `2K` moves.
* `fit_run`: for **any** trace (interleaved, multi-part, relocations included), a
  timeslice whose final arena size (messages plus relocation holes) is at most the
  starting capacity makes no allocation while relaying.
* `steady`: **steady state.** Assumption: the slot's next timeslice ends with an arena
  no larger than the one just consumed (e.g. the same inputs with the same number of
  parts each, arriving in the same pattern: `steady_same`). Then, starting from the
  hinted capacity, relaying the whole timeslice allocates nothing.
* `timeslice_steady`: the whole cycle of a timeslice in steady state (consume with hint,
  then relay) costs exactly 2 allocations whatever `K` and `P`: the fresh arena's cell
  table (`inputs.resize(n)`, present before too) and its pre-sized message buffer. The
  old cache made `2K + 1` on the K×1 trace (`Cost.inOrder1_old`, `Cost.oldConsumeAllC`),
  and d02b8fc3be05 `K + 1` (`Cost.inOrder1_new`, `Cost.consumeAllC`). So "one
  allocation per slot instead of one per input" holds for the message buffer, in
  steady state: one, made when the previous timeslice is handed out.

Not covered: what happens to a timeslice larger than the previous one (geometric growth,
so `k1_any`'s bound for K×1; for interleaved traces the relocations, regression 2, are
unchanged apart from their reserve no longer being exact).
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace DPL.Cost

open DPL.Arena

namespace Vec

/-- `SlotArena::grow(messages, n)`: make room for `n` more, geometrically. -/
def grow (v : Vec) (n : Nat) : Vec × Cost :=
  if v.cap < v.len + n then (⟨v.len, max (v.len + n) (2 * v.cap)⟩, { alloc := 1, moves := v.len })
  else (v, {})

@[simp] theorem grow_len (v : Vec) (n : Nat) : (v.grow n).1.len = v.len := by
  unfold grow; split <;> rfl

theorem grow_fit (v : Vec) (n : Nat) (h : v.len + n ≤ v.cap) : v.grow n = (v, {}) := by
  unfold grow; rw [if_neg (by omega)]

/-- After `grow n` the `n` messages fit. -/
theorem grow_room (v : Vec) (n : Nat) : v.len + n ≤ (v.grow n).1.cap ∨ (v.grow n) = (v, {}) ∧ v.len + n ≤ v.cap := by
  unfold grow; split
  · left; simp only; omega
  · right; exact ⟨rfl, by omega⟩

theorem pushN_fit_cap (v : Vec) (n : Nat) (h : v.len + n ≤ v.cap) : (pushN v n).1.cap = v.cap := by
  rw [pushN_fit v n h]

/-- **One first arrival of `s` messages** (`grow s`, then `s` pushes into the room made):
the potential `len + cap` pays for the moves, `len ≤ cap` is kept, and the capacity is
either unchanged or at most twice the length. -/
theorem first_step (v : Vec) (s : Nat) (hv : v.len ≤ v.cap) :
    (pushN (v.grow s).1 s).1.len = v.len + s ∧
    (pushN (v.grow s).1 s).1.len ≤ (pushN (v.grow s).1 s).1.cap ∧
    (v.grow s).2.moves + (pushN (v.grow s).1 s).2.moves + v.len + v.cap ≤
      (pushN (v.grow s).1 s).1.len + (pushN (v.grow s).1 s).1.cap ∧
    ((pushN (v.grow s).1 s).1.cap = v.cap ∨
      (pushN (v.grow s).1 s).1.cap ≤ 2 * (pushN (v.grow s).1 s).1.len) ∧
    (v.grow s).2.alloc + (pushN (v.grow s).1 s).2.alloc ≤ 1 := by
  by_cases h : v.cap < v.len + s
  · rcases Nat.le_total (v.len + s) (2 * v.cap) with hm | hm
    · have hg : v.grow s = (⟨v.len, 2 * v.cap⟩, { alloc := 1, moves := v.len }) := by
        unfold grow; rw [if_pos h, Nat.max_eq_right hm]
      rw [hg, pushN_fit _ s (by simp only; omega)]
      refine ⟨?_, ?_, ?_, Or.inr ?_, ?_⟩ <;> (try simp) <;> omega
    · have hg : v.grow s = (⟨v.len, v.len + s⟩, { alloc := 1, moves := v.len }) := by
        unfold grow; rw [if_pos h, Nat.max_eq_left hm]
      rw [hg, pushN_fit _ s (by simp only; omega)]
      refine ⟨?_, ?_, ?_, Or.inr ?_, ?_⟩ <;> (try simp) <;> omega
  · rw [grow_fit v s (by omega)]; dsimp only; rw [pushN_fit v s (by omega)]
    refine ⟨?_, ?_, ?_, Or.inl ?_, ?_⟩ <;> (try simp) <;> omega

end Vec

/-! ## The fixed `appendToInput` -/

/-- `SlotArena::appendToInput(i, src)` with `|src| = s` after the fix: as
`Cost.appendCost`, with both exact reserves replaced by `grow`:
1. relocation (non-empty cell not at the tail): `grow(messages, c.count)` then `c.count`
   `emplace_back`s;
2. first arrival: `ref.reserve(src.size())` = `grow(messages, s)`;
3. `s` × `push_back`. -/
def appendCostF (a : Arena) (cap : Nat) (i s : Nat) : Vec × Cost :=
  let c := a.cell i
  let v0 : Vec := ⟨a.len, cap⟩
  let r1 : Vec × Cost :=
    if c.cnt ≠ 0 ∧ c.off + c.cnt ≠ a.len then
      ((v0.grow c.cnt).1.pushN c.cnt |>.1,
       (v0.grow c.cnt).2 + ((v0.grow c.cnt).1.pushN c.cnt).2)
    else (v0, {})
  let r2 : Vec × Cost := if c.cnt = 0 then r1.1.grow s else (r1.1, {})
  let r3 := r2.1.pushN s
  (r3.1, r1.2 + r2.2 + r3.2)

def appendCF (st : Arena × Nat) (x : Nat × List Msg) : (Arena × Nat) × Cost :=
  ((append st.1 x.1 x.2, (appendCostF st.1 st.2 x.1 x.2.length).1.cap),
   (appendCostF st.1 st.2 x.1 x.2.length).2 + { mutex := 1 })

/-- The modelled vector has the arena's length after the append (`messages.size()`). -/
theorem vlen (a : Arena) (cap i : Nat) (ms : List Msg) :
    (appendCostF a cap i ms.length).1.len = (append a i ms).len := by
  rw [append_len]
  unfold appendCostF
  by_cases hr : (a.cell i).cnt ≠ 0 ∧ (a.cell i).off + (a.cell i).cnt ≠ a.len
  · have h0 : ¬ (a.cell i).cnt = 0 := hr.1
    simp only [if_pos hr, if_neg h0, Vec.pushN_len, Vec.grow_len]
  · simp only [if_neg hr]
    by_cases h0 : (a.cell i).cnt = 0 <;> simp [h0, Vec.pushN_len]

/-- The arena alone, without costs: the fold of `append`. -/
def foldA (a : Arena) (t : List (Nat × List Msg)) : Arena :=
  t.foldl (fun a x => append a x.1 x.2) a

/-- The layout does not depend on the capacity: the arena a fixed run ends with is the
plain fold of `append` (the same as d02b8fc3be05's, `Cost.appendC_result`). -/
theorem fold_eq : ∀ (t : List (Nat × List Msg)) (a : Arena) (cap : Nat),
    (runW appendCF (a, cap) t).1.1 = foldA a t
  | [], _, _ => rfl
  | x :: t, a, cap => by
    simp only [runW, appendCF, foldA, List.foldl_cons]
    exact fold_eq t _ _

theorem append_len_ge (a : Arena) (i : Nat) (ms : List Msg) : a.len ≤ (append a i ms).len := by
  rw [append_len]; omega

theorem foldA_len_ge : ∀ (t : List (Nat × List Msg)) (a : Arena), a.len ≤ (foldA a t).len
  | [], _ => Nat.le_refl _
  | x :: t, a => by
    simp only [foldA, List.foldl_cons]
    exact Nat.le_trans (append_len_ge a x.1 x.2) (foldA_len_ge t _)

/-! ## No allocation when the timeslice fits -/

/-- An append whose resulting arena fits the capacity allocates nothing and keeps the
capacity. -/
theorem fit_step (a : Arena) (cap i : Nat) (ms : List Msg) (h : (append a i ms).len ≤ cap) :
    (appendCostF a cap i ms.length).2.alloc = 0 ∧ (appendCostF a cap i ms.length).1.cap = cap := by
  rw [append_len] at h
  unfold appendCostF
  by_cases hr : (a.cell i).cnt ≠ 0 ∧ (a.cell i).off + (a.cell i).cnt ≠ a.len
  · have h0 : ¬ (a.cell i).cnt = 0 := hr.1
    simp only [if_pos hr] at h
    simp only [if_pos hr, if_neg h0]
    rw [Vec.grow_fit _ _ (by simp only; omega)]
    rw [Vec.pushN_fit _ _ (by simp only; omega)]
    rw [Vec.pushN_fit _ _ (by simp only; omega)]
    simp
  · simp only [if_neg hr] at h
    simp only [if_neg hr]
    by_cases h0 : (a.cell i).cnt = 0
    · simp only [if_pos h0]
      rw [Vec.grow_fit _ _ (by simp only; omega)]
      rw [Vec.pushN_fit _ _ (by simp only; omega)]
      simp
    · simp only [if_neg h0]
      rw [Vec.pushN_fit _ _ (by simp only; omega)]
      simp

/-- **Any trace that fits allocates nothing.** Interleaved, multi-part, relocating: if
the arena the timeslice ends with (messages plus holes, `messages.size()`) is no larger
than the starting capacity, relaying the timeslice makes no allocation. -/
theorem fit_run : ∀ (t : List (Nat × List Msg)) (a : Arena) (cap : Nat),
    (foldA a t).len ≤ cap →
    (runW appendCF (a, cap) t).2.alloc = 0 ∧ (runW appendCF (a, cap) t).1.2 = cap
  | [], _, _, _ => by simp [runW]
  | x :: t, a, cap, h => by
    have hrest : (foldA (append a x.1 x.2) t).len ≤ cap := by
      simpa [foldA, List.foldl_cons] using h
    have hstep := fit_step a cap x.1 x.2
      (Nat.le_trans (foldA_len_ge t _) hrest)
    simp only [runW, appendCF, Cost.add_alloc, hstep.1, hstep.2]
    have ih := fit_run t (append a x.1 x.2) cap hrest
    refine ⟨?_, ih.2⟩
    simp [ih.1]

/-! ## K inputs × 1 part, any arrival order -/

/-- K inputs, one part of `s` messages each, arriving in the order `order`. -/
def k1 (order : List Nat) (ms : List Msg) : List (Nat × List Msg) := order.map fun i => (i, ms)

/-- Invariant of a K×1 run from starting capacity `c0`: moves are paid by `len + cap`
(`moves + c0 ≤ len + cap`), `len ≤ cap`, the capacity is `c0` or at most `2·len`, and
the cells still to come are empty. -/
theorem k1_inv (ms : List Msg) (c0 : Nat) : ∀ (order : List Nat) (a : Arena) (cap m : Nat),
    order.Nodup → (∀ i ∈ order, (a.cell i).cnt = 0) → a.len ≤ cap →
    m + c0 ≤ a.len + cap → (cap = c0 ∨ cap ≤ 2 * a.len) →
    let R := runW appendCF (a, cap) (k1 order ms)
    R.1.1.len = a.len + order.length * ms.length ∧ R.1.1.len ≤ R.1.2 ∧
    m + R.2.moves + c0 ≤ R.1.1.len + R.1.2 ∧ (R.1.2 = c0 ∨ R.1.2 ≤ 2 * R.1.1.len) ∧
    R.2.alloc ≤ order.length
  | [], a, cap, m, _, _, hl, hm, hc => by
    simp only [k1, List.map_nil, runW]
    exact ⟨by simp, hl, by simpa using hm, hc, by simp⟩
  | i :: order, a, cap, m, hnd, he, hl, hm, hc => by
    have hnd' := List.nodup_cons.mp hnd
    have h0 : (a.cell i).cnt = 0 := he i (by simp)
    have hr : ¬ ((a.cell i).cnt ≠ 0 ∧ (a.cell i).off + (a.cell i).cnt ≠ a.len) := by omega
    have hac : appendCostF a cap i ms.length =
        ((Vec.pushN (Vec.grow ⟨a.len, cap⟩ ms.length).1 ms.length).1,
         {} + (Vec.grow ⟨a.len, cap⟩ ms.length).2 +
           (Vec.pushN (Vec.grow ⟨a.len, cap⟩ ms.length).1 ms.length).2) := by
      unfold appendCostF; simp only [if_neg hr, if_pos h0]
    have hst := Vec.first_step ⟨a.len, cap⟩ ms.length hl
    simp only at hst
    obtain ⟨sl, sle, smv, scap, sal⟩ := hst
    have hlenA : (append a i ms).len = a.len + ms.length := by rw [append_len]; simp [h0]
    have he' : ∀ j ∈ order, ((append a i ms).cell j).cnt = 0 := by
      intro j hj
      have : j ≠ i := fun e => hnd'.1 (e ▸ hj)
      rw [append_cell_ne _ _ this]; exact he j (by simp [hj])
    generalize hv : Vec.pushN (Vec.grow ⟨a.len, cap⟩ ms.length).1 ms.length = V at *
    generalize hg : (Vec.grow ⟨a.len, cap⟩ ms.length) = G at *
    have ih := k1_inv ms c0 order (append a i ms) V.1.cap (m + G.2.moves + V.2.moves) hnd'.2 he'
      (by omega) (by omega) (by
        rcases scap with h | h
        · rcases hc with h' | h'
          · left; omega
          · right; omega
        · right; omega)
    simp only at ih
    obtain ⟨il, ile, imv, icap, ial⟩ := ih
    simp only [k1, List.map_cons, runW, appendCF, hac, Cost.add_moves, Cost.add_alloc,
      Cost.zero_add] at il ile imv icap ial ⊢
    simp only [List.length_cons]
    have hsm : (order.length + 1) * ms.length = order.length * ms.length + ms.length := Nat.succ_mul _ _
    refine ⟨by omega, ile, by simp at imv ⊢; omega, icap, by simp at ial ⊢; omega⟩

/-- **The fix, K×1, any arrival order, any starting capacity**: at most 3 moves per
message, `≤ 3·K·s` (`≤ 6K` for `[header, payload]` parts), against `K(K+1)` on
d02b8fc3be05 (`Cost.inOrder1_new`); and at most one allocation per input (in fact one
per doubling). -/
theorem k1_any (n c0 : Nat) (order : List Nat) (ms : List Msg) (hnd : order.Nodup) :
    (runW appendCF (fresh n, c0) (k1 order ms)).1.1.len = order.length * ms.length ∧
    (runW appendCF (fresh n, c0) (k1 order ms)).2.moves ≤ 3 * (order.length * ms.length) ∧
    (runW appendCF (fresh n, c0) (k1 order ms)).2.alloc ≤ order.length := by
  have h := k1_inv ms c0 order (fresh n) c0 0 hnd (by intro i _; rfl) (by simp [fresh])
    (by simp [fresh]) (Or.inl rfl)
  have hf : (fresh n).len = 0 := rfl
  simp only [hf, Nat.zero_add] at h
  obtain ⟨hl, -, hm, hc, ha⟩ := h
  refine ⟨hl, ?_, ha⟩
  rw [hl] at hm hc
  rcases hc with hc | hc <;> omega

@[simp] theorem part_length (p : Nat) : (part p).length = 2 := rfl

theorem append_n (a : Arena) (i : Nat) (ms : List Msg) : (append a i ms).n = a.n := by
  simp only [append, setCell_n, pushAll_n]
  unfold prepareAppend; split
  · rfl
  · split <;> rfl

/-- K×1 with `[header, payload]` parts: `≤ 6K` moves. -/
theorem k1_pairs (n c0 : Nat) (order : List Nat) (hnd : order.Nodup) :
    (runW appendCF (fresh n, c0) (k1 order (part 0))).2.moves ≤ 6 * order.length := by
  have := (k1_any n c0 order (part 0) hnd).2.1
  rw [part_length] at this; omega

/-- The in-order trace of `Cost` is the identity order. -/
theorem inOrder1_k1 (K : Nat) : inOrder1 K = k1 (List.range K) (part 0) := rfl

/-- **Before / after on the in-order trace, from the capacity-0 arena**: `K(K+1)` moves
before, at most `6K` after. -/
theorem inOrder1_fixed (n K : Nat) :
    (runNew n (inOrder1 K)).2.moves = K * (K + 1) ∧
    (runW appendCF (fresh n, 0) (inOrder1 K)).2.moves ≤ 6 * K := by
  refine ⟨(inOrder1_new n K).2.2.2.2.1, ?_⟩
  have := k1_pairs n 0 (List.range K) List.nodup_range
  simpa [inOrder1_k1] using this

/-- **K×1 with the hint**: a starting capacity of at least `2K` (the previous timeslice's
size) gives no allocation and exactly `2K` moves, in any arrival order. -/
theorem k1_hint (n c0 : Nat) (order : List Nat) (hnd : order.Nodup) (hc : 2 * order.length ≤ c0) :
    (runW appendCF (fresh n, c0) (k1 order (part 0))).2.alloc = 0 ∧
    (runW appendCF (fresh n, c0) (k1 order (part 0))).2.moves = 2 * order.length := by
  have hl := (k1_any n c0 order (part 0) hnd).1
  have hfit := fit_run (k1 order (part 0)) (fresh n) c0 (by
    rw [← fold_eq _ _ c0, hl, part_length]; omega)
  refine ⟨hfit.1, ?_⟩
  have h := k1_inv (part 0) c0 order (fresh n) c0 0 hnd (by intro i _; rfl) (by simp [fresh])
    (by simp [fresh]) (Or.inl rfl)
  have hf : (fresh n).len = 0 := rfl
  simp only [hf, Nat.zero_add] at h
  obtain ⟨hl', -, hm, -, -⟩ := h
  rw [hfit.2, hl'] at hm
  -- the lower bound: every message is moved in at least once
  have hge : ∀ (o : List Nat) (a : Arena) (cap : Nat),
      o.length * 2 ≤ (runW appendCF (a, cap) (k1 o (part 0))).2.moves := by
    intro o
    induction o with
    | nil => intro a cap; simp [k1, runW]
    | cons i o ih =>
      intro a cap
      simp only [k1, List.map_cons, runW, appendCF, Cost.add_moves] at ih ⊢
      have h1 := ih (append a i (part 0)) (appendCostF a cap i (part 0).length).1.cap
      have h2 : 2 ≤ (appendCostF a cap i 2).2.moves := by
        unfold appendCostF
        simp only [Cost.add_moves]
        generalize (if (a.cell i).cnt ≠ 0 ∧ (a.cell i).off + (a.cell i).cnt ≠ a.len then _ else _ : Vec × Cost) = r1
        generalize (if (a.cell i).cnt = 0 then _ else _ : Vec × Cost) = r2
        have := Vec.pushN_moves_ge r2.1 2
        omega
      simp only [List.length_cons]; simp at h1 ⊢; omega
  have := hge order (fresh n) c0
  rw [part_length] at hm; omega

/-! ## Steady state with the capacity hint -/

/-- `consumeAllInputsForTimeslice` after the fix: the arena is moved out, the slot keeps
the moved-from arena with `resize(n)` (one allocation: the cell table, as before,
`Cost.consumeAllC`) and `messages.reserve(consumed.arenaSize())` (one allocation when the
consumed arena is not empty). Returns (caller's arena, slot's arena and capacity). -/
def consumeAllHintC (a : Arena) : (Arena × (Arena × Nat)) × Cost :=
  ((a, (fresh a.n, a.len)), { alloc := 1 + (if a.len = 0 then 0 else 1), visited := 2 * a.n, mutex := 1 })

theorem consumeAllHintC_result (a : Arena) :
    ((consumeAllHintC a).1.1, (consumeAllHintC a).1.2.1) = consumeAll a := rfl

/-- **Steady state.** Let a timeslice `t` end with arena `A` (whatever capacity it started
from), and let it be handed out with the hint. If the slot's next timeslice `t'` ends with
an arena no larger than `A` (the steady-state assumption), relaying `t'` allocates
nothing. -/
theorem steady (n c : Nat) (t t' : List (Nat × List Msg))
    (hss : (foldA (fresh n) t').len ≤ (foldA (fresh n) t).len) :
    let A := (runW appendCF (fresh n, c) t).1.1
    (runW appendCF (consumeAllHintC A).1.2 t').2.alloc = 0 := by
  intro A
  have hn : A.n = n := by
    show (runW appendCF (fresh n, c) t).1.1.n = n
    rw [fold_eq]
    have : ∀ (t : List (Nat × List Msg)) (a : Arena), (foldA a t).n = a.n := by
      intro t; induction t with
      | nil => intro a; rfl
      | cons x t ih => intro a; simp only [foldA, List.foldl_cons] at ih ⊢; rw [ih, append_n]
    rw [this]; rfl
  have hA : A.len = (foldA (fresh n) t).len := by show (runW appendCF (fresh n, c) t).1.1.len = _; rw [fold_eq]
  simp only [consumeAllHintC, hn]
  exact (fit_run t' (fresh n) A.len (by omega)).1

/-- In particular the same timeslice again (same inputs, same parts, same arrival
pattern): no allocation while relaying. -/
theorem steady_same (n c : Nat) (t : List (Nat × List Msg)) :
    (runW appendCF (consumeAllHintC (runW appendCF (fresh n, c) t).1.1).1.2 t).2.alloc = 0 :=
  steady n c t t (Nat.le_refl _)

/-- **A whole timeslice cycle in steady state** (hand the previous one out with the hint,
then relay this one): exactly 2 allocations for any number of inputs and parts, 1 if the
previous timeslice was empty. Before the fix the K×1 cycle made `K + 1`, the old cache
`2K + 1`. -/
theorem timeslice_steady (n c : Nat) (t t' : List (Nat × List Msg))
    (hss : (foldA (fresh n) t').len ≤ (foldA (fresh n) t).len) :
    let A := (runW appendCF (fresh n, c) t).1.1
    (consumeAllHintC A).2.alloc + (runW appendCF (consumeAllHintC A).1.2 t').2.alloc =
      1 + (if A.len = 0 then 0 else 1) := by
  intro A
  rw [steady n c t t' hss]
  rfl

/-- The K×1 trace in steady state: before the fix `K` allocations while relaying plus 1
at the consume, after it none while relaying and 2 at the consume (for `K ≥ 1`). -/
theorem k1_cycle (n c K : Nat) (hK : 1 ≤ K) :
    (runNew n (inOrder1 K)).2.alloc + (consumeAllC (runNew n (inOrder1 K)).1.1).2.alloc = K + 1 ∧
    (consumeAllHintC (runW appendCF (fresh n, c) (inOrder1 K)).1.1).2.alloc +
      (runW appendCF (consumeAllHintC (runW appendCF (fresh n, c) (inOrder1 K)).1.1).1.2 (inOrder1 K)).2.alloc = 2 := by
  refine ⟨?_, ?_⟩
  · rw [(inOrder1_new n K).2.2.2.1]; rfl
  · rw [timeslice_steady n c _ _ (Nat.le_refl _)]
    have hl := (k1_any n c (List.range K) (part 0) List.nodup_range).1
    rw [← inOrder1_k1, part_length, List.length_range] at hl
    simp only [hl]; rw [if_neg (by omega)]

end DPL.Cost
