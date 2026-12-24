import DplLean.OrderedPR3

/-!
# Ordered consumption on MT PR 3 (#16376): a leading gap hangs the tip

**Where this is.** MT PR 3, O2 #16376 (merged as 828b3dec855a..97ae25d428d9) at 38ca3b1fb042, its 10th
commit ("the tip" below, `Gate.tip`; line numbers are of it). Found by reading the code on the
local drafts (tip a97fe427eff4, the same files; leadgap agent,
`~/src/sw/AGENTS/leadgap.HANDOFF.md`). The fix is #16376's 11th commit, 97ae25d428d9 "move
past a leading gap at an ordered consumer behind a relay": fix (b) below, `Gate.atInit` (the
flag set in the decongestion service's `init` from `CompletionPolicy::ordered`, which
`consumeWhenAllOrdered` sets). Its commit message reports the hang confirmed by a run:
test_ConsumeWhenAllOrderedGapAtHeadPool (a leading gap of 2 behind a relay, 8 slots) "hung every
time without the fix" (not re-run here).

**The code.** `orderedCompletionPolicyActive` is set only inside the ordered policy
(CompletionPolicyHelpers.cxx:181) and `nextTimeslice` starts at 0 (DecongestionService.h).
`advanceNextTimeslice` returns at once while it is not set (CommonServices.cxx:598), and
`domainInfoUpdated` does not even post `decongestionCallbackOrdered` then (:811), but
`decongestionCallback` still sets `lastTimeslice` (:592), as does `announceOldestPossibleOutput`
(DataProcessingDevice.cxx:265) before its advance. If the first timeslices `0 .. g-1` never come,
upstream announces `g` before any data, while the policy is inactive: `lastTimeslice` becomes `g`,
`nextTimeslice` stays 0. Data `g` arrives, the policy turns active and answers `Retry` (`g ≠ 0`);
slot `g` holds the oldest possible output at `g` = `lastTimeslice`, so `domainInfoUpdated`
returns early (:790-793) and `announceOldestPossibleOutput` returns at DataProcessingDevice.cxx:255.
Nothing moves `nextTimeslice` before the end-of-stream skip (:1821-1834). With more data than
slots the relayer backpressures, `handleData` stops at the first backpressured part
(:2137-2140; :2136-2139 on the PR branch's 6885e60a93ae), and the end of stream behind it is never read.

**The model.** `OrderedPR3`'s locked model with `Gate.tip`: the flag (`PS.active`), set by the
policy (`activate`, `pick`), gates the locked advance (`advanceOff`) and the drain skip. The model
gates the advance when it runs rather than when the callback is posted (:811); since the flag
never goes back, that only allows more advances than the code, so a deadlock of the model is one
of the code, and the trace below uses only steps the code has.

**Results.**

1. `leadgap_hang`: for every gap `g ≥ 1`, every `K ≥ 1` slots and every upstream sending `n > K`
   data timeslices `g, g+1, ...`, each followed by an announcement past it (`Good 0`, the best
   upstream), the tip reaches a state with all `K` slots full, nothing consumed, the end of stream
   still on the channel, and no step enabled; no state on the way has consumed anything.
2. `leadgap_fixed_always` (fix (a): advance even before the policy ran) and
   `leadgap_fixed_atInit` (fix (b): set the flag when the service is created, as 97ae25d428d9 does
   for an ordered device): `pr3_all` holds, so
   on the same script every run under `PProgress` consumes everything, in order, with no release
   and only sound reports.
3. Both fixes restore all of `OrderedPR3`'s results with the same proofs: there each theorem takes
   a gate `g ≠ .tip`; the only new proof obligation is `Armed` (the advance is not gated off),
   true from the start for both and kept by every step (the flag never goes back). Fix (b) is the
   simpler: it makes the flag constant, so the model is exactly the one before the flag was added
   (`activate` is never enabled, `advanceOff` never); fix (a) keeps the flag for the drain skip
   (:1822) and adds one step (`activate`) the measure must pay for. Neither changes `Ordered`,
   `OrderedRace` or `OrderedGap`.
-/

namespace DPL.Ordered.LeadGap

open DPL.Ordered DPL.Ordered.Race DPL.Ordered.PR3

/-- Data `g+i`, an announcement past it, for `n` timeslices. -/
def lgBody (g : Nat) : Nat → Nat → List Item
  | _, 0 => []
  | i, n + 1 => .data (g + i) :: .ann (g + i + 1) :: lgBody g (i + 1) n

/-- Upstream skips `0 .. g-1`: it announces `g`, then sends `n` timeslices from `g` on, then the
end of stream. -/
def lgScript (g n : Nat) : List Item := .ann g :: (lgBody g 0 n ++ [.eos])

theorem good_body (g : Nat) : ∀ (n i lo : Nat), lo ≤ g + i → Good lo (lgBody g i n ++ [.eos])
  | 0, _, _, _ => by simp [lgBody, Good]
  | n + 1, i, lo, h => by
    simp only [lgBody, List.cons_append, Good, dense]
    refine ⟨h, by omega, Nat.le_refl _, ?_⟩
    exact good_body g n (i + 1) (g + i + 1) (by omega)

theorem lgScript_good (g n : Nat) : Good 0 (lgScript g n) := by
  simp only [lgScript, Good]
  exact ⟨Nat.zero_le _, good_body g n 0 g (by omega)⟩

/-- After the announcement of `g` and `i` timeslices relayed. -/
def lgSt (g n i : Nat) (act : Bool) : PS :=
  { chan := lgBody g i (n - i) ++ [.eos], slots := (List.range i).map (g + ·), opi := g + i, last := g,
    next := 0, fly := none, eos := false, active := act, pend := [], reg := none,
    gp := { g0 := none, g1 := none, reports := [] }, log := [], discards := [] }

theorem PReach.single {g : Gate} {f : Bool} {K : Nat} {s t : PS} (h : PStep g f K s t) : PReach g f K s t :=
  .tail _ _ _ (.refl _) h

theorem PReach.trans {g : Gate} {f : Bool} {K : Nat} {s t u : PS} (h1 : PReach g f K s t)
    (h2 : PReach g f K t u) : PReach g f K s u := by
  induction h2 with
  | refl => exact h1
  | tail _ _ _ hs ih => exact .tail _ _ _ ih hs

theorem step_eq {g : Gate} {f : Bool} {K : Nat} {s t u : PS} (h : PStep g f K s t) (e : t = u) :
    PStep g f K s u := e ▸ h

def lgS1 (g n : Nat) : PS :=
  { chan := lgBody g 0 n ++ [.eos], slots := [], opi := g, last := 0, next := 0, fly := none, eos := false,
    active := false, pend := [g], reg := none, gp := { g0 := none, g1 := none, reports := [] }, log := [],
    discards := [] }

def lgS2 (g n : Nat) : PS :=
  { chan := lgBody g 0 n ++ [.eos], slots := [], opi := g, last := g, next := 0, fly := none, eos := false,
    active := false, pend := [], reg := some g, gp := { g0 := none, g1 := none, reports := [] }, log := [],
    discards := [] }

/-- The announcement of `g` while the policy has never run: `lastTimeslice` = `g`, the ordered
advance returns at once. -/
theorem lg_start (g n K : Nat) (hg : 1 ≤ g) :
    PReach .tip false K (pinit .tip (lgScript g n)) (lgSt g n 0 false) := by
  have hlt : (0 : Nat) < g := by omega
  have h1 : PStep .tip false K (pinit .tip (lgScript g n)) (lgS1 g n) :=
    step_eq (PStep.domainInfo _ g _ rfl rfl)
      (by simp [onDI, pinit, lgS1, PS.oldest, minL, Gate.initActive, hlt])
  have h2 : PStep .tip false K (lgS1 g n) (lgS2 g n) :=
    step_eq (PStep.asyncRun _ g [] rfl rfl) (by simp [lgS1, lgS2])
  have h3 : PStep .tip false K (lgS2 g n) (lgSt g n 0 false) :=
    step_eq (PStep.advanceOff _ g rfl (by decide) rfl) (by simp [lgS2, lgSt])
  exact PReach.trans (PReach.single h1) (PReach.trans (PReach.single h2) (PReach.single h3))

theorem mem_lg (g i : Nat) (x : Nat) (hx : x ∈ (List.range i).map (g + ·)) : g ≤ x := by
  simp only [List.mem_map] at hx; obtain ⟨j, _, rfl⟩ := hx; omega

/-- A timeslice relayed and the announcement past it: the oldest possible output stays `g`. -/
theorem lg_pair (g n K i : Nat) (hi : i < K) (hn : i < n) :
    PReach .tip false K (lgSt g n i false) (lgSt g n (i + 1) false) := by
  have hc : (lgSt g n i false).chan = .data (g + i) :: (.ann (g + i + 1) :: (lgBody g (i + 1) (n - (i + 1)) ++ [.eos])) := by
    simp only [lgSt]
    rw [show n - i = (n - (i + 1)) + 1 by omega]; rfl
  have h1 := PStep.relay (g := .tip) (first := false) (K := K) (lgSt g n i false) (g + i) _ rfl hc
    (by simp [lgSt]; omega)
  have h2 := PStep.domainInfo (g := .tip) (first := false) (K := K)
    { lgSt g n i false with
      chan := .ann (g + i + 1) :: (lgBody g (i + 1) (n - (i + 1)) ++ [.eos]),
      slots := (lgSt g n i false).slots ++ [g + i] } (g + i + 1)
    (lgBody g (i + 1) (n - (i + 1)) ++ [.eos]) rfl rfl
  refine PReach.trans (PReach.single h1) (PReach.single (step_eq h2 ?_))
  have hsl : (List.range i).map (g + ·) ++ [g + i] = (List.range (i + 1)).map (g + ·) := by
    simp [List.range_succ]
  have hmem : g ∈ (List.range (i + 1)).map (g + ·) := by simp
  unfold onDI
  have hold : ¬ g < minL ((none : Option Nat).toList ++ (List.range (i + 1)).map (g + ·)) (g + i + 1) := by
    have := minL_le_mem ((none : Option Nat).toList ++ (List.range (i + 1)).map (g + ·)) (g + i + 1) g
      (List.mem_append_right _ hmem)
    omega
  simp only [PS.oldest, lgSt, hsl] at hold ⊢
  simp only [hold, ↓reduceIte]
  simp; omega

theorem lg_fill (g n K : Nat) : ∀ i, i ≤ K → i ≤ n → K < n →
    PReach .tip false K (lgSt g n 0 false) (lgSt g n i false)
  | 0, _, _, _ => .refl _
  | i + 1, hi, hin, hn => PReach.trans (lg_fill g n K i (by omega) (by omega) hn) (lg_pair g n K i (by omega) (by omega))

/-- The policy looks at a slot: `Retry`, and the flag is set. Too late. -/
theorem lg_activate (g n K : Nat) (hK : 1 ≤ K) :
    PStep .tip false K (lgSt g n K false) (lgSt g n K true) := by
  have hne : (lgSt g n K false).slots ≠ [] := by
    simp [lgSt]; omega
  exact PStep.activate _ rfl hne

theorem lg_dead (g n K : Nat) (hg : 1 ≤ g) (hK : 1 ≤ K) (hn : K < n) : PDead .tip K (lgSt g n K true) := by
  have hc : (lgSt g n K true).chan = .data (g + K) :: (.ann (g + K + 1) :: (lgBody g (K + 1) (n - (K + 1)) ++ [.eos])) := by
    simp only [lgSt]
    rw [show n - K = (n - (K + 1)) + 1 by omega]; rfl
  have hmem : g ∈ (lgSt g n K true).slots := by simp [lgSt]; omega
  intro s' hs
  cases hs with
  | relay t r _ _ hl => simp [lgSt] at hl
  | domainInfo T r _ h => rw [hc] at h; cases h
  | endOfStream r _ h => rw [hc] at h; cases h
  | asyncRun O r _ h => cases h
  | loopAnnounce _ hl =>
    have := minL_le_mem ((lgSt g n K true).fly.toList ++ (lgSt g n K true).slots) (lgSt g n K true).opi g
      (List.mem_append_right _ hmem)
    simp only [PS.oldest] at hl; simp only [lgSt] at hl this; omega
  | drainSkip _ he => cases he
  | advance O h => cases h
  | advanceOff O h => cases h
  | pick _ hm => have := mem_lg g K 0 hm; omega
  | discard x _ _ hlt => simp [lgSt] at hlt
  | complete f h => cases h
  | activate h => cases h
  | postForwarding h => cases h

theorem log_prefix {g : Gate} {K : Nat} {s s' : PS} (hs : PStep g false K s s') : s.log <+: s'.log := by
  cases hs with
  | domainInfo => unfold onDI; split <;> exact List.prefix_refl _
  | pick => exact List.prefix_append _ _
  | _ => exact List.prefix_refl _

theorem log_prefix_reach {g : Gate} {K : Nat} {s t : PS} (h : PReach g false K s t) : s.log <+: t.log := by
  induction h with
  | refl => exact List.prefix_refl _
  | tail _ _ _ hs ih => exact ih.trans (log_prefix hs)

/-- **Result 1.** At the tip, a leading gap of `g ≥ 1`, `K ≥ 1` slots and more data than slots:
the device reaches a state with every slot full, nothing consumed, the end of stream unread and no
step enabled; nothing is consumed on the way. -/
theorem leadgap_hang (g n K : Nat) (hg : 1 ≤ g) (hK : 1 ≤ K) (hn : K < n) :
    Good 0 (lgScript g n) ∧
    ∃ s, PReach .tip false K (pinit .tip (lgScript g n)) s ∧ PDead .tip K s ∧
      s.eos = false ∧ Item.eos ∈ s.chan ∧ s.slots.length = K ∧ s.log = [] ∧ s.next = 0 ∧
      ∀ u, PReach .tip false K (pinit .tip (lgScript g n)) u → PReach .tip false K u s → u.log = [] := by
  refine ⟨lgScript_good g n, lgSt g n K true, ?_, lg_dead g n K hg hK hn, rfl, by simp [lgSt], by simp [lgSt], rfl, rfl, ?_⟩
  · exact PReach.trans (lg_start g n K hg)
      (PReach.trans (lg_fill g n K K (Nat.le_refl _) (by omega) hn) (PReach.single (lg_activate g n K hK)))
  · intro u _ hu
    have := log_prefix_reach hu
    simpa [lgSt] using this

/-- **Result 2 (fix (a)).** Advancing even before the policy ran: on the same upstream every run
under `PProgress` ends having consumed everything, in order, with no release and sound reports. -/
theorem leadgap_fixed_always (g n K : Nat) (hK : 1 ≤ K) (r : Nat → PS)
    (h0 : r 0 = pinit .always (lgScript g n)) (hr : PRun .always K r) (hp : PProgress .always K r) :
    (∃ n', PFinal (r n') ∧ (r n').log = dataOf (lgScript g n)) ∧
    (∀ m, (r m).discards = [] ∧ ∀ x ∈ (r m).slots, ¬ x < (r m).next) ∧
    (∀ m, ∀ x ∈ (r m).gp.reports, x ∉ (r m).log ∧ x ∉ (r m).slots ∧ x ∉ dataOf (r m).chan) :=
  pr3_all .always (by decide) (lgScript g n) (lgScript_good g n) K hK r h0 hr hp

/-- **Result 2 (fix (b)).** The flag set at init (#16376's 97ae25d428d9): the same. -/
theorem leadgap_fixed_atInit (g n K : Nat) (hK : 1 ≤ K) (r : Nat → PS)
    (h0 : r 0 = pinit .atInit (lgScript g n)) (hr : PRun .atInit K r) (hp : PProgress .atInit K r) :
    (∃ n', PFinal (r n') ∧ (r n').log = dataOf (lgScript g n)) ∧
    (∀ m, (r m).discards = [] ∧ ∀ x ∈ (r m).slots, ¬ x < (r m).next) ∧
    (∀ m, ∀ x ∈ (r m).gp.reports, x ∉ (r m).log ∧ x ∉ (r m).slots ∧ x ∉ dataOf (r m).chan) :=
  pr3_all .atInit (by decide) (lgScript g n) (lgScript_good g n) K hK r h0 hr hp

/-- With fix (b) the flag is constant: `activate` and `advanceOff` are never enabled, so the
model is the one without the flag. -/
theorem atInit_flag_constant {K : Nat} {sc : List Item} {s : PS}
    (h : PReach .atInit false K (pinit .atInit sc) s) : s.active = true := by
  induction h with
  | refl => rfl
  | tail _ _ _ hs ih => exact active_step hs ih

end DPL.Ordered.LeadGap
