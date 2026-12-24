import DplLean.Ordered

/-!
# Ordered consumption with a gap: the "never processed" warning at the end of stream

**Where this is.** MT PR 3, O2 #16376 (merged as 828b3dec855a..97ae25d428d9). `GVer.pre` is
a6e1048abcd7 "warn about data dropped unprocessed at the end of stream" (the warning, without
drop-and-announce); `GVer.pr3` is the tip 38ca3b1fb042 (#16376's 10th commit), with ff9dca5c9788
"drop and announce what upstream made old before the dispatch got to it" and 38ca3b1fb042's
policy. Line numbers are of 6885e60a93ae (#16376's 10th commit on the PR branch, merged as 38ca3b1fb042: the same lines but DataProcessingDevice.cxx from :2001 on, one further down) unless said otherwise. (First analysed on the local
drafts on 3504e7a8dbca: f06928c23dfe, 106b544f710f, a97fe427eff4, the same patches and the same
cited files.)

**The warning.** `DataRelayer::clear` (DataRelayer.cxx:995-1039) logs, for every valid slot with
a payload never handed out, "Dropping timeslice {} in slot {}: it was never processed"
(:1021). It runs at the end of stream, after the drain (DataProcessingDevice.cxx:1863;
a6e1048abcd7 :1813). The folded test (ff9dca5c9788, test_ConsumeWhenAllOrderedGapAtTail{,Pool},
`FAIL_REGULAR_EXPRESSION "never processed"`) has a consumer with two inputs `{b, a}` and
`consumeWhenAllOrdered`; the last data timeslice 19 never gets its `b`, and upstream announces
past it with a timeslice 20 without data, together with the end of stream. With the pool and
without 106b544f710f's source change (now ff9dca5c9788; runs on the local drafts) it fails 3/3
("Dropping timeslice 19 in slot 18: it was never processed. Missing: TST/B/0").

**The code the model follows.**

* a slot is dirty from its relay (`DataRelayer::relay`, DataRelayer.cxx:667, :752) until `getReadyToProcess` (:769-913)
  looks at it; `rescan` (TimesliceIndex.inc:55-59) makes every slot dirty again; it is run by a
  consumption with `ConsumeAndRescan` (DataRelayer.cxx:870-876) and by a moving
  `advanceNextTimeslice` (CommonServices.cxx:605-608);
* the policy (CompletionPolicyHelpers.cxx:179-206): an input missing first returns `Wait`
  (:186-187, as `b` in the test), which makes the slot not dirty (DataRelayer.cxx:897-900); a
  complete slot of `nextTimeslice` is consumed (:204); a complete slot ahead is `Retry` and stays
  dirty (:892-896); behind, 38ca3b1fb042 discards it (:195-198; before: `Retry`, a6e1048abcd7
  :192);
* `setOldestPossibleInput` (DataRelayer.cxx:348-420) drops every slot behind the oldest
  possible input unless it is dirty or picked (`validateSlot`, TimesliceIndex.cxx:192-207);
* ff9dca5c9788: with a pool, after each loop iteration, and before the end of stream and while
  draining it (`dropAndAnnounceBeforeEndOfStream`, DataProcessingDevice.cxx:659-666, the drain
  at :1818), drop again what the oldest possible input made old
  (`dropWhatTheOldestPossibleInputMadeOld`, :240-246) and announce the oldest possible output if
  it moved (`announceOldestPossibleOutput`, :248-268);
* the drain (:1815-1834): dispatch while something is ready (with ff9dca5c9788: or something
  was dropped or announced), then move `nextTimeslice` to the oldest valid slot; leave when it
  did not move. Then `clear` (:1863).

**The model.** One ordered device, timeslices whose inputs all come (`full`) or whose first
input never comes (the test's gap); data relayed into a free slot as one step; callbacks of an
announcement run at once (as `Ordered`), atomic policy and advance (the race fix, `OrderedPR3`);
no pool interleaving beyond the order of the steps. `DStep` is what the drain repeats: the
policy's `Wait`, consumption and release, drop-and-announce, the end-of-stream skip. `clear`
runs once none of them can (`DrainOver`): the drain is over.

**Results.**

1. `NeverProcessed s`: `clear` logged a slot (`s.warned ≠ []`; every slot of the model has a
   payload).
2. `pre_never_processed`: at a6e1048abcd7, the test's shape (data 0, announce 1, data 1 without
   its first input, announce 2, end of stream) reaches it: the announcement 2 comes while slot 1
   is still dirty, so it is kept; once the policy said `Wait`, nothing looks at it again.
3. `pr3_never_processed`: at the tip it never fires, for any `K` and any upstream which announces
   past each data timeslice before the end of stream (`GoodG`), on every reachable state. A slot
   left when the drain is over would be behind the oldest possible input, so droppable if not
   dirty, waited on if dirty and incomplete, consumed or released if complete at or behind
   `nextTimeslice`, and the skip would move to it if complete ahead.
4. `pr3_gap_trace`: the same script at the tip drops timeslice 1 as such (`dropped = [1]`), ends
   the stream and clears with nothing to warn about.

**Left out.** Several channels (one input channel carries both inputs here), Timer and
Condition inputs (not counted by `clear`), a missing input other than the first (then the
policy discards or retries), the dispatch in flight (`OrderedPR3`), online stop transitions.
-/

namespace DPL.Ordered.Gap

open DPL.Ordered

/-- Data of a timeslice, complete (`true`) or missing its first input for good (`false`); an
oldest-possible announcement; the end of stream. -/
inductive GItem | data (t : Nat) (full : Bool) | ann (t : Nat) | eos
  deriving DecidableEq, Repr

structure Slot where
  t : Nat
  full : Bool
  dirty : Bool
  deriving DecidableEq, Repr

/-- `pre`: a6e1048abcd7. `pr3`: 38ca3b1fb042. -/
inductive GVer | pre | pr3
  deriving DecidableEq, Repr

structure GS where
  chan : List GItem
  slots : List Slot
  opi : Nat
  last : Nat
  next : Nat
  eos : Bool
  cleared : Bool
  log : List Nat
  dropped : List Nat
  discards : List Nat
  /-- The timeslices `DataRelayer::clear` reported as never processed. -/
  warned : List Nat
  deriving DecidableEq, Repr

def ts (l : List Slot) : List Nat := l.map Slot.t

def rescan (l : List Slot) : List Slot := l.map fun x => { x with dirty := true }

def GS.oldest (s : GS) : Nat := minL (ts s.slots) s.opi

/-- The locked advance (with its `rescan`). -/
def advG (s : GS) (O : Nat) : GS := if s.next < O then { s with next := O, slots := rescan s.slots } else s

/-- `domainInfoUpdated` with its callbacks at once, or `announceOldestPossibleOutput`. -/
def announceG (s : GS) : GS :=
  if s.last < s.oldest then advG { s with last := s.oldest } s.oldest else s

def droppable (opi : Nat) (x : Slot) : Bool := !x.dirty && decide (x.t < opi)

/-- `setOldestPossibleInput`: drop what is behind the oldest possible input and not dirty. -/
def dropOld (s : GS) : GS :=
  { s with slots := s.slots.filter (fun x => !droppable s.opi x),
           dropped := s.dropped ++ ts (s.slots.filter (droppable s.opi)) }

def markWaited (l : List Slot) (x : Slot) : List Slot :=
  l.map fun y => if y = x then { y with dirty := false } else y

/-- What the drain repeats (and what runs at any time). -/
inductive DStep (v : GVer) : GS → GS → Prop
  /-- The policy: the first input is missing, `Wait`: the slot is not dirty any more. -/
  | wait (s : GS) (x : Slot) : x ∈ s.slots → x.dirty = true → x.full = false →
      DStep v s { s with slots := markWaited s.slots x }
  /-- The policy: consume the slot of `nextTimeslice`, `ConsumeAndRescan`. -/
  | pick (s : GS) (x : Slot) : x ∈ s.slots → x.dirty = true → x.full = true → x.t = s.next →
      DStep v s { s with slots := rescan (s.slots.erase x), next := s.next + 1, log := s.log ++ [x.t] }
  /-- 38ca3b1fb042: a complete slot behind `nextTimeslice` is discarded. -/
  | discard (s : GS) (x : Slot) : v = .pr3 → x ∈ s.slots → x.dirty = true → x.full = true → x.t < s.next →
      DStep v s { s with slots := s.slots.erase x, discards := s.discards ++ [x.t] }
  /-- ff9dca5c9788: `dropWhatTheOldestPossibleInputMadeOld`. -/
  | loopDrop (s : GS) : v = .pr3 → (∃ x ∈ s.slots, droppable s.opi x = true) → DStep v s (dropOld s)
  /-- ff9dca5c9788: `announceOldestPossibleOutput`. -/
  | loopAnnounce (s : GS) : v = .pr3 → s.last < s.oldest → DStep v s (announceG s)
  /-- The end-of-stream skip to the oldest valid slot. -/
  | drainSkip (s : GS) : s.eos = true → s.slots ≠ [] → s.next < lmin (ts s.slots) →
      DStep v s (advG s (lmin (ts s.slots)))

def DrainOver (v : GVer) (s : GS) : Prop := ∀ s', ¬ DStep v s s'

inductive GStep (v : GVer) (K : Nat) : GS → GS → Prop
  | relay (s : GS) (t : Nat) (c : Bool) (r : List GItem) : s.chan = .data t c :: r → s.slots.length < K →
      GStep v K s { s with chan := r, slots := s.slots ++ [⟨t, c, true⟩] }
  /-- `setOldestPossibleInput` (the drop), then `domainInfoUpdated`. -/
  | domainInfo (s : GS) (T : Nat) (r : List GItem) : s.chan = .ann T :: r →
      GStep v K s (announceG (dropOld { s with chan := r, opi := T }))
  | endOfStream (s : GS) (r : List GItem) : s.chan = .eos :: r → GStep v K s { s with chan := r, eos := true }
  | drain (s s' : GS) : DStep v s s' → GStep v K s s'
  /-- `DataRelayer::clear` once the drain is over: every slot left is reported. -/
  | clear (s : GS) : s.eos = true → s.cleared = false → s.chan = [] → DrainOver v s →
      GStep v K s { s with slots := [], cleared := true, warned := s.warned ++ ts s.slots }

inductive GReach (v : GVer) (K : Nat) : GS → GS → Prop
  | refl (s : GS) : GReach v K s s
  | tail (s t u : GS) : GReach v K s t → GStep v K t u → GReach v K s u

def ginit (sc : List GItem) : GS :=
  { chan := sc, slots := [], opi := 0, last := 0, next := 0, eos := false, cleared := false,
    log := [], dropped := [], discards := [], warned := [] }

/-- The warning of a6e1048abcd7 fired. -/
def NeverProcessed (s : GS) : Prop := s.warned ≠ []

/-! ## The upstream assumption -/

/-- After data of `t` the next item announces past `t`. -/
def annPast (t : Nat) : List GItem → Prop
  | .ann T :: _ => t < T
  | _ => False

/-- The oldest-possible contract, an announcement past every data before anything else, and
the end of stream at the end. -/
def GoodG (lo : Nat) : List GItem → Prop
  | [] => False
  | .eos :: r => r = []
  | .ann T :: r => lo ≤ T ∧ GoodG T r
  | .data t _ :: r => lo ≤ t ∧ annPast t r ∧ GoodG (t + 1) r

def covG (x : Nat) : List GItem → Prop
  | .ann T :: _ => x < T
  | _ => False

structure GInv (s : GS) : Prop where
  cov : ∀ x ∈ s.slots, x.t < s.opi ∨ covG x.t s.chan
  chanOk : (s.eos = true ∧ s.chan = []) ∨ (s.eos = false ∧ ∃ lo, GoodG lo s.chan ∧ s.opi ≤ lo)
  quiet : s.warned = []

/-- New slots keep the timeslices of old ones. -/
def TsSub (a b : List Slot) : Prop := ∀ x ∈ a, ∃ y ∈ b, x.t = y.t

theorem tsSub_rescan (l : List Slot) : TsSub (rescan l) l := by
  intro x hx; simp only [rescan, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩

theorem tsSub_sub (a b : List Slot) (h : ∀ x ∈ a, x ∈ b) : TsSub a b := fun x hx => ⟨x, h x hx, rfl⟩

theorem tsSub_trans {a b c : List Slot} (h1 : TsSub a b) (h2 : TsSub b c) : TsSub a c := by
  intro x hx; obtain ⟨y, hy, e1⟩ := h1 x hx; obtain ⟨z, hz, e2⟩ := h2 y hy; exact ⟨z, hz, e1.trans e2⟩

theorem tsSub_mark (l : List Slot) (x : Slot) : TsSub (markWaited l x) l := by
  intro y hy; simp only [markWaited, List.mem_map] at hy
  obtain ⟨z, hz, e⟩ := hy
  refine ⟨z, hz, ?_⟩
  rw [← e]; split <;> rfl

theorem cov_sub {s s' : GS} (h : GInv s) (hc : s'.chan = s.chan) (ho : s'.opi = s.opi)
    (hsub : TsSub s'.slots s.slots) : ∀ x ∈ s'.slots, x.t < s'.opi ∨ covG x.t s'.chan := by
  intro x hx; obtain ⟨y, hy, e⟩ := hsub x hx; rw [e, hc, ho]; exact h.cov y hy

theorem advG_fields (s : GS) (O : Nat) : (advG s O).chan = s.chan ∧ (advG s O).opi = s.opi ∧
    (advG s O).eos = s.eos ∧ (advG s O).warned = s.warned ∧ TsSub (advG s O).slots s.slots := by
  unfold advG; split
  · exact ⟨rfl, rfl, rfl, rfl, tsSub_rescan _⟩
  · exact ⟨rfl, rfl, rfl, rfl, tsSub_sub _ _ (fun _ h => h)⟩

theorem announceG_fields (s : GS) : (announceG s).chan = s.chan ∧ (announceG s).opi = s.opi ∧
    (announceG s).eos = s.eos ∧ (announceG s).warned = s.warned ∧ TsSub (announceG s).slots s.slots := by
  unfold announceG; split
  · exact advG_fields _ _
  · exact ⟨rfl, rfl, rfl, rfl, tsSub_sub _ _ (fun _ h => h)⟩

/-- What keeps the channel, the oldest possible input, the end of stream and the warnings, and
only keeps or removes slots, keeps the invariant. -/
theorem ginv_of {s s' : GS} (h : GInv s) (hc : s'.chan = s.chan) (ho : s'.opi = s.opi) (he : s'.eos = s.eos)
    (hw : s'.warned = s.warned) (hsub : TsSub s'.slots s.slots) : GInv s' where
  cov := cov_sub h hc ho hsub
  chanOk := by rw [hc, ho, he]; exact h.chanOk
  quiet := hw ▸ h.quiet

theorem ginv_dstep {v : GVer} {s s' : GS} (h : GInv s) (hs : DStep v s s') : GInv s' := by
  cases hs with
  | wait x hx hd hf => exact ginv_of h rfl rfl rfl rfl (tsSub_mark _ _)
  | pick x hx hd hf ht =>
    exact ginv_of h rfl rfl rfl rfl (tsSub_trans (tsSub_rescan _) (tsSub_sub _ _ (fun _ hy => List.mem_of_mem_erase hy)))
  | discard x _ hx hd hf ht => exact ginv_of h rfl rfl rfl rfl (tsSub_sub _ _ (fun _ hy => List.mem_of_mem_erase hy))
  | loopDrop _ _ => exact ginv_of h rfl rfl rfl rfl (tsSub_sub _ _ (fun _ hy => (List.mem_filter.mp hy).1))
  | loopAnnounce _ _ =>
    obtain ⟨a, b, c, d, e⟩ := announceG_fields s; exact ginv_of h a b c d e
  | drainSkip _ _ _ =>
    obtain ⟨a, b, c, d, e⟩ := advG_fields s (lmin (ts s.slots)); exact ginv_of h a b c d e

/-- **The drain is over only with no slot left** (with drop-and-announce, after the end of stream). -/
theorem pr3_drain_over_empty {s : GS} (h : GInv s) (he : s.eos = true) (hd : DrainOver .pr3 s) :
    s.slots = [] := by
  have hc : s.chan = [] := by
    rcases h.chanOk with ⟨_, hc⟩ | ⟨he', _⟩
    · exact hc
    · rw [he] at he'; cases he'
  have hbelow : ∀ x ∈ s.slots, x.t < s.opi := fun x hx => by
    rcases h.cov x hx with h1 | h1
    · exact h1
    · rw [hc] at h1; cases h1
  have hall : ∀ x ∈ s.slots, s.next < x.t := by
    intro x hx
    cases hdx : x.dirty with
    | false =>
      exact absurd (DStep.loopDrop s rfl ⟨x, hx, by simp [droppable, hdx, hbelow x hx]⟩) (hd _)
    | true =>
      cases hfx : x.full with
      | false => exact absurd (DStep.wait s x hx hdx hfx) (hd _)
      | true =>
        rcases Nat.lt_trichotomy s.next x.t with h1 | h1 | h1
        · exact h1
        · exact absurd (DStep.pick s x hx hdx hfx h1.symm) (hd _)
        · exact absurd (DStep.discard s x rfl hx hdx hfx h1) (hd _)
  cases hsl : s.slots with
  | nil => rfl
  | cons y ys =>
    exfalso
    have hne : s.slots ≠ [] := by simp [hsl]
    have htne : ts s.slots ≠ [] := by simp [ts, hsl]
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp (lmin_mem (ts s.slots) htne)
    have := hall x hx
    exact hd _ (DStep.drainSkip s he hne (by rw [← ex]; exact this))

theorem ginv_step {K : Nat} {s s' : GS} (h : GInv s) (hs : GStep .pr3 K s s') : GInv s' := by
  cases hs with
  | relay t c r hc hl =>
    rcases h.chanOk with ⟨_, h1⟩ | ⟨he, lo, hg, ho⟩
    · rw [hc] at h1; cases h1
    · rw [hc] at hg; obtain ⟨hlo, hp, hg'⟩ := hg
      refine ⟨?_, Or.inr ⟨he, t + 1, hg', by show s.opi ≤ t + 1; omega⟩, h.quiet⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases h.cov x hx with h1 | h1
        · exact Or.inl h1
        · rw [hc] at h1; cases h1
      · simp at hx; subst hx; right
        match r, hp with
        | .ann T :: _, hp => exact hp
  | domainInfo T r hc =>
    rcases h.chanOk with ⟨_, h1⟩ | ⟨he, lo, hg, ho⟩
    · rw [hc] at h1; cases h1
    · rw [hc] at hg; obtain ⟨hlo, hg'⟩ := hg
      have h1 : GInv { s with chan := r, opi := T } := {
        cov := by
          intro x hx; left
          rcases h.cov x hx with h1 | h1
          · show x.t < T; omega
          · rw [hc] at h1; exact h1
        chanOk := Or.inr ⟨he, T, hg', Nat.le_refl _⟩
        quiet := h.quiet }
      have h2 := ginv_of h1 (s' := dropOld { s with chan := r, opi := T }) rfl rfl rfl rfl
        (tsSub_sub _ _ (fun _ hy => (List.mem_filter.mp hy).1))
      obtain ⟨a, b, c, d, e⟩ := announceG_fields (dropOld { s with chan := r, opi := T })
      exact ginv_of h2 a b c d e
  | endOfStream r hc =>
    rcases h.chanOk with ⟨_, h1⟩ | ⟨he, lo, hg, ho⟩
    · rw [hc] at h1; cases h1
    · rw [hc] at hg; simp only [GoodG] at hg; subst hg
      refine ⟨?_, Or.inl ⟨rfl, rfl⟩, h.quiet⟩
      intro x hx; left
      rcases h.cov x hx with h1 | h1
      · exact h1
      · rw [hc] at h1; cases h1
  | drain s' hd => exact ginv_dstep h hd
  | clear he _ hc hd =>
    have hsl := pr3_drain_over_empty h he hd
    exact { cov := by simp, chanOk := by rw [he, hc]; exact Or.inl ⟨rfl, rfl⟩,
            quiet := by simp [h.quiet, hsl, ts] }

theorem ginv_init (sc : List GItem) (h : GoodG 0 sc) : GInv (ginit sc) where
  cov := by simp [ginit]
  chanOk := Or.inr ⟨rfl, 0, h, Nat.le_refl _⟩
  quiet := rfl

/-- **Result 3.** At the tip (#16376 38ca3b1fb042), for any number of slots and any upstream
which announces past each data timeslice before the end of stream, `DataRelayer::clear` never
reports a slot as never processed. -/
theorem pr3_never_processed (K : Nat) (sc : List GItem) (hG : GoodG 0 sc) (s : GS)
    (hr : GReach .pr3 K (ginit sc) s) : ¬ NeverProcessed s := by
  have : GInv s := by
    induction hr with
    | refl => exact ginv_init sc hG
    | tail _ _ _ hs ih => exact ginv_step ih hs
  exact fun h => h this.quiet

/-! ## The test's shape, before and after -/

/-- Data 0, an announcement past it, data 1 missing its first input for good, an announcement
past it (timeslice 20 without data in the test), the end of stream. -/
def gapScript : List GItem := [.data 0 true, .ann 1, .data 1 false, .ann 2, .eos]

theorem gapScript_good : GoodG 0 gapScript := by simp [gapScript, GoodG, annPast]

theorem step_eq {v : GVer} {K : Nat} {s t u : GS} (h : GStep v K s t) (e : t = u) : GStep v K s u := e ▸ h

def gs0 : GS := ginit gapScript
def gs1 : GS := { gs0 with chan := [.ann 1, .data 1 false, .ann 2, .eos], slots := [⟨0, true, true⟩] }
def gs2 : GS := { gs1 with chan := [.data 1 false, .ann 2, .eos], opi := 1 }
def gs3 : GS := { gs2 with chan := [.ann 2, .eos], slots := [⟨0, true, true⟩, ⟨1, false, true⟩] }
/-- The announcement past 1 arrives while slot 1 is dirty: kept; the oldest output is 0. -/
def gs4 : GS := { gs3 with chan := [.eos], opi := 2 }
/-- 0 consumed, `rescan`. -/
def gs5 : GS := { gs4 with slots := [⟨1, false, true⟩], next := 1, log := [0] }
/-- The policy looks at 1: its first input is missing, `Wait`. -/
def gs6 : GS := { gs5 with slots := [⟨1, false, false⟩] }

theorem gap_common : GReach v 2 gs0 gs6 := by
  have s1 : GStep v 2 gs0 gs1 := step_eq (GStep.relay gs0 0 true _ rfl (by decide)) (by decide)
  have s2 : GStep v 2 gs1 gs2 := step_eq (GStep.domainInfo gs1 1 _ rfl) (by decide)
  have s3 : GStep v 2 gs2 gs3 := step_eq (GStep.relay gs2 1 false _ rfl (by decide)) (by decide)
  have s4 : GStep v 2 gs3 gs4 := step_eq (GStep.domainInfo gs3 2 _ rfl) (by decide)
  have s5 : GStep v 2 gs4 gs5 :=
    step_eq (GStep.drain _ _ (DStep.pick gs4 ⟨0, true, true⟩ (by decide) rfl rfl rfl)) (by decide)
  have s6 : GStep v 2 gs5 gs6 :=
    step_eq (GStep.drain _ _ (DStep.wait gs5 ⟨1, false, true⟩ (by decide) rfl rfl)) (by decide)
  exact .tail _ _ _ (.tail _ _ _ (.tail _ _ _ (.tail _ _ _ (.tail _ _ _ (.tail _ _ _ (.refl _) s1) s2) s3) s4) s5) s6

def preEos : GS := { gs6 with chan := [], eos := true }
def preWarn : GS := { preEos with slots := [], cleared := true, warned := [1] }

theorem pre_drain_over : DrainOver .pre preEos := by
  intro s' h
  cases h with
  | wait x hx hd _ => simp [preEos, gs6] at hx; subst hx; cases hd
  | pick x hx _ hf _ => simp [preEos, gs6] at hx; subst hx; cases hf
  | discard _ hv => cases hv
  | loopDrop hv => cases hv
  | loopAnnounce hv => cases hv
  | drainSkip _ _ hlt => revert hlt; decide

/-- **Result 2.** Without drop-and-announce (a6e1048abcd7), the test's shape reaches the
warning: timeslice 1 is reported as never processed by `DataRelayer::clear`. -/
theorem pre_never_processed :
    GReach .pre 2 (ginit gapScript) preWarn ∧ NeverProcessed preWarn ∧ preWarn.warned = [1] := by
  have h7 : GStep .pre 2 gs6 preEos := step_eq (GStep.endOfStream gs6 _ rfl) (by decide)
  have h8 : GStep .pre 2 preEos preWarn :=
    step_eq (GStep.clear preEos rfl rfl rfl pre_drain_over) (by decide)
  exact ⟨.tail _ _ _ (.tail _ _ _ gap_common h7) h8, by simp [NeverProcessed, preWarn], rfl⟩

/-- ff9dca5c9788's drop, its announce, the end of stream. -/
def pr3Dropped : GS := { gs6 with slots := [], dropped := [1] }
def pr3Ann : GS := { pr3Dropped with last := 2, next := 2 }
def pr3Eos : GS := { pr3Ann with chan := [], eos := true }
def pr3Clear : GS := { pr3Eos with cleared := true }

theorem pr3_drain_over : DrainOver .pr3 pr3Eos := by
  intro s' h
  cases h with
  | wait x hx => simp [pr3Eos, pr3Ann, pr3Dropped] at hx
  | pick x hx => simp [pr3Eos, pr3Ann, pr3Dropped] at hx
  | discard x _ hx => simp [pr3Eos, pr3Ann, pr3Dropped] at hx
  | loopDrop _ hx => simp [pr3Eos, pr3Ann, pr3Dropped] at hx
  | loopAnnounce _ hlt => revert hlt; decide
  | drainSkip _ hne => exact hne rfl

/-- **Result 4.** At the tip the same script drops timeslice 1 as such, and `clear` has nothing
to report. -/
theorem pr3_gap_trace :
    GReach .pr3 2 (ginit gapScript) pr3Clear ∧ pr3Clear.dropped = [1] ∧ pr3Clear.log = [0] ∧
      pr3Clear.cleared = true ∧ ¬ NeverProcessed pr3Clear := by
  have h7 : GStep .pr3 2 gs6 pr3Dropped :=
    step_eq (GStep.drain _ _ (DStep.loopDrop gs6 rfl ⟨⟨1, false, false⟩, by decide, by decide⟩)) (by decide)
  have h8 : GStep .pr3 2 pr3Dropped pr3Ann :=
    step_eq (GStep.drain _ _ (DStep.loopAnnounce pr3Dropped rfl (by decide))) (by decide)
  have h9 : GStep .pr3 2 pr3Ann pr3Eos := step_eq (GStep.endOfStream pr3Ann _ rfl) (by decide)
  have h10 : GStep .pr3 2 pr3Eos pr3Clear :=
    step_eq (GStep.clear pr3Eos rfl rfl rfl pr3_drain_over) (by decide)
  exact ⟨.tail _ _ _ (.tail _ _ _ (.tail _ _ _ (.tail _ _ _ gap_common h7) h8) h9) h10, rfl, rfl, rfl,
    by simp [NeverProcessed, pr3Clear, pr3Eos, pr3Ann, pr3Dropped, gs6, gs5, gs4, gs3, gs2, gs1, gs0, ginit]⟩

end DPL.Ordered.Gap
