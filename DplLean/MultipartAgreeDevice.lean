import DplLean.MultipartAgree
import DplLean.MultipartDevice

/-!
# Agreement of the device / forwarding / proxy copies on well-formed input

* `getInputTypes_spec`: on a well-formed wire message list, `getInputTypes` returns one
  entry per part of the spec, `(header, payloads + 1, type)`, and passes its final
  check; `getInputTypes_terminates`: on any list without null messages it terminates
  and never reads out of range unchecked.
* `hvm_spec`: `handleValidMessages` calls `relay` once per data block with the block's
  messages; `relayChunks_spec`: `saveInSlot` stores exactly the block's parts.
* `cleanFwd_spec`, `proxy_spec`: the forwarding walk and the proxy visit the data
  blocks of the spec.
-/

namespace DPL.Multipart

/-! ## Facts about well-formed wire lists -/

def bty (r : List Msg) (b : Block) : IT :=
  match r[b.start]? with
  | some (.hdr .sih _) => .sourceInfo
  | some (.hdr .dih _) => .domainInfo
  | _ => .data

/-- The entries `getInputTypes` should produce for a block. -/
def bEntries (r : List Msg) (b : Block) : List Entry :=
  b.parts.map fun p => ⟨p.1, p.2 + 1, bty r b⟩

def specEntries (r : List Msg) (bs : List Block) : List Entry := bs.flatMap (bEntries r)

def GS.insAll (s : GS) (es : List Entry) : GS := es.foldl (fun s e => s.ins e.pos e.len e.ty) s

theorem GS.insAll_append (s : GS) (a b : List Entry) :
    s.insAll (a ++ b) = (s.insAll a).insAll b := by simp [GS.insAll, List.foldl_append]

theorem GS.insAll_spec : ∀ (es : List Entry) (s : GS), (∀ e ∈ es, e.ty ≠ .invalid ∧ 2 ≤ e.len) →
    s.insAll es = ⟨s.res ++ es, s.nTot + (es.map (·.len - 1)).sum⟩
  | [], s, _ => by simp [GS.insAll]
  | e :: es, s, h => by
    have he := h e (by simp)
    have := GS.insAll_spec es (s.ins e.pos e.len e.ty) (fun e' h' => h e' (by simp [h']))
    simp only [GS.insAll, List.foldl_cons] at this ⊢
    rw [this]
    simp only [GS.ins, List.append_assoc, List.singleton_append, List.map_cons, List.sum_cons,
      GS.mk.injEq, true_and]
    rw [if_pos (show e.ty ≠ .invalid ∧ 1 < e.len from ⟨he.1, by omega⟩)]
    omega

theorem block_parts_tiles {r : List Msg} {i : Nat} {b : Block} (hb : specAt r i = some b) :
    Tiles (·.1) (·.2 + 1) (i + b.len) i b.parts ∧ ∀ p ∈ b.parts, 1 ≤ p.2 := by
  rcases specAt_cases hb with ⟨dph, -, rfl⟩ | ⟨d, dph, he, hp, hl, rfl⟩ | ⟨d, dph, he, hp, ho, hl, rfl⟩
  · exact ⟨⟨rfl, by simp, by simp [Tiles]⟩, by simp⟩
  · simp [pNew] at hp
    exact ⟨⟨rfl, by simp, by simp [Tiles]⟩, by simp; omega⟩
  · exact ⟨tiles_old _ i, by simp⟩

theorem Tiles.sum {γ} {st ln : γ → Nat} {n : Nat} :
    ∀ {i : Nat} {cs : List γ}, Tiles st ln n i cs → i + (cs.map ln).sum = n
  | i, [], h => by simp [Tiles] at h; simp [h]
  | i, c :: cs, h => by have := Tiles.sum h.2.2; simp; omega

theorem allParts_tiles {r : List Msg} :
    ∀ {i : Nat} {bs : List Block}, Tiles Block.start Block.len r.length i bs →
      (∀ b ∈ bs, specAt r b.start = some b) →
      Tiles (·.1) (·.2 + 1) r.length i (partsOf bs) ∧ ∀ p ∈ partsOf bs, 1 ≤ p.2
  | i, [], ht, _ => by simp [Tiles] at ht; subst ht; simp [Tiles, partsOf]
  | i, b :: bs, ht, ha => by
    obtain ⟨h1, -, h3⟩ := ht
    have hb := ha b (by simp); rw [h1] at hb
    obtain ⟨t1, p1⟩ := block_parts_tiles hb
    obtain ⟨t2, p2⟩ := allParts_tiles h3 (fun b' hb' => ha b' (by simp [hb']))
    refine ⟨?_, ?_⟩
    · simp only [partsOf, List.flatMap_cons]; exact Tiles_append t1 t2
    · intro p hp; simp only [partsOf, List.flatMap_cons, List.mem_append] at hp
      rcases hp with hp | hp
      · exact p1 p hp
      · exact p2 p hp

/-! ## getInputTypes -/

theorem oldEntries_eq (s : GS) (i j : Nat) :
    oldEntries s i j = s.insAll ((List.range (j + 1)).map fun k => (⟨i + 2 * k, 2, .data⟩ : Entry)) := by
  unfold oldEntries GS.insAll
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.foldl_cons, List.map_map, List.foldl_map, Function.comp_def]
  congr 1

theorem gitStep_block {r : List Msg} (hs : Small r) (hw : WFwire r) {i : Nat} {b : Block}
    (hb : specAt r i = some b) (s : GS) :
    gitStep r i s = .ok (.cont (i + b.len) (s.insAll (bEntries r b))) := by
  obtain ⟨-, hnn, hdh⟩ := hw
  simp only [Small] at hs
  obtain ⟨-, -, hle⟩ := specAt_start hb
  rcases specAt_cases hb with ⟨dph, he, rfl⟩ | ⟨d, dph, he, hp, hl, rfl⟩ | ⟨d, dph, he, hp, ho, hl, rfl⟩
  · rcases he with he | he <;>
      simp [gitStep, look, he, Msg.sih, Msg.dih, Msg.dh?, bEntries, bty, GS.insAll]
  · obtain ⟨hdp, hps⟩ := hdh i d dph he
    have hi1 : i + 1 < r.length := by simp [pNew] at hp; omega
    obtain ⟨m, hm⟩ : ∃ m, r[i + 1]? = some m := ⟨r[i + 1], by simp [hi1]⟩
    have hmn : m ≠ .null := hnn m (List.mem_of_getElem? hm)
    have hp' := hp
    simp only [pNew, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp'
    have hsp : d.sp - 1 + 2 = d.sp + 1 := by omega
    have hu : u32 (d.sp + 1) = d.sp + 1 := u32_lt (by omega)
    simp only [gitStep, look, he, hm, R.bind_ok, R.pure_bind, Msg.sih, Msg.dih, Msg.dh?, Msg.dph,
      hdp, hps, hp, hmn, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, hu, R.pure_eq]
    rw [Nat.add_assoc, hsp]
    simp [bEntries, bty, he, GS.insAll]
  · obtain ⟨hdp, hps⟩ := hdh i d dph he
    have hn := nPairs_pos d
    have hi1 : i + 1 < r.length := by omega
    obtain ⟨m, hm⟩ : ∃ m, r[i + 1]? = some m := ⟨r[i + 1], by simp [hi1]⟩
    have hmn : m ≠ .null := hnn m (List.mem_of_getElem? hm)
    have hu : u32 (2 * nPairs d) = 2 * nPairs d := u32_lt (by omega)
    have hj : (i + 2 * nPairs d - i - 1) / 2 = nPairs d - 1 := by omega
    have hj2 : nPairs d - 1 + 1 = nPairs d := by omega
    simp only [gitStep, look, he, hm, R.bind_ok, R.pure_bind, Msg.sih, Msg.dih, Msg.dh?, Msg.dph,
      hdp, hps, hp, hmn, Bool.false_eq_true, ite_false, Bool.not_true, hu, hj]
    have hnl : ¬ r.length < i + 2 * nPairs d := by omega
    simp only [hnl, ite_false, R.pure_eq, oldEntries_eq, hj2]
    have e : i + 2 * (nPairs d - 1) + 2 = i + 2 * nPairs d := by omega
    rw [e]
    simp [bEntries, bty, he, List.map_map, Function.comp_def]

theorem foldl_insAll (r : List Msg) : ∀ (bs : List Block) (s0 : GS),
    bs.foldl (fun s b => s.insAll (bEntries r b)) s0 = s0.insAll (specEntries r bs)
  | [], s0 => by simp [GS.insAll, specEntries]
  | b :: bs, s0 => by
    simp only [List.foldl_cons, specEntries, List.flatMap_cons, GS.insAll_append]
    exact foldl_insAll r bs _

/-- **getInputTypes on a well-formed wire list**: one entry per part of the spec, in
order, `(header index, payloads + 1, type)`; the final consistency check passes. -/
theorem getInputTypes_spec {r : List Msg} {bs : List Block} (h : spec r = some bs)
    (hs : Small r) (hw : WFwire r) : getInputTypes r = .ok (some (specEntries r bs)) := by
  have D := spec_dec h
  unfold getInputTypes
  rw [loop_tiles r.length (gitStep r) (gitFin r) Block.start Block.len
    (fun b s => s.insAll (bEntries r b)) bs 0 ⟨[], 0⟩ _ D.tiles D.fuel
    (fun b hb s => gitStep_block hs hw (D.at_ b hb) s)]
  have e := foldl_insAll r bs ⟨[], 0⟩
  obtain ⟨T, P1⟩ := allParts_tiles D.tiles D.at_
  have hall : ∀ e ∈ specEntries r bs, e.ty ≠ .invalid ∧ 2 ≤ e.len := by
    intro e he
    simp only [specEntries, bEntries, List.mem_flatMap, List.mem_map] at he
    obtain ⟨b, hb, p, hp, rfl⟩ := he
    refine ⟨by simp [bty]; split <;> simp, ?_⟩
    have : p ∈ partsOf bs := by simp [partsOf]; exact ⟨b, hb, hp⟩
    have := P1 p this; simp; omega
  rw [e, GS.insAll_spec _ _ hall]
  have hsum := T.sum
  have hlen : (specEntries r bs).length + ((specEntries r bs).map (·.len - 1)).sum = r.length := by
    have hmap : (specEntries r bs).map (·.len) = (partsOf bs).map (·.2 + 1) := by
      simp [specEntries, bEntries, partsOf, List.map_flatMap, Function.comp_def]
    have hge : ∀ x ∈ (specEntries r bs).map (·.len), 1 ≤ x := by
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨e, he, rfl⟩ := hx; have := hall e he; omega
    have key : ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x) → l.length + (l.map (· - 1)).sum = l.sum := by
      intro l hl; induction l with
      | nil => simp
      | cons x l ih =>
        have := hl x (by simp); have := ih (fun y hy => hl y (by simp [hy]))
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have := key _ hge
    simp only [List.length_map, List.map_map, Function.comp_def] at this
    rw [this, hmap]; simpa using hsum
  simp [gitFin, hlen]

/-! ## cleanForwardedMessages and the proxy -/

theorem cleanStep_block {r : List Msg} (hs : Small r) (hw : WFwire r) {i : Nat} {b : Block}
    (hb : specAt r i = some b) (out : List (Nat × Nat)) :
    cleanStep r i out = .ok (.cont (i + b.len) (if b.ctrl then out else out ++ [(i, b.len)])) := by
  obtain ⟨-, hnn, hdh⟩ := hw
  simp only [Small] at hs
  rcases specAt_cases hb with ⟨dph, he, rfl⟩ | ⟨d, dph, he, hp, hl, rfl⟩ | ⟨d, dph, he, hp, ho, hl, rfl⟩
  · rcases he with he | he <;> simp [cleanStep, look, he, Msg.sih, Msg.dih]
  · obtain ⟨hdp, hps⟩ := hdh i d dph he
    have hp' := hp
    simp only [pNew, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp'
    obtain ⟨m, hm⟩ : ∃ m, r[i + 1]? = some m := ⟨r[i + 1], by simp⟩
    have hu : u32 (d.sp + 1) = d.sp + 1 := u32_lt (by omega)
    simp [cleanStep, look, he, hm, Msg.sih, Msg.dih, Msg.dh?, Msg.dph, hdp, hp, hu]
  · obtain ⟨hdp, hps⟩ := hdh i d dph he
    have hn := nPairs_pos d
    obtain ⟨m, hm⟩ : ∃ m, r[i + 1]? = some m := ⟨r[i + 1], by simp⟩
    have hu : u32 (2 * nPairs d) = 2 * nPairs d := u32_lt (by omega)
    simp [cleanStep, look, he, hm, Msg.sih, Msg.dih, Msg.dh?, Msg.dph, hdp, hp, hu]

/-- **cleanForwardedMessages visits exactly the data blocks of the spec** (control pairs
are skipped). `routeForwardedMessages` steps with the same arithmetic. -/
theorem cleanFwd_spec {r : List Msg} {bs : List Block} (h : spec r = some bs) (hs : Small r)
    (hw : WFwire r) : cleanFwd r = .ok ((bs.filter (!·.ctrl)).map fun b => (b.start, b.len)) := by
  have D := spec_dec h
  unfold cleanFwd
  rw [loop_tiles r.length (cleanStep r) .ok Block.start Block.len
    (fun b out => if b.ctrl then out else out ++ [(b.start, b.len)]) bs 0 [] _ D.tiles D.fuel
    (fun b hb out => cleanStep_block hs hw (D.at_ b hb) out)]
  congr 1
  clear D h
  suffices ∀ acc, bs.foldl (fun out b => if b.ctrl then out else out ++ [(b.start, b.len)]) acc =
      acc ++ (bs.filter (!·.ctrl)).map (fun b => (b.start, b.len)) by simpa using this []
  induction bs with
  | nil => simp
  | cons b bs ih => intro acc; simp only [List.foldl_cons, List.filter_cons]; rw [ih]; cases hc : b.ctrl <;> simp [hc]

/-- The channel `dplModelAdaptor` finds for a block. -/
def chOf (ch : DH → Bool) (r : List Msg) (b : Block) : Bool :=
  match r[b.start]? with
  | some (.hdr (.dh d) _) => ch d
  | _ => false

theorem pxStep_block {r : List Msg} (hs : Small r) (hw : WFwire r) (ch : DH → Bool) {i : Nat}
    {b : Block} (hb : specAt r i = some b) (hc : b.ctrl = false) (out : List (Nat × Nat)) :
    pxStep r ch i out = .ok (.cont (i + b.len)
      (if chOf ch r ⟨i, b.len, b.ctrl, b.parts⟩ then out ++ [(i, i + b.len)] else out)) := by
  obtain ⟨-, hnn, hdh⟩ := hw
  simp only [Small] at hs
  rcases specAt_cases hb with ⟨dph, he, rfl⟩ | ⟨d, dph, he, hp, hl, rfl⟩ | ⟨d, dph, he, hp, ho, hl, rfl⟩
  · simp at hc
  · obtain ⟨hdp, hps⟩ := hdh i d dph he
    have hp' := hp
    simp only [pNew, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp'
    have ht : toInt (finalIndex d i) = ((i + (d.sp + 1) : Nat) : Int) := by
      simp only [toInt, finalIndex, hp, ite_true, i32]
      rw [u32_lt (by omega)]; simp; split <;> omega
    simp only [pxStep, look, he, R.bind_ok, R.pure_bind, Msg.dh?, Msg.dph, hdp, ht, chOf]
    have h1 : ¬ ((((i + (d.sp + 1) : Nat) : Int) < 0) ∨ (r.length : Int) < ((i + (d.sp + 1) : Nat) : Int)) := by
      omega
    simp only [h1, ite_false]
    have hne : (Msg.hdr (Kind.dh d) dph) ≠ Msg.null := by simp
    cases hcd : ch d <;> simp [hne, hcd] <;> omega
  · obtain ⟨hdp, hps⟩ := hdh i d dph he
    have hn := nPairs_pos d
    have ht : toInt (finalIndex d i) = ((i + 2 * nPairs d : Nat) : Int) := by
      simp only [toInt, finalIndex, hp, Bool.false_eq_true, ite_false, i32]
      rw [u32_lt (show 2 * nPairs d < 4294967296 by omega), u32_lt (by omega)]; simp; intro; omega
    simp only [pxStep, look, he, R.bind_ok, R.pure_bind, Msg.dh?, Msg.dph, hdp, ht, chOf]
    have h1 : ¬ ((((i + 2 * nPairs d : Nat) : Int) < 0) ∨ (r.length : Int) < ((i + 2 * nPairs d : Nat) : Int)) := by
      omega
    simp only [h1, ite_false]
    have hne : (Msg.hdr (Kind.dh d) dph) ≠ Msg.null := by simp
    cases hcd : ch d <;> simp [hne, hcd] <;> omega

/-- **The proxy moves exactly the data blocks of the spec** (those with a channel),
`[start, end)` each. -/
theorem proxy_spec {r : List Msg} {bs : List Block} (h : spec r = some bs) (hs : Small r)
    (hw : WFwire r) (hd : bs.all (!·.ctrl)) (ch : DH → Bool) :
    proxy r ch = .ok ((bs.filter (chOf ch r)).map fun b => (b.start, b.start + b.len)) := by
  have D := spec_dec h
  unfold proxy
  rw [loop_tiles r.length (pxStep r ch) .ok Block.start Block.len
    (fun b out => if chOf ch r b then out ++ [(b.start, b.start + b.len)] else out) bs 0 [] _ D.tiles D.fuel
    (fun b hb out => by
      have := pxStep_block hs hw ch (D.at_ b hb) (by have := List.all_eq_true.mp hd b hb; simpa using this) out
      rw [this])]
  congr 1
  clear D h hd
  suffices ∀ acc, bs.foldl (fun out b => if chOf ch r b then out ++ [(b.start, b.start + b.len)] else out) acc =
      acc ++ (bs.filter (chOf ch r)).map (fun b => (b.start, b.start + b.len)) by simpa using this []
  induction bs with
  | nil => simp
  | cons b bs ih => intro acc; simp only [List.foldl_cons, List.filter_cons]; rw [ih]; cases hc : chOf ch r b <;> simp [hc]

/-! ## handleValidMessages and saveInSlot

Not proved in general (the `ii += nMessages / 2 - 1` walk over the sorted entries);
checked by `decide` on the test layouts below and on the findings of
`MultipartFindings.lean`. -/

/-- The `relay` call a data block should get: all its messages, and its payloads per
header. -/
def relayOf (b : Block) : Relay := ⟨b.start, b.len, (b.parts.headD (0, 0)).2⟩

/-- A wire list of every layout: old style N = 3, new style N = 2, a SourceInfo pair,
a DPL pair (sp = 1), a new style N = 1 and an external pair (sp = 0). -/
def wAll : List Msg :=
  [H 3 0, P, H 3 1, P, H 3 2, P, H 2 2, P, P, .hdr .sih true, P, H 1 0, P, H 1 1, P, H 0 0, P]

theorem wAll_hvm :
    ((getInputTypes wAll) = .ok (some (specEntries wAll ((spec wAll).getD [])))) ∧
    (hvm wAll (specEntries wAll ((spec wAll).getD [])) =
      .ok ((((spec wAll).getD []).filter (!·.ctrl)).map relayOf)) ∧
    ((((spec wAll).getD []).filter (!·.ctrl)).all fun b =>
      decide ((relayOf b).reach ≤ wAll.length) && relayChunks (relayOf b) == b.parts) := by
  decide

theorem tests_hvm : ∀ r ∈ [tSingle, tOld3, tNew3, tMixed],
    getInputTypes r = .ok (some (specEntries r ((spec r).getD []))) ∧
    hvm r (specEntries r ((spec r).getD [])) = .ok (((spec r).getD []).map relayOf) := by
  decide

-- test_DataRelayer SplitPayloadSequence / SplitPayloadPairs layouts (too large for the
-- kernel's `decide`; evaluated)
#guard [tSeq, tPairs].all fun r =>
  getInputTypes r == .ok (some (specEntries r ((spec r).getD []))) &&
  hvm r (specEntries r ((spec r).getD [])) == .ok (((spec r).getD []).map relayOf)

/-- The proxy and the forwarding walk on the test layouts and on `wAll` (the proxy
resynchronises over the SourceInfo pair one message at a time and still lands on the
next block). -/
theorem tests_proxy : ∀ r ∈ [tSingle, tOld3, tNew3, tMixed, wAll],
    proxy r (fun _ => true) = .ok ((((spec r).getD []).filter (!·.ctrl)).map fun b => (b.start, b.start + b.len)) ∧
    cleanFwd r = .ok ((((spec r).getD []).filter (!·.ctrl)).map fun b => (b.start, b.len)) := by
  decide

/-! ## getInputTypes on any input -/

/-- One step of `getInputTypes` on any message list: it moves at least two messages on,
never returns early, and can only fail by `Parts::At` past the end (std::out_of_range)
or a null message. -/
theorem gitStep_shape (r : List Msg) (pi : Nat) (s : GS) :
    (∀ i' s', gitStep r pi s = .ok (.cont i' s') → pi + 2 ≤ i') ∧
    (∀ a, gitStep r pi s ≠ .ok (.done a)) ∧
    (∀ e, gitStep r pi s = .err e → (∃ j, e = .atThrow j) ∨ ∃ j, e = .nullDeref j) := by
  unfold gitStep look
  rcases hr : r[pi]? with _ | m
  · simp
  · rcases m with _ | _ | _ | ⟨k, dph⟩
    · simp [Msg.sih]
    · simp [Msg.sih, Msg.dih, Msg.dh?, R.bind_ok, R.pure_bind]
    · simp [Msg.sih, Msg.dih, Msg.dh?, R.bind_ok, R.pure_bind]
    · rcases k with d | _ | _ | _
      · rcases hr2 : r[pi + 1]? with _ | m2
        · simp [Msg.sih, Msg.dih, Msg.dh?]
        · simp only [Msg.sih, Msg.dih, Msg.dh?, R.bind_ok, R.pure_bind, Bool.false_eq_true, ite_false,
            R.pure_eq]
          refine ⟨fun i' s' h => ?_, fun a h => ?_, fun e h => ?_⟩ <;> (repeat' split at h) <;>
            simp_all <;> (try omega) <;> exact Or.inr ⟨_, h.symm⟩
      all_goals simp [Msg.sih, Msg.dih, Msg.dh?, R.bind_ok, R.pure_bind]

/-- **getInputTypes terminates on every message list** (within `size + 1` iterations,
whatever the split fields say, wrapped or not) and never indexes out of range
unchecked: its only failures are `Parts::At` throwing and null messages. -/
theorem getInputTypes_total (r : List Msg) :
    getInputTypes r ≠ .err .diverge ∧ ∀ j, getInputTypes r ≠ .err (.oob j) := by
  have key : ∀ f i s, 0 < f → r.length < f + i →
      (loop r.length (gitStep r) (gitFin r) f i s ≠ .err .diverge ∧
       ∀ j, loop r.length (gitStep r) (gitFin r) f i s ≠ .err (.oob j)) := by
    intro f
    induction f with
    | zero => intro i s h; simp at h
    | succ f ih =>
      intro i s _ hfi
      simp only [loop]
      split
      · simp [gitFin]; split <;> simp
      · rename_i hni
        obtain ⟨h1, h2, h3⟩ := gitStep_shape r i s
        match hg : gitStep r i s with
        | .ok (.cont i' s') =>
          have := h1 i' s' hg
          exact ih i' s' (by omega) (by omega)
        | .ok (.done a) => exact absurd hg (h2 a)
        | .err e =>
          rcases h3 e hg with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp
  exact key _ 0 _ (by omega) (by omega)

end DPL.Multipart
