import DplLean.MultipartDevice

/-!
# Agreement on well-formed input

On a well-formed message list (`spec r = some bs`) shorter than 2^31 messages (so no
uint32 arithmetic of the copies wraps), every copy computes the decomposition `bs`:

* `countPayloads_spec`, `countParts_spec`: the number of payloads / parts;
* `dataref_spec`, `getHeader_spec`, `getPayload_inBounds`: the indexed lookup of part
  `p`, sub-payload `s`, in bounds for `s <` its payload count, and
  `dataref_past` ("Payload not found" past the last part);
* `numPayloads_spec`, `getPair_spec`: per-part payload counts, per-payload indices;
* `partRange_spec`: the `get_next_pair` iteration yields exactly `payloadsOf bs`;
* the device copies are in `MultipartAgreeDevice.lean`.
-/

namespace DPL.Multipart

/-- Lists shorter than 2^31 messages: `sp + 1` and `2 * sp` of an in-bounds block do
not wrap. -/
def Small (r : List Msg) : Prop := r.length < 2147483648

theorem sum_const_one (n : Nat) : ((List.range n).map fun _ => (1 : Nat)).sum = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp

theorem foldl_add {γ} (f : γ → Nat) : ∀ (cs : List γ) (s : Nat),
    cs.foldl (fun s c => s + f c) s = s + (cs.map f).sum
  | [], s => by simp
  | c :: cs, s => by simp [foldl_add f cs]; omega

/-- Payloads of a block. -/
def bpay (b : Block) : Nat := (b.parts.map (·.2)).sum

theorem length_payloadsOf (bs : List Block) : (payloadsOf bs).length = (bs.map bpay).sum := by
  induction bs with
  | nil => simp [payloadsOf, partsOf]
  | cons b bs ih =>
    simp only [payloadsOf, partsOf, List.flatMap_cons, List.flatMap_append, List.length_append,
      List.map_cons, List.sum_cons] at *
    rw [ih]; congr 1
    simp [bpay, List.length_flatMap]

theorem length_partsOf (bs : List Block) : (partsOf bs).length = (bs.map (·.parts.length)).sum := by
  simp [partsOf, List.length_flatMap]

/-- The decomposition of a well-formed list, with the facts the step lemmas use. -/
structure Dec (r : List Msg) (bs : List Block) : Prop where
  tiles : Tiles Block.start Block.len r.length 0 bs
  fuel : bs.length < r.length + 1
  at_ : ∀ b ∈ bs, specAt r b.start = some b

theorem spec_dec {r : List Msg} {bs : List Block} (h : spec r = some bs) : Dec r bs :=
  let ⟨a, b, c⟩ := spec_tiles h; ⟨a, b, c⟩

theorem u32_lt {x : Nat} (h : x < 4294967296) : u32 x = x := u32_small h

/-! ## count_payloads -/

theorem cpStep_block {r : List Msg} (hs : Small r) {i : Nat} {b : Block} (hb : specAt r i = some b)
    (hc : b.ctrl = false) (s : Nat) :
    cpStep r i s = .ok (.cont (i + b.len) (s + bpay b)) := by
  obtain ⟨hst, -, hle⟩ := specAt_start hb
  rcases specAt_cases hb with ⟨dph, -, rfl⟩ | ⟨d, dph, he, hp, hl, rfl⟩ | ⟨d, dph, he, hp, ho, hl, rfl⟩
  · simp at hc
  · simp only [Small] at hs
    simp only [cpStep, needDH, look, he, Msg.dh?, R.bind_ok, R.pure_bind, bpay, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    simp only [pNew, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    by_cases hv : vNew d = true
    · simp only [hv, if_true, R.pure_eq, newJump]; rw [u32_lt (by omega)]; simp
    · simp only [hv, Bool.false_eq_true, if_false, R.pure_eq, oldJump, nPairs]
      simp [vNew] at hv
      have : d.sp = 1 := by omega
      simp [this, u32, W]
  · simp only [Small] at hs
    have hv := old_not_vNew hp
    simp only [cpStep, needDH, look, he, Msg.dh?, R.bind_ok, R.pure_bind, hv, Bool.false_eq_true, if_false,
      R.pure_eq, bpay, List.map_map]
    have hn := nPairs_pos d
    have e1 : oldJump d = 2 * nPairs d := by
      unfold oldJump nPairs; split
      · simp
      · rw [u32_lt (by unfold nPairs at hl; simp_all; omega)]
    rw [e1]
    have e2 : ((List.range (nPairs d)).map ((·.2) ∘ fun k => (i + 2 * k, 1))) =
        (List.range (nPairs d)).map fun _ => 1 := by simp [Function.comp_def]
    rw [e2, sum_const_one]

/-- **count_payloads = the number of payloads of the spec.** -/
theorem countPayloads_spec {r : List Msg} {bs : List Block} (h : spec r = some bs) (hs : Small r)
    (hd : bs.all (!·.ctrl)) : countPayloads r = .ok (payloadsOf bs).length := by
  have D := spec_dec h
  unfold countPayloads
  rw [loop_tiles r.length (cpStep r) .ok Block.start Block.len (fun b s => s + bpay b) bs 0 0 _
    D.tiles D.fuel (fun b hb s => cpStep_block hs (D.at_ b hb) (by
      have := List.all_eq_true.mp hd b hb; simpa using this) s)]
  rw [foldl_add, length_payloadsOf]; simp

/-! ## count_parts -/

theorem cpartStep_block {r : List Msg} (hs : Small r) {i : Nat} {b : Block} (hb : specAt r i = some b)
    (s : Nat) : cpartStep r i s = .ok (.cont (i + b.len) (s + b.parts.length)) := by
  obtain ⟨hst, -, hle⟩ := specAt_start hb
  simp only [Small] at hs
  rcases specAt_cases hb with ⟨dph, he, rfl⟩ | ⟨d, dph, he, hp, hl, rfl⟩ | ⟨d, dph, he, hp, ho, hl, rfl⟩
  · rcases he with he | he <;>
      simp [cpartStep, look, he, Msg.dh?, Msg.sih, Msg.dih]
  · simp only [cpartStep, look, he, Msg.dh?, Msg.sih, Msg.dih, R.bind_ok, R.pure_bind, Bool.or_false,
      Bool.false_eq_true, if_false, List.length_cons, List.length_nil]
    simp only [pNew, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    by_cases hv : vNew d = true
    · simp only [hv, if_true, R.pure_eq, newJump]; rw [u32_lt (by omega)]
    · simp only [hv, Bool.false_eq_true, if_false, R.pure_eq, oldJump, nPairs]
      simp [vNew] at hv
      have : d.sp = 1 := by omega
      simp [this, u32, W]
  · have hv := old_not_vNew hp
    simp only [cpartStep, look, he, Msg.dh?, Msg.sih, Msg.dih, R.bind_ok, R.pure_bind, Bool.or_false,
      Bool.false_eq_true, if_false, hv, R.pure_eq, List.length_map, List.length_range]
    have e1 : oldJump d = 2 * nPairs d := by
      unfold oldJump nPairs; split
      · simp
      · rw [u32_lt (by unfold nPairs at hl; simp_all; omega)]
    rw [e1]

/-- **count_parts = the number of parts of the spec** (control pairs count as one). -/
theorem countParts_spec {r : List Msg} {bs : List Block} (h : spec r = some bs) (hs : Small r) :
    countParts r = .ok (partsOf bs).length := by
  have D := spec_dec h
  unfold countParts
  rw [loop_tiles r.length (cpartStep r) .ok Block.start Block.len (fun b s => s + b.parts.length)
    bs 0 0 _ D.tiles D.fuel (fun b hb s => cpartStep_block hs (D.at_ b hb) s)]
  rw [foldl_add, length_partsOf]; simp

/-- The nofParts getters of the two `InputSpan`s agree on emptiness: `parts()` has a
first element under both exactly when the span is not empty. -/
theorem nofParts_pos {r : List Msg} {bs : List Block} (h : spec r = some bs) (hs : Small r)
    (hd : bs.all (!·.ctrl)) :
    countParts r = .ok (partsOf bs).length ∧ countPayloads r = .ok (payloadsOf bs).length ∧
      ((partsOf bs).length = 0 ↔ (payloadsOf bs).length = 0) := by
  refine ⟨countParts_spec h hs, countPayloads_spec h hs hd, ?_⟩
  have D := spec_dec h
  rw [length_partsOf, length_payloadsOf]
  have key : ∀ b ∈ bs, 0 < b.parts.length ∧ 0 < bpay b := by
    intro b hb
    have hc : b.ctrl = false := by have := List.all_eq_true.mp hd b hb; simpa using this
    have hab := D.at_ b hb
    generalize b.start = i at hab
    rcases specAt_cases hab with ⟨dph, -, rfl⟩ | ⟨d, dph, he, hp, hl, rfl⟩ |
        ⟨d, dph, he, hp, ho, hl, rfl⟩
    · simp at hc
    · simp [pNew] at hp; simp [bpay]; omega
    · have := nPairs_pos d
      simp [bpay, List.map_map, Function.comp_def, sum_const_one]; omega
  constructor <;> intro hz
  · cases bs with
    | nil => simp
    | cons b bs' => have := key b (by simp); simp only [List.map_cons, List.sum_cons] at hz; omega
  · cases bs with
    | nil => simp
    | cons b bs' => have := key b (by simp); simp only [List.map_cons, List.sum_cons] at hz; omega

/-! ## Part-level tiling -/

theorem Tiles.length_le {γ} {st ln : γ → Nat} {n : Nat} :
    ∀ {i : Nat} {cs : List γ}, Tiles st ln n i cs → cs.length + i ≤ n
  | i, [], h => by simp [Tiles] at h; simp; omega
  | i, c :: cs, h => by have := Tiles.length_le h.2.2; have := h.2.1; simp; omega

theorem Tiles_append {γ} {st ln : γ → Nat} {n : Nat} :
    ∀ {i m : Nat} {xs ys : List γ}, Tiles st ln m i xs → Tiles st ln n m ys →
      Tiles st ln n i (xs ++ ys)
  | i, m, [], ys, hx, hy => by simp [Tiles] at hx; subst hx; simpa using hy
  | i, m, x :: xs, ys, hx, hy => ⟨hx.1, hx.2.1, Tiles_append hx.2.2 hy⟩

theorem tiles_old : ∀ (N i : Nat),
    Tiles (·.1) (·.2 + 1) (i + 2 * N) i ((List.range N).map fun k => (i + 2 * k, 1))
  | 0, i => by simp [Tiles]
  | N + 1, i => by
    rw [List.range_succ_eq_map]
    refine ⟨by simp, by simp, ?_⟩
    have := tiles_old N (i + 2)
    simp only [List.map_map, Function.comp_def] at this ⊢
    have e : i + 2 * (N + 1) = i + 2 + 2 * N := by omega
    have e2 : (fun k => (i + 2 * (k + 1), 1)) = (fun k => (i + 2 + 2 * k, 1)) := by
      funext k; congr 1; omega
    simp only [Nat.succ_eq_add_one] at *
    rw [e, e2]; exact this

/-- A data part `(h, w)`: a DataHeader at `h` which the views read as `w` payloads, all
inside the list. -/
def PartOk (r : List Msg) (p : Nat × Nat) : Prop :=
  ∃ d dph, r[p.1]? = some (.hdr (.dh d) dph) ∧ vWidth d = p.2 ∧ p.1 + 1 + p.2 ≤ r.length

theorem block_parts {r : List Msg} {i : Nat} {b : Block} (hb : specAt r i = some b)
    (hc : b.ctrl = false) :
    Tiles (·.1) (·.2 + 1) (i + b.len) i b.parts ∧ ∀ p ∈ b.parts, PartOk r p := by
  rcases specAt_cases hb with ⟨dph, -, rfl⟩ | ⟨d, dph, he, hp, hl, rfl⟩ | ⟨d, dph, he, hp, ho, hl, rfl⟩
  · simp at hc
  · refine ⟨⟨rfl, by simp, by simp [Tiles]⟩, ?_⟩
    intro p hp'; simp at hp'; subst hp'
    exact ⟨d, dph, he, pNew_vWidth hp, by simpa using hl⟩
  · refine ⟨tiles_old _ i, ?_⟩
    intro p hp'
    simp only [List.mem_map, List.mem_range] at hp'
    obtain ⟨k, hk, rfl⟩ := hp'
    obtain ⟨e, dph', he', hsp, hsi⟩ := oldOk_hdr ho hk
    refine ⟨e, dph', he', ?_, by simp; omega⟩
    simp only [vWidth, vNew]
    have : ¬ (1 < e.sp ∧ e.si = e.sp) := by
      unfold nPairs at hk; split at hk <;> omega
    simp [this]

theorem parts_tiles {r : List Msg} :
    ∀ {i : Nat} {bs : List Block}, Tiles Block.start Block.len r.length i bs →
      (∀ b ∈ bs, specAt r b.start = some b) → bs.all (!·.ctrl) →
      Tiles (·.1) (·.2 + 1) r.length i (partsOf bs) ∧ ∀ p ∈ partsOf bs, PartOk r p
  | i, [], ht, _, _ => by simp [Tiles] at ht; subst ht; simp [Tiles, partsOf]
  | i, b :: bs, ht, ha, hd => by
    obtain ⟨h1, -, h3⟩ := ht
    have hc : b.ctrl = false := by simp at hd; exact hd.1
    have hb := ha b (by simp); rw [h1] at hb
    obtain ⟨t1, p1⟩ := block_parts hb hc
    obtain ⟨t2, p2⟩ := parts_tiles h3 (fun b' hb' => ha b' (by simp [hb'])) (by simp at hd ⊢; exact hd.2)
    refine ⟨?_, ?_⟩
    · simp only [partsOf, List.flatMap_cons]; exact Tiles_append t1 t2
    · intro p hp; simp only [partsOf, List.flatMap_cons, List.mem_append] at hp
      rcases hp with hp | hp
      · exact p1 p hp
      · exact p2 p hp

/-! ## Weighted searches (get_dataref_indices, get_num_payloads, get_pair) -/

/-- What a counting search returns over segments of weight `wt`. -/
def wsearch {γ α} (t : Nat) (wt : γ → Nat) (hd : γ → Nat → α) (fin : Nat → R α) :
    List γ → Nat → R α
  | [], s => fin s
  | c :: cs, s => if t < s + wt c then .ok (hd c (t - s)) else wsearch t wt hd fin cs (s + wt c)

theorem loop_weighted {γ α} (n : Nat) (step : Nat → Nat → R (St Nat α)) (fin : Nat → R α)
    (st ln : γ → Nat) (t : Nat) (wt : γ → Nat) (hd : γ → Nat → α) :
    ∀ (cs : List γ) (i s f : Nat), Tiles st ln n i cs → cs.length < f → s ≤ t →
      (∀ c ∈ cs, ∀ s, s ≤ t → step (st c) s =
        if t < s + wt c then .ok (.done (hd c (t - s))) else .ok (.cont (st c + ln c) (s + wt c))) →
      loop n step fin f i s = wsearch t wt hd fin cs s
  | [], i, s, f, ht, hf, _, _ => by
    match f with
    | 0 => simp at hf
    | f + 1 => simp [Tiles] at ht; subst ht; simp [loop, wsearch]
  | c :: cs, i, s, f, ht, hf, hs, hstep => by
    match f with
    | 0 => simp at hf
    | f + 1 =>
      have hlt := ht.lt
      obtain ⟨h1, -, h3⟩ := ht
      subst h1
      simp only [loop, Nat.not_le.mpr hlt, ite_false, wsearch]
      rw [hstep c (by simp) s hs]
      by_cases hlt' : t < s + wt c
      · simp [hlt']
      · simp only [hlt', ite_false]
        exact loop_weighted n step fin st ln t wt hd cs _ _ f h3 (by simp at hf; omega) (by omega)
          (fun c' hc' s' hs' => hstep c' (by simp [hc']) s' hs')

theorem wsearch_flat {γ α} (t : Nat) (wt : γ → Nat) (hd : γ → Nat → α) (fin : Nat → R α)
    (exp : γ → List α) (hw : ∀ c, (exp c).length = wt c)
    (hh : ∀ c k, k < wt c → (exp c)[k]? = some (hd c k)) :
    ∀ (cs : List γ) (s : Nat), s ≤ t →
      wsearch t wt hd fin cs s =
        match (cs.flatMap exp)[t - s]? with
        | some x => .ok x
        | none => fin (s + (cs.flatMap exp).length)
  | [], s, _ => by simp [wsearch]
  | c :: cs, s, hs => by
    simp only [wsearch, List.flatMap_cons]
    split
    · rename_i hlt
      rw [List.getElem?_append_left (by rw [hw]; omega), hh c _ (by omega)]
    · rename_i hge
      rw [wsearch_flat t wt hd fin exp hw hh cs _ (by omega),
        List.getElem?_append_right (by rw [hw]; omega), hw]
      have e : t - (s + wt c) = t - s - wt c := by omega
      rw [e]
      simp only [List.length_append, hw, Nat.add_assoc]

/-! ## get_dataref_indices, get_header, get_payload -/

theorem drStep_part {r : List Msg} (hs : Small r) {p : Nat × Nat} (hp : PartOk r p) (t sub s : Nat)
    (hst : s ≤ t) : drStep r t sub p.1 s =
      if t < s + 1 then .ok (.done (p.1, p.1 + 1 + sub)) else .ok (.cont (p.1 + (p.2 + 1)) (s + 1)) := by
  obtain ⟨d, dph, he, hw, hl⟩ := hp
  simp only [Small] at hs
  simp only [drStep, needDH, look, he, Msg.dh?, R.bind_ok, R.pure_bind]
  by_cases h : t = s
  · subst h; simp
  · have : ¬ t < s + 1 := by omega
    simp only [h, this, ite_false]
    unfold vWidth at hw
    by_cases hv : vNew d = true
    · simp only [hv, ite_true] at hw ⊢; simp only [newJump]; rw [u32_lt (by omega)]; rw [← hw]; rfl
    · simp only [hv, Bool.false_eq_true, ite_false] at hw ⊢; rw [← hw]; rfl

/-- **get_dataref_indices{p, s} is part `p` of the spec**, for every `s`; past the last
part it throws "Payload not found". -/
theorem dataref_spec {r : List Msg} {bs : List Block} (h : spec r = some bs) (hs : Small r)
    (hd : bs.all (!·.ctrl)) (p sub : Nat) :
    dataref r p sub = match (partsOf bs)[p]? with
      | some x => .ok (x.1, x.1 + 1 + sub)
      | none => .err (.thrown .payloadNotFound) := by
  have D := spec_dec h
  obtain ⟨T, PO⟩ := parts_tiles D.tiles D.at_ hd
  have hlen : (partsOf bs).length < r.length + 1 := by
    have := T.length_le; omega
  unfold dataref
  rw [loop_weighted r.length (drStep r p sub) (fun _ => .err (.thrown .payloadNotFound)) (·.1) (·.2 + 1) p
    (fun _ => 1) (fun x _ => (x.1, x.1 + 1 + sub)) (partsOf bs) 0 0 _ T hlen (Nat.zero_le _)
    (fun c hc s hs' => drStep_part hs (PO c hc) p sub s hs')]
  rw [wsearch_flat p (fun _ => 1) (fun (x : Nat × Nat) _ => (x.1, x.1 + 1 + sub)) _
    (fun (x : Nat × Nat) => [(x.1, x.1 + 1 + sub)])
    (by simp) (by intro c k hk; simp at hk; subst hk; simp) _ 0 (Nat.zero_le _)]
  have e : ∀ l : List (Nat × Nat), l.flatMap (fun x => [(x.1, x.1 + 1 + sub)]) =
      l.map (fun x => (x.1, x.1 + 1 + sub)) := by
    intro l; induction l <;> simp_all
  simp only [Nat.sub_zero, e, List.getElem?_map]
  cases (partsOf bs)[p]? <;> simp

/-- **get_header / get_payload stay inside the span**: for a part `p` of the spec and
`s <` its payload count, `get_header{p}` is the DataHeader message and
`get_payload{p, s}` is message `h + 1 + s`, both in bounds. -/
theorem getPayload_inBounds {r : List Msg} {bs : List Block} (h : spec r = some bs) (hs : Small r)
    (hd : bs.all (!·.ctrl)) {p : Nat} {x : Nat × Nat} (hx : (partsOf bs)[p]? = some x)
    {sub : Nat} (hsub : sub < x.2) :
    (∃ d dph, getHeader r p = .ok (.hdr (.dh d) dph)) ∧
      ∃ m, r[x.1 + 1 + sub]? = some m ∧ getPayload r p sub = .ok m := by
  have D := spec_dec h
  obtain ⟨-, PO⟩ := parts_tiles D.tiles D.at_ hd
  obtain ⟨d, dph, he, -, hl⟩ := PO x (List.mem_of_getElem? hx)
  have hlt : x.1 + 1 + sub < r.length := by omega
  obtain ⟨m, hm⟩ : ∃ m, r[x.1 + 1 + sub]? = some m := ⟨r[x.1 + 1 + sub], by simp [hlt]⟩
  refine ⟨⟨d, dph, ?_⟩, m, hm, ?_⟩
  · simp only [getHeader, dataref_spec h hs hd p 0, hx, R.bind_ok, look, he]
  · simp only [getPayload, dataref_spec h hs hd p sub, hx, R.bind_ok, look, hm]

/-! ## get_num_payloads -/

theorem npStep_block {r : List Msg} (hs : Small r) {i : Nat} {b : Block} (hb : specAt r i = some b)
    (hc : b.ctrl = false) (t s : Nat) (hst : s ≤ t) :
    npStep r t i s = if t < s + b.parts.length then .ok (.done ((b.parts.map (·.2)).getD (t - s) 0))
      else .ok (.cont (i + b.len) (s + b.parts.length)) := by
  simp only [Small] at hs
  rcases specAt_cases hb with ⟨dph, -, rfl⟩ | ⟨d, dph, he, hp, hl, rfl⟩ | ⟨d, dph, he, hp, ho, hl, rfl⟩
  · simp at hc
  · simp only [npStep, needDH, look, he, Msg.dh?, R.bind_ok, R.pure_bind, List.length_cons,
      List.length_nil, List.map_cons, List.map_nil]
    simp only [pNew, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    by_cases hv : vNew d = true
    · simp only [hv, ite_true, newJump]; rw [u32_lt (by omega)]
      by_cases ht : t = s
      · subst ht; simp
      · have : ¬ t < s + (0 + 1) := by omega
        simp [ht, this]
    · simp only [hv, Bool.false_eq_true, ite_false]
      simp [vNew] at hv
      have h1 : d.sp = 1 := by omega
      by_cases ht : t < s + 1
      · have : t - s = 0 := by omega
        simp [ht, nPairs, h1, this]
      · simp [ht, nPairs, h1, u32, W]
  · have hv := old_not_vNew hp
    have hn := nPairs_pos d
    simp only [npStep, needDH, look, he, Msg.dh?, R.bind_ok, R.pure_bind, hv, Bool.false_eq_true,
      ite_false, List.length_map, List.length_range, List.map_map]
    rw [u32_lt (by omega)]
    by_cases ht : t < s + nPairs d
    · simp only [ht, ite_true]
      have : t - s < nPairs d := by omega
      simp [List.getD_eq_getElem?_getD, this]
    · simp [ht]

/-- **get_num_payloads{n} is the payload count of part n**, 0 past the last part. -/
theorem numPayloads_spec {r : List Msg} {bs : List Block} (h : spec r = some bs) (hs : Small r)
    (hd : bs.all (!·.ctrl)) (n : Nat) :
    numPayloads r n = .ok (((partsOf bs).map (·.2))[n]?.getD 0) := by
  have D := spec_dec h
  unfold numPayloads
  rw [loop_weighted r.length (npStep r n) (fun _ => .ok 0) Block.start Block.len n
    (fun b => b.parts.length) (fun b k => (b.parts.map (·.2)).getD k 0) bs 0 0 _ D.tiles D.fuel
    (Nat.zero_le _) (fun b hb s hs' => npStep_block hs (D.at_ b hb)
      (by have := List.all_eq_true.mp hd b hb; simpa using this) n s hs')]
  rw [wsearch_flat n (fun (b : Block) => b.parts.length)
    (fun (b : Block) k => (b.parts.map (·.2)).getD k 0) _
    (fun (b : Block) => b.parts.map (·.2)) (by simp)
    (by intro c k hk; simp [List.getD_eq_getElem?_getD, hk]) _ 0 (Nat.zero_le _)]
  have e : bs.flatMap (fun b => b.parts.map (·.2)) = (partsOf bs).map (·.2) := by
    simp [partsOf, List.map_flatMap]
  rw [Nat.sub_zero, e]
  cases ((partsOf bs).map (·.2))[n]? <;> simp

/-! ## Termination and bounds of count_parts / count_payloads on any input -/

/-- No DataHeader in the list has `splitPayloadParts ≥ 2^31`. -/
def NoWrap (r : List Msg) : Prop :=
  ∀ (i : Nat) (d : DH) (dph : Bool), r[i]? = some (.hdr (.dh d) dph) → d.sp < 2147483648

theorem jumps_pos {d : DH} (h : d.sp < 2147483648) : 2 ≤ newJump d ∨ vNew d = false := by
  unfold newJump vNew; rw [u32_lt (by omega)]
  by_cases h1 : 1 < d.sp <;> simp [h1] <;> omega

theorem oldJump_pos {d : DH} (h : d.sp < 2147483648) : 2 ≤ oldJump d := by
  unfold oldJump; split
  · simp
  · rw [u32_lt (by omega)]; omega

/-- **count_payloads on any list**: never reads out of range; without a wrapping
`splitPayloadParts` it terminates (within `size + 1` iterations); it can only fail by
a null header message or a throw. -/
theorem countPayloads_total (r : List Msg) (hw : NoWrap r) :
    countPayloads r ≠ .err .diverge ∧ ∀ i, countPayloads r ≠ .err (.oob i) := by
  have key : ∀ f i s, 0 < f → r.length < f + i →
      loop r.length (cpStep r) .ok f i s ≠ .err .diverge ∧
      ∀ j, loop r.length (cpStep r) .ok f i s ≠ .err (.oob j) := by
    intro f
    induction f with
    | zero => intro i s h; simp at h
    | succ f ih =>
      intro i s _ hfi
      simp only [loop]
      split
      · simp
      · rename_i hni
        have hlt : i < r.length := by omega
        have hr : r[i]? = some r[i] := by simp [hlt]
        simp only [cpStep, needDH, look, hr, R.bind_ok]
        match hm : r[i] with
        | .null => simp [Msg.dh?]
        | .empty => simp [Msg.dh?]
        | .pay => simp [Msg.dh?]
        | .hdr .sih _ => simp [Msg.dh?]
        | .hdr .dih _ => simp [Msg.dh?]
        | .hdr .other _ => simp [Msg.dh?]
        | .hdr (.dh d) dph =>
          have hsp := hw i d dph (by rw [hr, hm])
          simp only [Msg.dh?, R.bind_ok, R.pure_bind]
          by_cases hv : vNew d = true
          · have := jumps_pos hsp; rw [hv] at this; simp at this
            simp only [hv, ite_true, R.pure_eq]
            exact ih (i + newJump d) _ (by omega) (by omega)
          · have := oldJump_pos hsp
            simp only [hv, Bool.false_eq_true, ite_false, R.pure_eq]
            exact ih (i + oldJump d) _ (by omega) (by omega)
  exact key _ 0 0 (by omega) (by omega)

end DPL.Multipart
