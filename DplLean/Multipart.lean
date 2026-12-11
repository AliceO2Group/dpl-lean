import DplLean.Arena
import DplLean.ViewWalk

/-!
# Splitting a FairMQ multipart into header/payload blocks (leansurvey target #1)

Source: O2 remote/dev 4d9629c314bc. C++ copies: ~/src/data/multipart-20261211/src/.

## The wire format (the spec)

A message list (a `fair::mq::Parts` on a channel, or one input's span in the relayer
cache) is a sequence of *blocks*. A block starts with a header message, a
`o2::header::Stack` whose first header is a `DataHeader` with `splitPayloadParts` (sp)
and `splitPayloadIndex` (si), or a control header (`SourceInfoHeader`,
`DomainInfoHeader`) followed by one payload. A data block is

* new style ("1 + N"): one header with `si == sp == N > 0`, then N payloads.
  Producer: `benchmark_ExternalFairMQDeviceProxies.cxx:316` and DataDistribution; the
  relayer stores it as one part with N payloads (`DataRelayer::relay` with
  `nPayloads = N`, test_DataRelayer `SplitPayloadSequence`).
* old style ("N x 2"): N `[header, payload]` pairs, every header with `sp == N` and
  `si = 0 .. N-1` (`benchmark_ExternalFairMQDeviceProxies.cxx:330-333`,
  test_DataRelayer `SplitPayloadPairs`). N = 1 is the ordinary pair: DPL's own
  producer (`DataAllocator::headerMessageFromOutput`, DataAllocator.cxx:108) uses
  the `DataHeader()` default `sp = 1, si = 0` (DataHeader.h:697-700), external
  proxies use `sp = 0, si = 0` (ExternalFairMQDeviceProxy.cxx:424). `sp = 0` means
  one pair (DataHeader.h comment, and every copy's `sp ? sp : 1`).

Two tests for "new style" coexist: the views use `sp > 1 && si == sp`
(DataModelViews.h:41), the device / helpers / proxy use `sp > 0 && sp == si`
(DataProcessingDevice.cxx:1992). They differ only on `sp = si = 1`, a block of two
messages in both readings (`pNew_vNew`).

## The model

`Msg` abstracts one `fair::mq::MessagePtr` to what the copies look at: moved-from
(`null`, any `->GetData()` is a null dereference), `GetData() == nullptr` (`empty`),
bytes without a BaseHeader (`pay`), or a header stack (`hdr`) with its first
DataHeader / SourceInfoHeader / DomainInfoHeader and whether a DataProcessingHeader is
present. `DH.psOk` abstracts `dh->payloadSize <= parts.At(pi + 1)->GetSize()`.
The header-stack walk itself (`get<T>`, `BaseHeader::next`) is in
`MultipartStack.lean`.

Every copy is a loop `loop n step fin fuel i s` (`while (i < n) ...`): a step returns
`cont i' s'` or an early `done`, and running out of fuel is `diverge`, i.e. the C++
loop does not terminate. Indexing is partial: `oob i` is an unchecked
`operator[]` / raw-pointer access past the end (UB), `atThrow i` is
`fair::mq::Parts::At` (`fParts.at`, throws `std::out_of_range`). uint32 arithmetic
of the C++ (`sp + 1`, `2 * sp`) is `u32`.
-/

namespace DPL.Multipart

/-! ## Messages and results -/

/-- 2^32: `splitPayloadParts` / `splitPayloadIndex` are `uint32_t` (DataHeader.h:626-627). -/
def W : Nat := 4294967296

/-- uint32 arithmetic (`header->splitPayloadParts + 1`, `2 * header->splitPayloadParts`). -/
def u32 (x : Nat) : Nat := x % W

theorem u32_small {x : Nat} (h : x < W) : u32 x = x := Nat.mod_eq_of_lt h

structure DH where
  sp : Nat
  si : Nat
  /-- `dh->payloadSize <= parts.At(pi + 1)->GetSize()` -/
  psOk : Bool := true
  deriving DecidableEq, Repr

inductive Kind where
  | dh (d : DH)
  | sih
  | dih
  | other
  deriving DecidableEq, Repr

inductive Msg where
  /-- moved-from `MessagePtr` -/
  | null
  /-- `GetData() == nullptr` -/
  | empty
  /-- bytes without a BaseHeader -/
  | pay
  /-- a header stack: its first DataHeader / SourceInfo / DomainInfo, and a DPH? -/
  | hdr (k : Kind) (dph : Bool)
  deriving DecidableEq, Repr

inductive Exc where
  | notDataHeader
  | headerInfoNotFound
  | payloadNotFound
  /-- `BaseHeader::throwInconsistentStackError` -/
  | inconsistentStack
  /-- `BaseHeader::sanityCheck` (wrong header version) -/
  | badVersion
  deriving DecidableEq, Repr

inductive Fault where
  /-- unchecked `operator[]` / raw pointer past the end: UB -/
  | oob (i : Nat)
  /-- `Parts::At(i)` past the end: `std::out_of_range` -/
  | atThrow (i : Nat)
  /-- `->GetData()` / `dh->` on a null pointer -/
  | nullDeref (i : Nat)
  /-- `std::runtime_error` thrown by the views -/
  | thrown (e : Exc)
  /-- the loop does not terminate -/
  | diverge
  /-- `assert` fails (only with `-DENABLE_CASSERT=ON`) -/
  | assertFail
  deriving DecidableEq, Repr

inductive R (α : Type) where
  | ok (a : α)
  | err (f : Fault)
  deriving DecidableEq, Repr

def R.bind {α β} : R α → (α → R β) → R β
  | .ok a, f => f a
  | .err e, _ => .err e

instance : Monad R where
  pure := .ok
  bind := R.bind

@[simp] theorem R.bind_ok {α β} (a : α) (f : α → R β) : (R.ok a >>= f) = f a := rfl
@[simp] theorem R.bind_err {α β} (e : Fault) (f : α → R β) : (R.err e >>= f) = .err e := rfl
@[simp] theorem R.pure_eq {α} (a : α) : (pure a : R α) = .ok a := rfl
@[simp] theorem R.pure_bind {α β} (a : α) (f : α → R β) : ((pure a : R α) >>= f) = f a := rfl

/-- `r[i]` (unchecked, `chk = false`) or `parts.At(i)` (checked, `chk = true`). -/
def look (chk : Bool) (r : List Msg) (i : Nat) : R Msg :=
  match r[i]? with
  | some m => .ok m
  | none => .err (if chk then .atThrow i else .oob i)

/-- `get<DataHeader*>(m->GetData())`. -/
def Msg.dh? (i : Nat) : Msg → R (Option DH)
  | .null => .err (.nullDeref i)
  | .hdr (.dh d) _ => .ok (some d)
  | _ => .ok none

def Msg.sih (i : Nat) : Msg → R Bool
  | .null => .err (.nullDeref i)
  | .hdr .sih _ => .ok true
  | _ => .ok false

def Msg.dih (i : Nat) : Msg → R Bool
  | .null => .err (.nullDeref i)
  | .hdr .dih _ => .ok true
  | _ => .ok false

def Msg.dph : Msg → Bool
  | .hdr _ b => b
  | _ => false

/-! ## The spec -/

/-- Device / helpers / proxy: `sp > 0 && sp == si`. -/
def pNew (d : DH) : Bool := 0 < d.sp && d.sp == d.si

/-- Views: `sp > 1 && si == sp`. -/
def vNew (d : DH) : Bool := 1 < d.sp && d.si == d.sp

/-- `sp ? sp : 1` / `sp > 0 ? sp : 1`. -/
def nPairs (d : DH) : Nat := if d.sp = 0 then 1 else d.sp

theorem nPairs_pos (d : DH) : 0 < nPairs d := by unfold nPairs; split <;> omega

/-- Messages after a header in its part, as the views read the header. -/
def vWidth (d : DH) : Nat := if vNew d then d.sp else 1

structure Block where
  start : Nat
  len : Nat
  ctrl : Bool
  /-- the parts: (header index, number of payloads); payloads follow the header -/
  parts : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Old-style block at `i`: header `k` of the `nPairs d` pairs is at `i + 2k` and has
`sp = d.sp`, `si = k`. -/
def oldOk (r : List Msg) (i : Nat) (d : DH) : Bool :=
  (List.range (nPairs d)).all fun k =>
    match r[i + 2 * k]? with
    | some (.hdr (.dh e) _) => e.sp == d.sp && e.si == k
    | _ => false

/-- The block starting at message `i`, if a well-formed one does. -/
def specAt (r : List Msg) (i : Nat) : Option Block :=
  match r[i]? with
  | some (.hdr .sih _) | some (.hdr .dih _) =>
    if i + 2 ≤ r.length then some ⟨i, 2, true, [(i, 1)]⟩ else none
  | some (.hdr (.dh d) _) =>
    if pNew d then
      if i + 1 + d.sp ≤ r.length then some ⟨i, d.sp + 1, false, [(i, d.sp)]⟩ else none
    else if oldOk r i d ∧ i + 2 * nPairs d ≤ r.length then
      some ⟨i, 2 * nPairs d, false, (List.range (nPairs d)).map fun k => (i + 2 * k, 1)⟩
    else none
  | _ => none

def specFrom (r : List Msg) : Nat → Nat → Option (List Block)
  | 0, _ => none
  | f + 1, i =>
    if r.length ≤ i then some []
    else match specAt r i with
      | none => none
      | some b => (specFrom r f (i + b.len)).map (b :: ·)

/-- **The block decomposition** of a message list; `none` if it is not well formed. -/
def spec (r : List Msg) : Option (List Block) := specFrom r (r.length + 1) 0

/-- Parts of a decomposition: (header index, payloads). -/
def partsOf (bs : List Block) : List (Nat × Nat) := bs.flatMap (·.parts)

/-- `DataRefIndices` of every payload, in order. -/
def payloadsOf (bs : List Block) : List (Nat × Nat) :=
  (partsOf bs).flatMap fun p => (List.range p.2).map fun s => (p.1, p.1 + 1 + s)

/-- Well formed as a relayer span: blocks, no control messages. Payload positions may
hold anything (consumed payloads are null). -/
def WFspan (r : List Msg) : Prop := ∃ bs, spec r = some bs ∧ bs.all (!·.ctrl)

/-- Well formed on the wire (DPL channel): blocks, no null message, every header with
a DataProcessingHeader and a consistent payloadSize. -/
def WFwire (r : List Msg) : Prop :=
  (spec r).isSome ∧ (∀ m ∈ r, m ≠ .null) ∧
  ∀ (i : Nat) (d : DH) (dph : Bool), r[i]? = some (Msg.hdr (Kind.dh d) dph) → dph = true ∧ d.psOk = true

/-! ## Loops -/

inductive St (σ α : Type) where
  | cont (i : Nat) (s : σ)
  | done (a : α)

/-- `while (i < n) { step }` with `fuel` iterations; `diverge` when fuel runs out. -/
def loop {σ α} (n : Nat) (step : Nat → σ → R (St σ α)) (fin : σ → R α) :
    Nat → Nat → σ → R α
  | 0, _, _ => .err .diverge
  | f + 1, i, s =>
    if n ≤ i then fin s
    else match step i s with
      | .ok (.cont i' s') => loop n step fin f i' s'
      | .ok (.done a) => .ok a
      | .err e => .err e

/-- Segments `cs` tile `[i, n)`. -/
def Tiles {γ} (st ln : γ → Nat) (n : Nat) : Nat → List γ → Prop
  | i, [] => i = n
  | i, c :: cs => st c = i ∧ 0 < ln c ∧ Tiles st ln n (i + ln c) cs

theorem Tiles.le {γ} {st ln : γ → Nat} {n : Nat} :
    ∀ {i : Nat} {cs : List γ}, Tiles st ln n i cs → i ≤ n
  | i, [], h => by simp [Tiles] at h; omega
  | i, c :: cs, h => by
    have := Tiles.le h.2.2; omega

theorem Tiles.lt {γ} {st ln : γ → Nat} {n i : Nat} {c : γ} {cs : List γ}
    (h : Tiles st ln n i (c :: cs)) : i < n := by
  have := Tiles.le h.2.2; have := h.2.1; omega

/-- **Generic fold**: a loop whose step maps each segment start to the next segment
start computes the fold over the segments, given more fuel than segments. -/
theorem loop_tiles {γ σ α} (n : Nat) (step : Nat → σ → R (St σ α)) (fin : σ → R α)
    (st ln : γ → Nat) (g : γ → σ → σ) :
    ∀ (cs : List γ) (i : Nat) (s : σ) (f : Nat), Tiles st ln n i cs → cs.length < f →
      (∀ c ∈ cs, ∀ s, step (st c) s = .ok (.cont (st c + ln c) (g c s))) →
      loop n step fin f i s = fin (cs.foldl (fun s c => g c s) s)
  | [], i, s, f, ht, hf, _ => by
    match f with
    | 0 => simp at hf
    | f + 1 => simp [Tiles] at ht; subst ht; simp [loop]
  | c :: cs, i, s, f, ht, hf, hs => by
    match f with
    | 0 => simp at hf
    | f + 1 =>
      have hlt := ht.lt
      obtain ⟨h1, -, h3⟩ := ht
      subst h1
      simp only [loop, Nat.not_le.mpr hlt, ite_false]
      rw [hs c (by simp)]
      simp only [List.foldl_cons]
      exact loop_tiles n step fin st ln g cs _ _ f h3 (by simp at hf; omega)
        (fun c' hc' s' => hs c' (by simp [hc']) s')

/-- **Generic search**: the loop stops at the first segment whose step is `done`. -/
theorem loop_tiles_done {γ σ α} (n : Nat) (step : Nat → σ → R (St σ α)) (fin : σ → R α)
    (st ln : γ → Nat) (g : γ → σ → σ) :
    ∀ (pre : List γ) (c : γ) (post : List γ) (i : Nat) (s : σ) (f : Nat) (a : α),
      Tiles st ln n i (pre ++ c :: post) → pre.length < f →
      (∀ c ∈ pre, ∀ s, step (st c) s = .ok (.cont (st c + ln c) (g c s))) →
      step (st c) (pre.foldl (fun s c => g c s) s) = .ok (.done a) →
      loop n step fin f i s = .ok a
  | [], c, post, i, s, f, a, ht, hf, _, hd => by
    match f with
    | 0 => simp at hf
    | f + 1 =>
      have hlt := ht.lt
      obtain ⟨h1, -, -⟩ := ht
      subst h1
      simp only [loop, Nat.not_le.mpr hlt, ite_false]
      simp at hd; rw [hd]
  | p :: pre, c, post, i, s, f, a, ht, hf, hs, hd => by
    match f with
    | 0 => simp at hf
    | f + 1 =>
      have hlt := ht.lt
      obtain ⟨h1, -, h3⟩ := ht
      subst h1
      simp only [loop, Nat.not_le.mpr hlt, ite_false]
      rw [hs p (by simp)]
      exact loop_tiles_done n step fin st ln g pre c post _ _ f a h3 (by simp at hf; omega)
        (fun c' hc' s' => hs c' (by simp [hc']) s') (by simpa using hd)

/-- A loop whose every step moves forward terminates within `n - i + 1` iterations:
it never returns `diverge` for that fuel. -/
theorem loop_progress {σ α} (n : Nat) (step : Nat → σ → R (St σ α)) (fin : σ → R α)
    (hfin : ∀ s, fin s ≠ .err .diverge)
    (hstep : ∀ i s, i < n → step i s ≠ .err .diverge ∧ ∀ i' s', step i s = .ok (.cont i' s') → i < i') :
    ∀ (f i : Nat) (s : σ), 0 < f → n < f + i → loop n step fin f i s ≠ .err .diverge
  | 0, i, s, h0, _ => by simp at h0
  | f + 1, i, s, _, h => by
    simp only [loop]
    split
    · exact hfin s
    · rename_i hni
      have hlt : i < n := by omega
      obtain ⟨hne, hmono⟩ := hstep i s hlt
      split
      · rename_i i' s' he
        have := hmono i' s' he
        exact loop_progress n step fin hfin hstep f i' s' (by omega) (by omega)
      · simp
      · rename_i e he; rw [he] at hne; simpa using hne

/-- A loop whose step at `i` stays at `i` never terminates. -/
theorem loop_stuck {σ α} (n : Nat) (step : Nat → σ → R (St σ α)) (fin : σ → R α) (i : Nat)
    (hi : i < n) (g : σ → σ) (hstep : ∀ s, step i s = .ok (.cont i (g s))) :
    ∀ (f : Nat) (s : σ), loop n step fin f i s = .err .diverge
  | 0, _ => rfl
  | f + 1, s => by
    simp only [loop, Nat.not_le.mpr hi, ite_false, hstep]
    exact loop_stuck n step fin i hi g hstep f (g s)

/-! ## Facts about the spec -/

theorem specAt_start {r : List Msg} {i : Nat} {b : Block} (h : specAt r i = some b) :
    b.start = i ∧ 2 ≤ b.len ∧ i + b.len ≤ r.length := by
  unfold specAt at h
  split at h
  · split at h <;> simp at h; subst h; simp; omega
  · split at h <;> simp at h; subst h; simp; omega
  · split at h
    · split at h <;> simp at h; subst h; simp_all [pNew]; omega
    · split at h <;> simp at h; subst h
      rename_i hc; have := nPairs_pos ‹DH›; simp; omega
  · simp at h

theorem specFrom_tiles (r : List Msg) :
    ∀ (f i : Nat) (bs : List Block), i ≤ r.length → specFrom r f i = some bs →
      Tiles Block.start Block.len r.length i bs ∧ bs.length < f ∧ ∀ b ∈ bs, specAt r b.start = some b
  | 0, _, _, _, h => by simp [specFrom] at h
  | f + 1, i, bs, hi, h => by
    simp only [specFrom] at h
    split at h
    · simp at h; subst h; simp [Tiles]; omega
    · split at h
      · simp at h
      · rename_i b hb
        obtain ⟨h1, h2, h3⟩ := specAt_start hb
        cases hrest : specFrom r f (i + b.len) with
        | none => rw [hrest] at h; simp at h
        | some bs' =>
          rw [hrest] at h; simp at h; subst h
          obtain ⟨t, l, a⟩ := specFrom_tiles r f (i + b.len) bs' (by omega) hrest
          refine ⟨⟨h1, by omega, t⟩, by simp; omega, ?_⟩
          intro b' hb'
          simp at hb'
          rcases hb' with rfl | hb'
          · rw [h1]; exact hb
          · exact a b' hb'

theorem spec_tiles {r : List Msg} {bs : List Block} (h : spec r = some bs) :
    Tiles Block.start Block.len r.length 0 bs ∧ bs.length < r.length + 1 ∧
      ∀ b ∈ bs, specAt r b.start = some b :=
  specFrom_tiles r _ 0 bs (Nat.zero_le _) h

/-- What a block says about the message at its start. -/
theorem specAt_cases {r : List Msg} {i : Nat} {b : Block} (h : specAt r i = some b) :
    (∃ dph, (r[i]? = some (.hdr .sih dph) ∨ r[i]? = some (.hdr .dih dph)) ∧
        b = ⟨i, 2, true, [(i, 1)]⟩) ∨
    (∃ d dph, r[i]? = some (.hdr (.dh d) dph) ∧ pNew d = true ∧ i + 1 + d.sp ≤ r.length ∧
        b = ⟨i, d.sp + 1, false, [(i, d.sp)]⟩) ∨
    (∃ d dph, r[i]? = some (.hdr (.dh d) dph) ∧ pNew d = false ∧ oldOk r i d = true ∧
        i + 2 * nPairs d ≤ r.length ∧
        b = ⟨i, 2 * nPairs d, false, (List.range (nPairs d)).map fun k => (i + 2 * k, 1)⟩) := by
  unfold specAt at h
  split at h
  · rename_i dph he; split at h <;> simp at h
    exact Or.inl ⟨dph, Or.inl he, h.symm⟩
  · rename_i dph he; split at h <;> simp at h
    exact Or.inl ⟨dph, Or.inr he, h.symm⟩
  · rename_i d dph he
    split at h
    · rename_i hp; split at h <;> simp at h
      exact Or.inr (Or.inl ⟨d, dph, he, hp, by omega, h.symm⟩)
    · rename_i hp; split at h <;> simp at h
      rename_i hc
      exact Or.inr (Or.inr ⟨d, dph, he, by simpa using hp, hc.1, hc.2, h.symm⟩)
  · simp at h

/-- In a well-formed old-style block, `sp ≠ si` for the first header, and the views
read it as a pair too. -/
theorem old_not_vNew {d : DH} (h : pNew d = false) : vNew d = false := by
  simp [pNew, vNew] at *; omega

theorem pNew_vWidth {d : DH} (h : pNew d = true) : vWidth d = d.sp := by
  unfold vWidth vNew; simp [pNew] at h
  by_cases h1 : 1 < d.sp <;> simp [h1] <;> omega

theorem oldOk_hdr {r : List Msg} {i : Nat} {d : DH} (h : oldOk r i d = true) {k : Nat}
    (hk : k < nPairs d) : ∃ e dph, r[i + 2 * k]? = some (.hdr (.dh e) dph) ∧ e.sp = d.sp ∧ e.si = k := by
  unfold oldOk at h
  rw [List.all_eq_true] at h
  have := h k (List.mem_range.mpr hk)
  split at this
  · rename_i e dph he; simp at this; exact ⟨e, dph, he, this.1, this.2⟩
  · simp at this

theorem oldOk_si0 {r : List Msg} {i : Nat} {d : DH} (h : oldOk r i d = true)
    (hr : ∃ dph, r[i]? = some (.hdr (.dh d) dph)) : d.si = 0 := by
  obtain ⟨e, dph, he, -, hsi⟩ := oldOk_hdr h (k := 0) (nPairs_pos d)
  obtain ⟨dph', hd⟩ := hr
  simp at he; rw [hd] at he; simp at he; rw [he.1]; exact hsi

end DPL.Multipart
