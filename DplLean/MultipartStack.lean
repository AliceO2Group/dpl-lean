import DplLean.Multipart

/-!
# The header-stack walk (`o2::header::get<T>`, `BaseHeader::next`, `Stack`)

Source: DataFormats/Headers/include/Headers/DataHeader.h:408-493 and Stack.h:61-138 on
remote/dev 4d9629c314bc.

A header message is a buffer of `len` bytes; `hs off` is the BaseHeader at byte `off`
if its magic word is there (`BaseHeader::get`): its `headerSize`, `flagsNextHeader`,
and description. Reading a BaseHeader at `off` touches `[off, off + 32)`
(`sizeof(BaseHeader)`); `get<T>(buffer, len)` ignores `len` (DataHeader.h:408, :457).

* `getT` = `get<T*>`: first header, then `next()` (`this + headerSize` while the flag
  is set) until the description matches; a set flag with no header after it throws.
* `layout l` = the buffer `Stack(h1, ..., hn)` builds (`calculateSize` = the sum of the
  sizes, every header but the last with `flagsNextHeader`, Stack.h:105-138).

Theorems: `getT_stack` (on a `Stack` with every `headerSize ≥ 32` the walk finds the
first header with the description, or none, inside the buffer: no loop, no read past
the end), `stackSize_walk` (`headerStackSize` = the sum of the sizes). Findings:
`zero_size_loops` (`headerSize = 0` with the next flag set: `get<T>` for any T other
than the first header never returns, e.g. `get<SourceInfoHeader*>` on a DataHeader-first
stack, which `getInputTypes` calls first on every message, DataProcessingDevice.cxx:1948),
`big_size_oob` (a `headerSize` past the buffer reads past it).
-/

namespace DPL.Multipart.Stack

open DPL.Multipart

structure BH where
  size : Nat
  next : Bool
  desc : Nat
  deriving DecidableEq, Repr

/-- `sizeof(BaseHeader)` -/
def BHS : Nat := 32

/-- `get<T*>` from the header at `off` (already found): `fuel` iterations of the
`while ((current = current->next()))` loop. -/
def walkFrom (len : Nat) (hs : Nat → Option BH) (want : Nat) : Nat → Nat → R (Option Nat)
  | 0, _ => .err .diverge
  | f + 1, off =>
    match hs off with
    | none => .err (.thrown .inconsistentStack)
    | some h =>
      if h.desc = want then .ok (some off)
      else if !h.next then .ok none
      else
        let off' := off + h.size
        if len < off' + BHS then .err (.oob off')
        else match hs off' with
          | none => .err (.thrown .inconsistentStack)
          | some _ => walkFrom len hs want f off'

/-- `o2::header::get<T*>(buffer)`: `none` if the buffer does not start with a
BaseHeader. -/
def getT (len : Nat) (hs : Nat → Option BH) (want : Nat) (fuel : Nat) : R (Option Nat) :=
  if len < BHS then .err (.oob 0)
  else match hs 0 with
    | none => .ok none
    | some _ => walkFrom len hs want fuel 0

/-- The buffer `Stack(h1, ..., hn)` writes, headers `(size, desc)` from offset `o`. -/
def layout : List (Nat × Nat) → Nat → Nat → Option BH
  | [], _, _ => none
  | (sz, ds) :: rest, o, x => if x = o then some ⟨sz, !rest.isEmpty, ds⟩ else layout rest (o + sz) x

def stackSize (l : List (Nat × Nat)) : Nat := (l.map (·.1)).sum

/-- The offset of the first header with description `want`. -/
def findOff : List (Nat × Nat) → Nat → Nat → Option Nat
  | [], _, _ => none
  | (sz, ds) :: rest, o, want => if ds = want then some o else findOff rest (o + sz) want

theorem layout_below : ∀ (l : List (Nat × Nat)) (o x : Nat), x < o → layout l o x = none
  | [], _, _, _ => rfl
  | (sz, ds) :: rest, o, x, h => by
    simp only [layout]; rw [if_neg (by omega)]; exact layout_below rest _ _ (by omega)

theorem walkFrom_stack (want : Nat) : ∀ (l : List (Nat × Nat)) (o tot f : Nat) (hs : Nat → Option BH),
    l ≠ [] → (∀ p ∈ l, BHS ≤ p.1) → o + stackSize l ≤ tot → l.length ≤ f →
    (∀ x, o ≤ x → hs x = layout l o x) →
    walkFrom tot hs want f o = .ok (findOff l o want)
  | [], _, _, _, _, h, _, _, _, _ => absurd rfl h
  | (sz, ds) :: rest, o, tot, f, hs, _, hsz, hle, hf, hag => by
    match f with
    | 0 => simp at hf
    | f + 1 =>
      have h0 : hs o = some ⟨sz, !rest.isEmpty, ds⟩ := by rw [hag o (Nat.le_refl _)]; simp [layout]
      simp only [walkFrom, h0, findOff]
      by_cases hd : ds = want
      · simp [hd]
      · simp only [hd, ite_false]
        cases rest with
        | nil => simp [findOff]
        | cons q rest' =>
          have h1 := hsz (sz, ds) (by simp)
          have h2 := hsz q (by simp)
          simp only [BHS] at h1 h2
          simp only [stackSize, List.map_cons, List.sum_cons] at hle
          simp only [List.isEmpty_cons, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false]
          have hno : ¬ tot < o + sz + BHS := by simp only [BHS]; omega
          rw [if_neg hno]
          have hag' : ∀ x, o + sz ≤ x → hs x = layout (q :: rest') (o + sz) x := by
            intro x hx; rw [hag x (by omega)]; simp only [layout]; rw [if_neg (by omega)]
          have h3 : hs (o + sz) = some ⟨q.1, !rest'.isEmpty, q.2⟩ := by
            rw [hag' _ (Nat.le_refl _)]; simp [layout]
          simp only [h3]
          exact walkFrom_stack want (q :: rest') (o + sz) tot f hs (by simp)
            (fun p hp => hsz p (by simp [hp])) (by simp [stackSize]; omega) (by simp at hf; omega) hag'

/-- **get<T> on a `Stack`**: with every `headerSize ≥ sizeof(BaseHeader)` the walk visits
the headers in order, stops at the first with the description (or at the last), stays
inside the buffer and terminates within one step per header. -/
theorem getT_stack (l : List (Nat × Nat)) (want : Nat) (hne : l ≠ []) (hsz : ∀ p ∈ l, BHS ≤ p.1) :
    getT (stackSize l) (layout l 0) want l.length = .ok (findOff l 0 want) := by
  obtain ⟨sz, ds⟩ := l.head hne
  have hlen : BHS ≤ stackSize l := by
    cases l with
    | nil => exact absurd rfl hne
    | cons p l' => have := hsz p (by simp); simp [stackSize]; omega
  unfold getT
  rw [if_neg (by omega)]
  cases l with
  | nil => exact absurd rfl hne
  | cons p l' =>
    have : layout (p :: l') 0 0 = some ⟨p.1, !l'.isEmpty, p.2⟩ := by simp [layout]
    simp only [this]
    exact walkFrom_stack want (p :: l') 0 _ _ _ hne hsz (by simp) (Nat.le_refl _) (fun _ _ => rfl)

/-- `headerStackSize` (Stack.h:69-81): sum the sizes while the next flag is set. -/
def hssize (hs : Nat → Option BH) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | f + 1, off, acc =>
    match hs off with
    | none => acc
    | some h => if h.next then hssize hs f (off + h.size) (acc + h.size) else acc + h.size

theorem hssize_stack : ∀ (l : List (Nat × Nat)) (o acc f : Nat) (hs : Nat → Option BH),
    (∀ p ∈ l, 0 < p.1) → l.length ≤ f → (∀ x, o ≤ x → hs x = layout l o x) →
    hssize hs f o acc = acc + stackSize l
  | [], o, acc, f, hs, _, _, hag => by
    cases f with
    | zero => simp [hssize, stackSize]
    | succ f => simp [hssize, hag o (Nat.le_refl _), layout, stackSize]
  | (sz, ds) :: rest, o, acc, f, hs, hsz, hf, hag => by
    match f with
    | 0 => simp at hf
    | f + 1 =>
      have h0 : hs o = some ⟨sz, !rest.isEmpty, ds⟩ := by rw [hag o (Nat.le_refl _)]; simp [layout]
      simp only [hssize, h0]
      have h1 := hsz (sz, ds) (by simp)
      cases rest with
      | nil => simp [stackSize]
      | cons q rest' =>
        simp only [List.isEmpty_cons, Bool.not_false, ite_true]
        have hag' : ∀ x, o + sz ≤ x → hs x = layout (q :: rest') (o + sz) x := by
          intro x hx; rw [hag x (by omega)]; simp only [layout]; rw [if_neg (by simp at h1; omega)]
        rw [hssize_stack (q :: rest') (o + sz) (acc + sz) f hs (fun p hp => hsz p (by simp [hp]))
          (by simp at hf; omega) hag']
        simp [stackSize]; omega

/-- **`Stack` round trip**: `headerStackSize` of the buffer is `calculateSize`, the sum
of the header sizes. -/
theorem stackSize_walk (l : List (Nat × Nat)) (hsz : ∀ p ∈ l, 0 < p.1) :
    hssize (layout l 0) l.length 0 0 = stackSize l := by
  have := hssize_stack l 0 0 l.length (layout l 0) hsz (Nat.le_refl _) (fun _ _ => rfl)
  simpa using this

/-! ## Findings -/

/-- A DataHeader (description 1) with `headerSize = 0` and the next flag set, in a
96-byte message: `get<DataHeader*>` returns it at once, `get<T*>` for any other T
(SourceInfoHeader = 2) never returns. `getInputTypes` calls
`get<SourceInfoHeader*>` first on every message (DataProcessingDevice.cxx:1948), and
`count_parts` after `get<DataHeader*>` (DataModelViews.h:76). -/
def zeroHs : Nat → Option BH := fun x => if x = 0 then some ⟨0, true, 1⟩ else none

theorem zero_size_found : getT 96 zeroHs 1 1 = .ok (some 0) := by decide

theorem zero_size_walk : ∀ f, walkFrom 96 zeroHs 2 f 0 = .err .diverge := by
  intro f
  induction f with
  | zero => rfl
  | succ f ih => simp [walkFrom, zeroHs, BHS, ih]

theorem zero_size_loops (f : Nat) : getT 96 zeroHs 2 f = .err .diverge := by
  simp [getT, BHS, zeroHs, zero_size_walk]

/-- `headerSize` past the end of the message: `next()` reads the BaseHeader at
`this + headerSize`, outside the 96-byte buffer. -/
theorem big_size_oob : getT 96 (fun x => if x = 0 then some ⟨1000, true, 1⟩ else none) 2 5 =
    .err (.oob 1000) := by decide

end DPL.Multipart.Stack
