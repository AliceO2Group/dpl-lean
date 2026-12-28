/-!
# ControlServiceHelpers::parseControl without std::regex (O2 #16399)

`Framework/Core/src/ControlServiceHelpers.cxx`, before (`parseOld`) and after (`parseNew`)
7eec62e74199, and the metric name of `DataProcessor::doSend` before and after 167d8f78921e.

The old side is not transcribed by hand: `Re` is a small backtracking regex matcher with
the ECMAScript priorities (leftmost start, first alternative first, greedy star) and captures,
and `re1`..`re4` are the four expressions as data. `std::regex_search` tries every offset;
`^` holds at offset 0 only (no `multiline` flag).

* `parse_eq`: for every input, the two parsers agree on match / no match, command and argument.
* `metric_eq`: for every origin, description and version, the metric name is the same.
* `noCR_differs`, `noSpace_differs`: two plausible slips are told apart by the model.

Not modelled: the lifetime of the returned views and the cost of either side.
That `Re` is what `std::regex` does is an assumption; the two C++ bodies were also compared on
2001280 generated inputs with libc++ and with libstdc++ (g++-16), without a difference.
A character is only compared for equality and against `A`..`Z`, so `Char` stands for a byte.
-/

namespace DPL.Control

abbrev Str := List Char

/-! ## The regex side -/

inductive Re where
  | bol
  | cls (p : Char → Bool)
  | eps
  | seq (a b : Re)
  | alt (a b : Re)
  | star (p : Char → Bool)
  | grp (i : Nat) (a : Re)

/-- Captures 1 and 2 (`match[1].str()`, `match[2].str()`). -/
structure Caps where
  c1 : Str := []
  c2 : Str := []
  deriving DecidableEq, Repr

def Caps.set (c : Caps) (i : Nat) (v : Str) : Caps :=
  if i = 1 then { c with c1 := v } else { c with c2 := v }

/-- Greedy star of a character class: longest first, then give characters back. -/
def starM (p : Char → Bool) (k : Str → Option Caps) : Str → Option Caps
  | [] => k []
  | x :: s => if p x then (starM p k s).or (k (x :: s)) else k (x :: s)

/-- Match at the head of `s`, a suffix of a subject of length `n`, then continue with `k`. -/
def Re.m (n : Nat) : Re → Str → Caps → (Str → Caps → Option Caps) → Option Caps
  | .bol, s, c, k => if s.length = n then k s c else none
  | .cls p, s, c, k => match s with
    | [] => none
    | x :: s => if p x then k s c else none
  | .eps, s, c, k => k s c
  | .seq a b, s, c, k => a.m n s c fun s c => b.m n s c k
  | .alt a b, s, c, k => (a.m n s c k).or (b.m n s c k)
  | .star p, s, c, k => starM p (fun s => k s c) s
  | .grp i a, s, c, k => a.m n s c fun s' c' => k s' (c'.set i (s.take (s.length - s'.length)))

def searchFrom (n : Nat) (r : Re) : Str → Option Caps
  | [] => r.m n [] {} fun _ c => some c
  | x :: s => (r.m n (x :: s) {} fun _ c => some c).or (searchFrom n r s)

/-- `std::regex_search`. -/
def search (r : Re) (s : Str) : Option Caps := searchFrom s.length r s

def lit : Str → Re
  | [] => .eps
  | x :: w => .seq (.cls (· == x)) (lit w)

def upperOrSpace (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || c == ' '
/-- ECMAScript `.` on `char`. -/
def dot (c : Char) : Bool := !(c == '\n' || c == '\r')

/-- `^READY_TO_(QUIT)_(ME|ALL)` -/
def re1 : Re := .seq .bol (.seq (lit "READY_TO_".toList) (.seq (.grp 1 (lit "QUIT".toList))
  (.seq (lit "_".toList) (.grp 2 (.alt (lit "ME".toList) (lit "ALL".toList))))))
/-- `^(NOTIFY_STREAMING_STATE) (IDLE|STREAMING|EOS)` -/
def re2 : Re := .seq .bol (.seq (.grp 1 (lit "NOTIFY_STREAMING_STATE".toList)) (.seq (lit " ".toList)
  (.grp 2 (.alt (lit "IDLE".toList) (.alt (lit "STREAMING".toList) (lit "EOS".toList))))))
/-- `^(NOTIFY_DEVICE_STATE) ([A-Z ]*)` -/
def re3 : Re := .seq .bol (.seq (.grp 1 (lit "NOTIFY_DEVICE_STATE".toList)) (.seq (lit " ".toList)
  (.grp 2 (.star upperOrSpace))))
/-- `^(PUT) (.*)` -/
def re4 : Re := .seq .bol (.seq (.grp 1 (lit "PUT".toList)) (.seq (lit " ".toList)
  (.grp 2 (.star dot))))

/-! ## The two parsers -/

/-- `starts_with(w)` and `remove_prefix(w.size())`. -/
def strip : Str → Str → Option Str
  | [], s => some s
  | _ :: _, [] => none
  | x :: w, y :: s => if y == x then strip w s else none

/-- `s.substr(s.find(key) + strlen(key))`, or `none` for `npos`. Unchanged by the PR. -/
def after (key : Str) : Str → Option Str
  | [] => strip key []
  | x :: s => (strip key (x :: s)).or (after key s)

def key : Str := "CONTROL_ACTION: ".toList

def oldBody (sv : Str) : Option Caps :=
  (((search re1 sv).or (search re2 sv)).or (search re3 sv)).or (search re4 sv)

def parseOld (s : Str) : Option Caps := (after key s).bind oldBody

/-- The `oneOf` lambda. -/
def oneOf (sv : Str) : List Str → Option Str
  | [] => none
  | v :: vs => if (strip v sv).isSome then some v else oneOf sv vs

/-- The new body, with the two character sets as parameters (`dev`, `put`). A taken `if`
returns, matched or not. `substr(0, find_first_not_of(..))` is `takeWhile`, `npos` included. -/
def newBodyWith (dev put : Char → Bool) (sv : Str) : Option Caps :=
  match strip "READY_TO_QUIT_".toList sv with
  | some r => (oneOf r ["ME".toList, "ALL".toList]).map (⟨"QUIT".toList, ·⟩)
  | none =>
  match strip "NOTIFY_STREAMING_STATE ".toList sv with
  | some r => (oneOf r ["IDLE".toList, "STREAMING".toList, "EOS".toList]).map
      (⟨"NOTIFY_STREAMING_STATE".toList, ·⟩)
  | none =>
  match strip "NOTIFY_DEVICE_STATE ".toList sv with
  | some r => some ⟨"NOTIFY_DEVICE_STATE".toList, r.takeWhile dev⟩
  | none =>
  match strip "PUT ".toList sv with
  | some r => some ⟨"PUT".toList, r.takeWhile put⟩
  | none => none

def newBody : Str → Option Caps := newBodyWith upperOrSpace dot

def parseNew (s : Str) : Option Caps := (after key s).bind newBody

/-! ## Agreement -/

theorem strip_some {w s r : Str} : strip w s = some r ↔ s = w ++ r := by
  induction w generalizing s with
  | nil => simp [strip]
  | cons x w ih =>
    cases s with
    | nil => simp [strip]
    | cons y s =>
      by_cases h : y = x
      · simp [strip, h, ih]
      · simp [strip, h]

theorem strip_append (a b s : Str) : strip (a ++ b) s = (strip a s).bind (strip b) := by
  induction a generalizing s with
  | nil => simp [strip]
  | cons x a ih =>
    cases s with
    | nil => simp [strip]
    | cons y s => by_cases h : y = x <;> simp [strip, h, ih]

theorem m_lit (n : Nat) (w s : Str) (c : Caps) (k : Str → Caps → Option Caps) :
    (lit w).m n s c k = (strip w s).bind (k · c) := by
  induction w generalizing s with
  | nil => simp [lit, Re.m, strip]
  | cons x w ih =>
    cases s with
    | nil => simp [lit, Re.m, strip]
    | cons y s => by_cases h : y = x <;> simp [lit, Re.m, strip, h, ih]

/-- What a group around a literal captures is the literal. -/
theorem m_grp_lit (n i : Nat) (w s : Str) (c : Caps) (k : Str → Caps → Option Caps) :
    (Re.grp i (lit w)).m n s c k = (strip w s).bind (k · (c.set i w)) := by
  simp only [Re.m, m_lit]
  cases h : strip w s with
  | none => rfl
  | some r => rw [strip_some] at h; subst h; simp

/-- An anchored expression matches at offset 0 or not at all. -/
theorem search_bol (r : Re) (s : Str) :
    search (.seq .bol r) s = r.m s.length s {} fun _ c => some c := by
  have none_later : ∀ (t : Str) n, t.length < n → searchFrom n (.seq .bol r) t = none := by
    intro t
    induction t with
    | nil => intro n h; simp [searchFrom, Re.m]; omega
    | cons x t ih =>
      intro n h
      have h1 : ¬ (t.length + 1 = n) := by simp at h; omega
      have h2 : t.length < n := by simp at h; omega
      simp [searchFrom, Re.m, h1, ih n h2]
  cases s with
  | nil => simp [search, searchFrom, Re.m]
  | cons x s =>
    simp only [search, searchFrom]
    rw [none_later s _ (by simp)]
    simp [Re.m]

/-- When the continuation always succeeds, the greedy star keeps the longest run. -/
theorem starM_total (p : Char → Bool) (f : Str → Caps) (s : Str) :
    starM p (fun t => some (f t)) s = some (f (s.dropWhile p)) := by
  induction s with
  | nil => simp [starM]
  | cons x s ih => by_cases h : p x <;> simp [starM, h, ih]

theorem take_dropWhile (p : Char → Bool) (s : Str) :
    s.take (s.length - (s.dropWhile p).length) = s.takeWhile p := by
  have h : s.takeWhile p ++ s.dropWhile p = s := List.takeWhile_append_dropWhile
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have : s.length - (s.dropWhile p).length = (s.takeWhile p).length := by omega
  rw [this]
  calc s.take (s.takeWhile p).length
      = (s.takeWhile p ++ s.dropWhile p).take (s.takeWhile p).length := by rw [h]
    _ = s.takeWhile p := List.take_left

theorem m_grp_star (n i : Nat) (p : Char → Bool) (s : Str) (c : Caps) :
    (Re.grp i (.star p)).m n s c (fun _ c => some c) = some (c.set i (s.takeWhile p)) := by
  simp only [Re.m]
  rw [starM_total p (fun t => c.set i (s.take (s.length - t.length))) s, take_dropWhile]

theorem m_grp_alt (n i : Nat) (a b : Re) (s : Str) (c : Caps) (k : Str → Caps → Option Caps) :
    (Re.grp i (.alt a b)).m n s c k = ((Re.grp i a).m n s c k).or ((Re.grp i b).m n s c k) := rfl

theorem bind_const (v s : Str) (x : Caps) :
    (strip v s).bind (fun _ => some x) = if (strip v s).isSome then some x else none := by
  cases strip v s <;> rfl

theorem search_re1 (s : Str) : search re1 s = (strip "READY_TO_QUIT_".toList s).bind
    fun r => (oneOf r ["ME".toList, "ALL".toList]).map (⟨"QUIT".toList, ·⟩) := by
  have e : "READY_TO_QUIT_".toList = "READY_TO_".toList ++ ("QUIT".toList ++ "_".toList) := by decide
  rw [e, strip_append, re1, search_bol, Re.m, m_lit]
  cases strip "READY_TO_".toList s with
  | none => rfl
  | some s =>
  simp only [Option.bind_some]
  rw [strip_append, Re.m, m_grp_lit]
  cases strip "QUIT".toList s with
  | none => rfl
  | some s =>
  simp only [Option.bind_some]
  rw [Re.m, m_lit]
  cases strip "_".toList s with
  | none => rfl
  | some s =>
  simp only [Option.bind_some, m_grp_alt, m_grp_lit, bind_const, oneOf]
  cases strip "ME".toList s <;> cases strip "ALL".toList s <;> rfl

theorem search_re2 (s : Str) : search re2 s = (strip "NOTIFY_STREAMING_STATE ".toList s).bind
    fun r => (oneOf r ["IDLE".toList, "STREAMING".toList, "EOS".toList]).map
      (⟨"NOTIFY_STREAMING_STATE".toList, ·⟩) := by
  have e : "NOTIFY_STREAMING_STATE ".toList = "NOTIFY_STREAMING_STATE".toList ++ " ".toList := by
    decide
  rw [e, strip_append, re2, search_bol, Re.m, m_grp_lit]
  cases strip "NOTIFY_STREAMING_STATE".toList s with
  | none => rfl
  | some s =>
  simp only [Option.bind_some]
  rw [Re.m, m_lit]
  cases strip " ".toList s with
  | none => rfl
  | some s =>
  simp only [Option.bind_some, m_grp_alt, m_grp_lit, bind_const, oneOf]
  cases strip "IDLE".toList s <;> cases strip "STREAMING".toList s <;>
    cases strip "EOS".toList s <;> rfl

theorem search_star (w : Str) (p : Char → Bool) (s : Str) :
    search (.seq .bol (.seq (.grp 1 (lit w)) (.seq (lit " ".toList) (.grp 2 (.star p))))) s =
      (strip (w ++ " ".toList) s).bind fun r => some ⟨w, r.takeWhile p⟩ := by
  rw [strip_append, search_bol, Re.m, m_grp_lit]
  cases strip w s with
  | none => rfl
  | some s =>
  simp only [Option.bind_some]
  rw [Re.m, m_lit]
  cases strip " ".toList s with
  | none => rfl
  | some s => simp only [Option.bind_some, m_grp_star]; rfl

/-- The prefixes exclude each other: returning from a taken `if` loses nothing. -/
theorem excl {a b s r : Str} (hs : strip a s = some r)
    (h : ∀ t u : Str, a ++ t ≠ b ++ u) : strip b s = none := by
  cases hb : strip b s with
  | none => rfl
  | some u => exact absurd ((strip_some.1 hs).symm.trans (strip_some.1 hb)) (h r u)

theorem body_eq (sv : Str) : newBody sv = oldBody sv := by
  have h3 := search_star "NOTIFY_DEVICE_STATE".toList upperOrSpace sv
  have h4 := search_star "PUT".toList dot sv
  have e3 : "NOTIFY_DEVICE_STATE".toList ++ " ".toList = "NOTIFY_DEVICE_STATE ".toList := by decide
  have e4 : "PUT".toList ++ " ".toList = "PUT ".toList := by decide
  rw [e3] at h3; rw [e4] at h4
  unfold newBody newBodyWith oldBody
  rw [search_re1, search_re2, show search re3 sv = _ from h3, show search re4 sv = _ from h4]
  cases h1 : strip "READY_TO_QUIT_".toList sv with
  | some r =>
    rw [excl (b := "NOTIFY_STREAMING_STATE ".toList) h1 (by intro t u; simp),
      excl (b := "NOTIFY_DEVICE_STATE ".toList) h1 (by intro t u; simp),
      excl (b := "PUT ".toList) h1 (by intro t u; simp)]
    simp
  | none =>
  cases h2 : strip "NOTIFY_STREAMING_STATE ".toList sv with
  | some r =>
    rw [excl (b := "NOTIFY_DEVICE_STATE ".toList) h2 (by intro t u; simp),
      excl (b := "PUT ".toList) h2 (by intro t u; simp)]
    simp
  | none =>
  cases strip "NOTIFY_DEVICE_STATE ".toList sv with
  | some r => simp
  | none => cases strip "PUT ".toList sv <;> simp

/-- **#16399 does not change what is parsed**, for any input. -/
theorem parse_eq (s : Str) : parseNew s = parseOld s := by
  unfold parseNew parseOld
  congr 1
  exact funext body_eq

/-! ## The model tells wrong versions apart -/

/-- `find_first_of("\n")` instead of `"\r\n"`. -/
theorem noCR_differs : ∃ s, newBodyWith upperOrSpace (fun c => !(c == '\n')) s ≠ oldBody s :=
  ⟨"PUT a\rb".toList, by decide⟩

/-- `[A-Z]` without the space. -/
theorem noSpace_differs : ∃ s, newBodyWith (fun c => 'A' ≤ c && c ≤ 'Z') dot s ≠ oldBody s :=
  ⟨"NOTIFY_DEVICE_STATE RUNNING READY".toList, by decide⟩

/-! ## The metric name (`DataProcessor::doSend`) -/

def under (c : Char) : Char := if c = ' ' then '_' else c

/-- Origin and description replaced first, then formatted. -/
def metricOld (o d : Str) (v : Nat) : Str :=
  "table-bytes-".toList ++ o.map under ++ "-".toList ++ d.map under ++ "-".toList
    ++ Nat.toDigits 10 v ++ "-created".toList

/-- Formatted first, then every space of the result replaced. -/
def metricNew (o d : Str) (v : Nat) : Str :=
  ("table-bytes-".toList ++ o ++ "-".toList ++ d ++ "-".toList
    ++ Nat.toDigits 10 v ++ "-created".toList).map under

theorem digits_under (v : Nat) : (Nat.toDigits 10 v).map under = Nat.toDigits 10 v := by
  conv => rhs; rw [← List.map_id (Nat.toDigits 10 v)]
  apply List.map_congr_left
  intro c hc
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have : c ≠ ' ' := by rintro rfl; revert hd; decide
  simp [under, this]

theorem metric_eq (o d : Str) (v : Nat) : metricNew o d v = metricOld o d v := by
  simp only [metricNew, metricOld, List.map_append, digits_under]
  rfl

end DPL.Control
