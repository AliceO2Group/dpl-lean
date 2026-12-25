import DplLean.Basic

/-!
# The condition-object cache with several streams (O2 eeecd3a51338, 3d4214a1d9a9)

ktf's multithreading stack, as grafted on remote/dev 6d5fac0a9646 (tip 8c3946c6e9a1, not on
`dev`; cited at 8c3946c6e9a1), lets the process callbacks of one data processor run on several
streams at once (3cccb061e95f, cbd14cdfeb4f). Two of its commits make the CCDB object cache
(`ObjectCache`) safe for that:

* 3d4214a1d9a9 "guard the object cache against concurrent lookups": `InputRecord::get` of a
  CCDB object (InputRecord.h:419-464) and the metadata lookup (InputRecord.h:516-537) take
  `cache.mutex` (a `std::recursive_mutex`, ObjectCache.h:68-69) around the whole lookup,
  the `CCDBDeserialised` callback (the task's `finaliseCCDB`) included;
* eeecd3a51338 "keep a replaced condition object until no dispatch can use it": a replaced
  object is no longer deleted at once but *retired* (ObjectCache.h:84-142): `retire` stamps
  it with the current epoch and increments it, `use()` (held by every dispatch from after
  picking to its end, DataProcessingDevice.cxx:2755) records the epoch the dispatch started
  in, `collect` destroys what was retired before the oldest running dispatch started, and
  `reuse(id)` hands a retired object back (re-stamped) to a dispatch of an older timeslice
  which still has its payload (InputRecord.h:451-453).

The key of an object is its payload address (`ObjectCache::Id::fromRef`, ObjectCache.h:32-35).

## The model

`S` streams, condition paths `p`, timeslices `t`. The payload of path `p` in timeslice `t` has
address `addr t p` and content `val t p` (the object valid for `t`). Each stream belongs to a
data processor `dp i` (several only in a device running several data processors,
51eaeadccbbb). A stream is `idle`, has `picked` a timeslice (`getReadyToProcess`, before
`use()`), or `run`s it since epoch `st`, holding the objects it got. Objects are numbered in
allocation order and record what they were deserialised from. Every move is one critical
section of `cache.mutex` (all accesses to the cache are under it at 3d4214a1d9a9 and later:
InputRecord.h:432, 517, ObjectCache.h:100, 103, 113, 122; `collect` is only called under it):

* `pick i t`, `use i` (`use()`: the start epoch is the current one, nothing collected);
* `get i p`: the lookup of InputRecord.h:431-463 with `a = addr t p`: no entry: deserialise,
  call back, insert (435-442); same id: hit (445-449); otherwise, if no retired object has
  id `a`, `retire` the entry's object (stamp, increment, `collect`), deserialise, call back
  and replace the entry (456-463);
* `reuse i p r`: the entry's id differs and the retired `r` has id `a` (`reuse`, 451-453,
  ObjectCache.h:120-130): `r` is re-stamped with the current epoch, which is incremented.
  O2 takes the first match in the vector; the model any match (and moves the re-stamped
  record to the end), which only adds runs;
* `fail i p` (only with `throws`): the replacement branch with the deserialisation or the
  callback throwing after the `retire` (InputRecord.h:456-459): the entry is left as it was;
* `finish i`: the dispatch ends: `use()`'s deleter removes its start and `collect`s
  (ObjectCache.h:98-109).

`collect` destroys (appends to `freed`) every retired object stamped before `oldest`, the
smallest start epoch of a running dispatch, or the current epoch if none runs
(ObjectCache.h:132-142).

## Results

Without `throws`:

* **no use-after-free** (`no_uaf`): an object a running dispatch got is never destroyed
  while it runs; no object is destroyed twice (`freed_nodup`), and every object is cached,
  retired or destroyed (`no_leak`). The argument is the epoch order: what a dispatch got is
  either the entry (retired later, stamped with an epoch at least its start) or re-stamped
  by `reuse`; `collect` destroys only what was stamped before the oldest start (`Inv.held`).
* **consistency** (`consistent`): every object a dispatch of timeslice `t` got for path `p`
  is the one deserialised from a payload of path `p` with content `val t p`, also when other
  streams replace the entry in between, provided an address identifies a payload: `AddrOK`
  (`addr t p = addr t' p' → p = p' ∧ val t p = val t' p'`). Without it, the cache hands out
  the wrong object: `ce_aba_path` (dev's behaviour too: an address reused by the same path
  hits the stale entry, one stream) and `ce_aba_cross` (new with `reuse`: a retired object of
  another path, of another type, is handed back for an address reused after its payload went,
  while an unrelated long dispatch keeps the record).
* **memory** (`retired_bound`, `retired_empty`): the retired objects are at most
  `epoch - oldest`, the number of `retire`s and `reuse`s since the oldest running dispatch
  started, and none when nothing runs. This is *not* bounded by the number of streams:
  `ce_unbounded` (2 streams, 4 retired objects kept by one long dispatch while the other
  stream goes through 4 payloads; `ce_unbounded_then_freed`: all go when it ends);
  `unbounded n` gives `n` for any `n`.
* **lock granularity** (`ce_unguarded`): before 3d4214a1d9a9 (`get` as two sections, look up
  then insert) two streams missing on the same path both deserialise and call back, and the
  second object is never cached nor freed (a leak; the map race itself is UB in C++). With the
  guard every object is announced exactly once, to the processor which deserialised it
  (`announced`), and every object is cached, retired or destroyed (`no_leak`).

Findings (O2 unchanged; counterexamples here, details in the leanmt report):

* `ce_throw_double_free`: with `throws`, the throw after `retire` leaves the entry pointing to
  the retired object, which `collect` destroys; the next replacement retires it again: a
  double delete (`ce_throw_double_free`), and a use-after-free on a hit (`ce_throw_uaf`).
  Present on `dev` too (InputRecord.h:450 at 6d5fac0a9646: `delete` before the
  deserialisation), not introduced by the stack.
* `ce_shared_member`: in a device running several data processors the `ObjectCache` is the
  device's (`object-cache` is `ServiceKind::Serial`, CommonServices.cxx:1393-1403, not in
  `isDataProcessorService`'s list, DataProcessingDevice.cxx:172-180), but the callback is the
  member's (`callbacks` is in the list): a member gets an object whose `finaliseCCDB` only
  the other member saw.

## Not modelled

The metadata maps (`getMetadata`, retired with id 0 by the same `retire`, so covered by the
same epoch argument, never reused); what a task keeps across dispatches through members set in
`finaliseCCDB` (an application concern: with several streams such a member is shared); the
per-stream copies' caches (929c76f9c5c2: one cache per copy, same mutex, each a cache of
this model with the copy's streams).
-/

namespace DPL.CC
open DPL

/-- Streams, payload addresses and contents, the data processor of each stream, and whether
the deserialisation or the callback may throw after the `retire`. -/
structure CCfg where
  S : Nat
  addr : Nat → Nat → Nat
  val : Nat → Nat → Nat
  dp : Nat → Nat
  throws : Bool

/-- An allocated object: what it was deserialised from, and the data processor whose
callback announced it. -/
structure Obj where
  path : Nat
  addr : Nat
  val : Nat
  dp : Nat
deriving DecidableEq, Repr, Inhabited

/-- A retired object (`ObjectCache::Retired`): its id, the object, the epoch. -/
structure Ret where
  id : Nat
  obj : Nat
  ep : Nat
deriving DecidableEq, Repr, Inhabited

inductive Disp
  | idle
  | picked (t : Nat)
  /-- Running timeslice `t` since epoch `st`, holding `(path, object)`s. -/
  | run (t st : Nat) (held : List (Nat × Nat))
deriving DecidableEq, Repr

structure CSt where
  objs : List Obj
  entry : Nat → Option (Nat × Nat)
  retired : List Ret
  epoch : Nat
  disp : Nat → Disp
  freed : List Nat
  /-- The `CCDBDeserialised` callbacks: `(data processor, object)`. -/
  calls : List (Nat × Nat)

def CSt.init : CSt := ⟨[], fun _ => none, [], 0, fun _ => .idle, [], []⟩

variable (cf : CCfg)

def lmin (a : Nat) : List Nat → Nat
  | [] => a
  | x :: xs => lmin (min a x) xs

def stOf : Disp → Option Nat
  | .run _ st _ => some st
  | _ => none

def starts (s : CSt) : List Nat := (List.range cf.S).filterMap (fun i => stOf (s.disp i))

/-- The smallest start epoch of a running dispatch, or the epoch (`collect`). -/
def oldest (s : CSt) : Nat := lmin s.epoch (starts cf s)

def collect (s : CSt) : CSt :=
  { s with retired := s.retired.filter (fun r => decide (oldest cf s ≤ r.ep)),
           freed := s.freed ++ (s.retired.filter (fun r => decide (r.ep < oldest cf s))).map Ret.obj }

/-- Deserialise path `p` for stream `i` running `t`, announce it, make it the entry. -/
def alloc (s : CSt) (i p t st : Nat) (h : List (Nat × Nat)) : CSt :=
  { s with objs := s.objs ++ [⟨p, cf.addr t p, cf.val t p, cf.dp i⟩],
           entry := upd s.entry p (some (cf.addr t p, s.objs.length)),
           calls := s.calls ++ [(cf.dp i, s.objs.length)],
           disp := upd s.disp i (.run t st (h ++ [(p, s.objs.length)])) }

/-- `retire` of the entry `(a', o')`: stamp, increment, collect. -/
def retire (s : CSt) (a' o' : Nat) : CSt :=
  collect cf { s with retired := s.retired ++ [⟨a', o', s.epoch⟩], epoch := s.epoch + 1 }

inductive CMove
  | pick (i t : Nat)
  | use (i : Nat)
  | get (i p : Nat)
  | reuse (i p : Nat) (r : Ret)
  | fail (i p : Nat)
  | finish (i : Nat)
deriving DecidableEq, Repr

def exec : CMove → CSt → Option CSt
  | .pick i t, s => if i < cf.S ∧ s.disp i = .idle then some { s with disp := upd s.disp i (.picked t) } else none
  | .use i, s =>
    match s.disp i with
    | .picked t => some { s with disp := upd s.disp i (.run t s.epoch []) }
    | _ => none
  | .get i p, s =>
    match s.disp i with
    | .run t st h =>
      match s.entry p with
      | none => some (alloc cf s i p t st h)
      | some (a', o') =>
        if a' = cf.addr t p then some { s with disp := upd s.disp i (.run t st (h ++ [(p, o')])) }
        else if s.retired.any (fun r => r.id == cf.addr t p) then none
        else some (alloc cf (retire cf s a' o') i p t st h)
    | _ => none
  | .reuse i p r, s =>
    match s.disp i with
    | .run t st h =>
      match s.entry p with
      | none => none
      | some (a', _) =>
        if a' ≠ cf.addr t p ∧ r ∈ s.retired ∧ r.id = cf.addr t p then
          some { s with retired := s.retired.erase r ++ [{ r with ep := s.epoch }], epoch := s.epoch + 1,
                        disp := upd s.disp i (.run t st (h ++ [(p, r.obj)])) }
        else none
    | _ => none
  | .fail i p, s =>
    match s.disp i with
    | .run t _ _ =>
      match s.entry p with
      | none => none
      | some (a', o') =>
        if cf.throws ∧ a' ≠ cf.addr t p ∧ s.retired.all (fun r => r.id != cf.addr t p) then
          some (retire cf s a' o')
        else none
    | _ => none
  | .finish i, s =>
    match s.disp i with
    | .run _ _ _ => some (collect cf { s with disp := upd s.disp i .idle })
    | _ => none

inductive Reach : CSt → Prop
  | init : Reach CSt.init
  | step {s s' : CSt} (m : CMove) : Reach s → exec cf m s = some s' → Reach s'

def runMoves : List CMove → CSt → Option CSt
  | [], s => some s
  | m :: ms, s => (exec cf m s).bind (runMoves ms)

theorem reach_of_runMoves : ∀ {ms : List CMove} {s s' : CSt}, Reach cf s → runMoves cf ms s = some s' → Reach cf s'
  | [], s, s', h, he => by simp [runMoves] at he; exact he ▸ h
  | m :: ms, s, s', h, he => by
    simp only [runMoves, Option.bind_eq_some_iff] at he
    obtain ⟨s1, h1, h2⟩ := he
    exact reach_of_runMoves (.step m h h1) h2

/-! ## Counterexamples and scenarios (kernel-checked runs) -/

/-- Objects held by running dispatches: `(stream, timeslice, path, object)`. -/
def heldL (s : CSt) : List (Nat × Nat × Nat × Nat) :=
  (List.range cf.S).flatMap (fun i => match s.disp i with
    | .run t _ h => h.map (fun q => (i, t, q.1, q.2))
    | _ => [])

/-- Some running dispatch holds a destroyed object. -/
def uafB (s : CSt) : Bool := (heldL cf s).any (fun x => s.freed.contains x.2.2.2)

/-- Some running dispatch holds an object of another path or content than its timeslice's. -/
def wrongB (s : CSt) : Bool :=
  (heldL cf s).any (fun x => let o := s.objs.getD x.2.2.2 default
    o.path != x.2.2.1 || o.val != cf.val x.2.1 x.2.2.1)

/-- Some running dispatch holds an object never announced to its data processor. -/
def unannouncedB (s : CSt) : Bool :=
  (heldL cf s).any (fun x => !s.calls.contains (cf.dp x.1, x.2.2.2))

/-- One path, a new payload each timeslice, two streams. -/
def cfGrow : CCfg := ⟨2, fun t _ => 100 + t, fun t _ => t, fun _ => 0, false⟩

/-- Stream 0 runs timeslice 0 (and got its object) while stream 1 goes through 1 … 4. -/
def growMoves : List CMove :=
  [.pick 0 0, .use 0, .get 0 0] ++
    ([1, 2, 3, 4].flatMap fun t => [.pick 1 t, .use 1, .get 1 0, .finish 1])

/-- 4 retired objects kept with 2 streams: the bound is not the number of streams. -/
theorem ce_unbounded :
    (runMoves cfGrow growMoves CSt.init).map (fun s => (s.retired.length, s.freed.length)) = some (4, 0) := by
  decide

/-- Once the long dispatch ends, all of them go. -/
theorem ce_unbounded_then_freed :
    (runMoves cfGrow (growMoves ++ [.finish 0]) CSt.init).map
      (fun s => (s.retired.length, s.freed.length)) = some (0, 4) := by
  decide

/-- Two paths; path 1's payload of timeslice 3 reuses the address 10 of path 0's payload of
timeslice 1, which is gone by then (only the retired record is left). -/
def cfCross : CCfg :=
  ⟨2, fun t p => if p = 0 then (if t = 1 then 10 else 11) else (if t = 3 then 10 else 20),
    fun t p => 10 * p + t, fun _ => 0, false⟩

def crossMoves (long : Bool) : List CMove :=
  (if long then [.pick 0 0, .use 0] else []) ++
  [.pick 1 1, .use 1, .get 1 0, .get 1 1, .finish 1,
   .pick 1 2, .use 1, .get 1 0, .finish 1,
   .pick 1 3, .use 1, .reuse 1 1 ⟨10, 0, 0⟩]

/-- With a long dispatch on stream 0 the retired object of path 0 is handed out for path 1. -/
theorem ce_aba_cross :
    (runMoves cfCross (crossMoves true) CSt.init).map (wrongB cfCross) = some true := by
  decide

/-- Without it the record is gone by timeslice 3: no `reuse`, and the `get` is right. -/
theorem aba_cross_needs_overlap :
    runMoves cfCross (crossMoves false) CSt.init = none ∧
    (runMoves cfCross ((crossMoves false).dropLast ++ [.get 1 1]) CSt.init).map (wrongB cfCross) = some false := by
  decide

/-- One path whose payload of timeslice 2 reuses the address of timeslice 1's: dev's own
behaviour, one stream. -/
def cfPath : CCfg := ⟨1, fun _ _ => 10, fun t _ => t, fun _ => 0, false⟩

theorem ce_aba_path :
    (runMoves cfPath [.pick 0 1, .use 0, .get 0 0, .finish 0, .pick 0 2, .use 0, .get 0 0] CSt.init).map
      (wrongB cfPath) = some true := by
  decide

/-- One stream; the replacement of timeslice 1 throws. -/
def cfThrow : CCfg := ⟨1, fun t _ => if t = 1 ∨ t = 2 then 11 else 10, fun t _ => t, fun _ => 0, true⟩

/-- The next replacement retires the destroyed object again: destroyed twice. -/
theorem ce_throw_double_free :
    (runMoves cfThrow [.pick 0 0, .use 0, .get 0 0, .finish 0,
        .pick 0 1, .use 0, .fail 0 0, .finish 0,
        .pick 0 2, .use 0, .get 0 0, .finish 0] CSt.init).map (fun s => s.freed) = some [0, 0] := by
  decide

/-- A dispatch whose payload is still the old one hits the destroyed entry. -/
theorem ce_throw_uaf :
    (runMoves cfThrow [.pick 0 0, .use 0, .get 0 0, .finish 0,
        .pick 0 1, .use 0, .fail 0 0, .finish 0,
        .pick 0 3, .use 0, .get 0 0] CSt.init).map (uafB cfThrow) = some true := by
  decide

/-- Two data processors of one device, one stream each, the same condition. -/
def cfShared : CCfg := ⟨2, fun _ _ => 10, fun _ _ => 0, fun i => i, false⟩

theorem ce_shared_member :
    (runMoves cfShared [.pick 0 0, .use 0, .get 0 0, .pick 1 1, .use 1, .get 1 0] CSt.init).map
      (unannouncedB cfShared) = some true := by
  decide

/-! ## Before 3d4214a1d9a9: lookup and insertion in two sections -/

/-- The unguarded `get` of a path with no entry yet: a stream looks up (`look`), and later
deserialises, calls back and `emplace`s (`ins`), which keeps an existing entry. -/
structure USt where
  objs : List Obj
  entry : Nat → Option (Nat × Nat)
  calls : List (Nat × Nat)
  miss : Nat → Option (Nat × Nat)

inductive UMove
  | look (i p t : Nat)
  | ins (i : Nat)

def uexec : UMove → USt → Option USt
  | .look i p t, s =>
    match s.entry p with
    | none => some { s with miss := upd s.miss i (some (p, t)) }
    | some _ => none
  | .ins i, s =>
    match s.miss i with
    | none => none
    | some (p, t) =>
      some { objs := s.objs ++ [⟨p, cf.addr t p, cf.val t p, cf.dp i⟩],
             calls := s.calls ++ [(cf.dp i, s.objs.length)],
             entry := match s.entry p with
               | none => upd s.entry p (some (cf.addr t p, s.objs.length))
               | some _ => s.entry,
             miss := upd s.miss i none }

def urun : List UMove → USt → Option USt
  | [], s => some s
  | m :: ms, s => (uexec cf m s).bind (urun ms)

def USt.init : USt := ⟨[], fun _ => none, [], fun _ => none⟩

/-- Two streams miss on the same payload: two deserialisations, two callbacks, and the
second object is in no entry (never freed). -/
theorem ce_unguarded :
    (urun cfShared [.look 0 0 0, .look 1 0 1, .ins 0, .ins 1] USt.init).map
      (fun s => (s.calls, s.entry 0)) = some ([(0, 0), (1, 1)], some (10, 0)) := by
  decide

/-! ## Helpers -/

theorem lmin_le_init : ∀ (a : Nat) (l : List Nat), lmin a l ≤ a
  | a, [] => Nat.le_refl a
  | a, x :: xs => Nat.le_trans (lmin_le_init (min a x) xs) (Nat.min_le_left a x)

theorem lmin_le_mem : ∀ (a : Nat) (l : List Nat) {x : Nat}, x ∈ l → lmin a l ≤ x
  | _, [], _, h => absurd h (List.not_mem_nil)
  | a, y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (lmin_le_init _ ys) (Nat.min_le_right a x)
    · exact lmin_le_mem _ ys h

theorem le_lmin : ∀ {b : Nat} (a : Nat) (l : List Nat), b ≤ a → (∀ x ∈ l, b ≤ x) → b ≤ lmin a l
  | _, _, [], h, _ => h
  | _, a, y :: ys, h, hl => le_lmin (min a y) ys (Nat.le_min.2 ⟨h, hl y (List.mem_cons_self ..)⟩)
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem lmin_cases : ∀ (a : Nat) (l : List Nat), lmin a l = a ∨ lmin a l ∈ l
  | a, [] => Or.inl rfl
  | a, y :: ys => by
    rcases lmin_cases (min a y) ys with h | h
    · rw [show lmin a (y :: ys) = lmin (min a y) ys from rfl, h]
      by_cases hay : a ≤ y
      · exact Or.inl (Nat.min_eq_left hay)
      · exact Or.inr (by rw [Nat.min_eq_right (by omega)]; exact List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mem_starts {s : CSt} {x : Nat} :
    x ∈ starts cf s ↔ ∃ i < cf.S, ∃ t h, s.disp i = .run t x h := by
  unfold starts
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, he⟩
    refine ⟨i, hi, ?_⟩
    revert he; cases s.disp i <;> simp [stOf]
  · rintro ⟨i, hi, t, h, he⟩
    exact ⟨i, hi, by simp [he, stOf]⟩

theorem starts_congr {s s' : CSt} (h : ∀ j, stOf (s'.disp j) = stOf (s.disp j)) :
    starts cf s' = starts cf s := by
  unfold starts; congr 1; funext j; exact h j

theorem oldest_congr {s s' : CSt} (h : ∀ j, stOf (s'.disp j) = stOf (s.disp j)) (he : s'.epoch = s.epoch) :
    oldest cf s' = oldest cf s := by
  unfold oldest; rw [starts_congr cf h, he]

theorem upd_cases {α : Type} {f : Nat → α} {i j : Nat} {v x : α}
    (e : upd f i v j = x) : (j = i ∧ v = x) ∨ (j ≠ i ∧ f j = x) := by
  by_cases hj : j = i
  · subst hj; simp at e; exact Or.inl ⟨rfl, e⟩
  · rw [upd_ne _ _ hj] at e; exact Or.inr ⟨hj, e⟩

theorem run_upd {d : Nat → Disp} {i j : Nat} {v : Disp} {t st : Nat} {h : List (Nat × Nat)}
    (e : upd d i v j = .run t st h) : (j = i ∧ v = .run t st h) ∨ (j ≠ i ∧ d j = .run t st h) := by
  by_cases hj : j = i
  · subst hj; simp at e; exact Or.inl ⟨rfl, e⟩
  · rw [upd_ne _ _ hj] at e; exact Or.inr ⟨hj, e⟩


theorem nodup_len_le : ∀ (b a : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, a ≤ x ∧ x < b) → l.length ≤ b - a
  | 0, _, l, _, h => by
    cases l with
    | nil => simp
    | cons x _ => have := h x (List.mem_cons_self ..); omega
  | b + 1, a, l, hn, h => by
    by_cases hb : b ∈ l
    · have h1 := nodup_len_le b a (l.erase b) (hn.erase b) (fun x hx => by
        have hx' := (List.Nodup.mem_erase_iff hn).1 hx
        have := h x hx'.2; omega)
      have h2 := List.length_erase_of_mem hb
      have := h b hb
      omega
    · have h1 := nodup_len_le b a l hn (fun x hx => by
        have := h x hx
        have : x ≠ b := fun e => hb (e ▸ hx)
        omega)
      omega

theorem getD_app_lt {α : Type} (l l' : List α) (d : α) {n : Nat} (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_len {α : Type} (l : List α) (x d : α) : (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]
theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, h, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with ha1 | ha1 <;> rcases List.mem_cons.mp hb with hb1 | hb1
    · exact ha1.trans hb1.symm
    · subst ha1; exact absurd (e ▸ List.mem_map_of_mem hb1) h.1
    · subst hb1; exact absurd (e.symm ▸ List.mem_map_of_mem ha1) h.1
    · exact nodup_map_inj h.2 ha1 hb1 e
theorem nodup_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 (List.mem_map_of_mem hx), nodup_of_map h.2⟩

/-- The object a dispatch can use: cached in an entry, or retired. -/
def Cached (s : CSt) (o : Nat) : Prop := ∃ p a, s.entry p = some (a, o)
def RetO (s : CSt) (o : Nat) : Prop := ∃ r ∈ s.retired, r.obj = o

theorem mem_collect_retired {s : CSt} {r : Ret} :
    r ∈ (collect cf s).retired ↔ r ∈ s.retired ∧ oldest cf s ≤ r.ep := by
  simp [collect]

theorem mem_collect_freed {s : CSt} {o : Nat} :
    o ∈ (collect cf s).freed ↔ o ∈ s.freed ∨ ∃ r ∈ s.retired, r.ep < oldest cf s ∧ r.obj = o := by
  simp [collect, and_assoc]

theorem oldest_le_epoch (s : CSt) : oldest cf s ≤ s.epoch := lmin_le_init _ _

/-! ## The invariant -/

structure Inv (s : CSt) : Prop where
  idle_out : ∀ i, cf.S ≤ i → s.disp i = .idle
  st_le : ∀ i t st h, s.disp i = .run t st h → st ≤ s.epoch
  ep_lt : ∀ r ∈ s.retired, r.ep < s.epoch
  ep_nodup : (s.retired.map Ret.ep).Nodup
  ep_ge : ∀ r ∈ s.retired, oldest cf s ≤ r.ep
  empty : starts cf s = [] → s.retired = []
  held : ∀ i t st h, s.disp i = .run t st h → ∀ q ∈ h,
    Cached s q.2 ∨ ∃ r ∈ s.retired, r.obj = q.2 ∧ st ≤ r.ep
  freed_ok : ∀ o ∈ s.freed, ¬ Cached s o ∧ ¬ RetO s o
  ent_inj : ∀ p1 p2 a1 a2 o, s.entry p1 = some (a1, o) → s.entry p2 = some (a2, o) → p1 = p2
  ent_ret : ∀ p a o, s.entry p = some (a, o) → ¬ RetO s o
  obj_nodup : (s.retired.map Ret.obj).Nodup
  freed_nodup : s.freed.Nodup
  ent_lt : ∀ p a o, s.entry p = some (a, o) → o < s.objs.length
  ret_lt : ∀ r ∈ s.retired, r.obj < s.objs.length
  freed_lt : ∀ o ∈ s.freed, o < s.objs.length
  no_leak : ∀ o < s.objs.length, Cached s o ∨ RetO s o ∨ o ∈ s.freed
  ent_obj : ∀ p a o, s.entry p = some (a, o) → (s.objs.getD o default).addr = a
  ret_obj : ∀ r ∈ s.retired, (s.objs.getD r.obj default).addr = r.id
  src : ∀ o < s.objs.length, ∃ t, cf.addr t (s.objs.getD o default).path = (s.objs.getD o default).addr ∧
    cf.val t (s.objs.getD o default).path = (s.objs.getD o default).val
  held_addr : ∀ i t st h, s.disp i = .run t st h → ∀ q ∈ h, q.2 < s.objs.length ∧
    (s.objs.getD q.2 default).addr = cf.addr t q.1
  calls : s.calls = (List.range s.objs.length).map (fun o => ((s.objs.getD o default).dp, o))

theorem inv_init : Inv cf CSt.init where
  idle_out _ _ := rfl
  st_le _ _ _ _ h := by simp [CSt.init] at h
  ep_lt _ h := by simp [CSt.init] at h
  ep_nodup := by simp [CSt.init]
  ep_ge _ h := by simp [CSt.init] at h
  empty _ := rfl
  held _ _ _ _ h := by simp [CSt.init] at h
  freed_ok _ h := by simp [CSt.init] at h
  ent_inj _ _ _ _ _ h := by simp [CSt.init] at h
  ent_ret _ _ _ h := by simp [CSt.init] at h
  obj_nodup := by simp [CSt.init]
  freed_nodup := by simp [CSt.init]
  ent_lt _ _ _ h := by simp [CSt.init] at h
  ret_lt _ h := by simp [CSt.init] at h
  freed_lt _ h := by simp [CSt.init] at h
  no_leak _ h := by simp [CSt.init] at h
  ent_obj _ _ _ h := by simp [CSt.init] at h
  ret_obj _ h := by simp [CSt.init] at h
  src _ h := by simp [CSt.init] at h
  held_addr _ _ _ _ h := by simp [CSt.init] at h
  calls := by simp [CSt.init]

/-! ## Preservation -/

section Pres
variable {cf}

theorem Inv.run_lt {s : CSt} (hi : Inv cf s) {i t st : Nat} {h : List (Nat × Nat)}
    (e : s.disp i = .run t st h) : i < cf.S := by
  by_cases hS : cf.S ≤ i
  · rw [hi.idle_out i hS] at e; cases e
  · omega

theorem Inv.oldest_le_st {s : CSt} (hi : Inv cf s) {i t st : Nat} {h : List (Nat × Nat)}
    (e : s.disp i = .run t st h) : oldest cf s ≤ st :=
  lmin_le_mem _ _ ((mem_starts cf).2 ⟨i, hi.run_lt e, t, h, e⟩)

/-- Only the disp of a stream changes, keeping its start (or keeping it not running). -/
theorem inv_disp {s : CSt} (hi : Inv cf s) (i : Nat) (v : Disp) (hst : stOf v = stOf (s.disp i))
    (hout : cf.S ≤ i → v = .idle)
    (hheld : ∀ t st h, v = .run t st h → (∃ h0, s.disp i = .run t st h0 ∧ ∀ q ∈ h, q ∈ h0 ∨
      ((Cached s q.2 ∨ ∃ r ∈ s.retired, r.obj = q.2 ∧ st ≤ r.ep) ∧ q.2 < s.objs.length ∧
        (s.objs.getD q.2 default).addr = cf.addr t q.1))) :
    Inv cf { s with disp := upd s.disp i v } := by
  have hsj : ∀ j, stOf ((upd s.disp i v) j) = stOf (s.disp j) := by
    intro j; by_cases hj : j = i
    · subst hj; simpa using hst
    · rw [upd_ne _ _ hj]
  have hold : oldest cf { s with disp := upd s.disp i v } = oldest cf s := oldest_congr cf hsj rfl
  have hstarts : starts cf { s with disp := upd s.disp i v } = starts cf s := starts_congr cf hsj
  have hrun : ∀ j t st h, upd s.disp i v j = .run t st h → ∃ h0, s.disp j = .run t st h0 ∧ ∀ q ∈ h, q ∈ h0 ∨
      ((Cached s q.2 ∨ ∃ r ∈ s.retired, r.obj = q.2 ∧ st ≤ r.ep) ∧ q.2 < s.objs.length ∧
        (s.objs.getD q.2 default).addr = cf.addr t q.1) := by
    intro j t st h e
    rcases run_upd e with ⟨rfl, ev⟩ | ⟨_, ev⟩
    · exact hheld t st h ev
    · exact ⟨h, ev, fun q hq => Or.inl hq⟩
  refine
    { idle_out := fun j hj => ?_
      st_le := fun j t st h e => ?_
      ep_lt := hi.ep_lt
      ep_nodup := hi.ep_nodup
      ep_ge := by rw [hold]; exact hi.ep_ge
      empty := by rw [hstarts]; exact hi.empty
      held := fun j t st h e q hq => ?_
      freed_ok := hi.freed_ok
      ent_inj := hi.ent_inj
      ent_ret := hi.ent_ret
      obj_nodup := hi.obj_nodup
      freed_nodup := hi.freed_nodup
      ent_lt := hi.ent_lt
      ret_lt := hi.ret_lt
      freed_lt := hi.freed_lt
      no_leak := hi.no_leak
      ent_obj := hi.ent_obj
      ret_obj := hi.ret_obj
      src := hi.src
      held_addr := fun j t st h e q hq => ?_
      calls := hi.calls }
  · by_cases hji : j = i
    · subst hji; simp [hout hj]
    · simp only; rw [upd_ne _ _ hji]; exact hi.idle_out j hj
  · obtain ⟨h0, e0, _⟩ := hrun j t st h e; exact hi.st_le j t st h0 e0
  · obtain ⟨h0, e0, hs⟩ := hrun j t st h e
    rcases hs q hq with hq | hq
    · exact hi.held j t st h0 e0 q hq
    · exact hq.1
  · obtain ⟨h0, e0, hs⟩ := hrun j t st h e
    rcases hs q hq with hq | hq
    · exact hi.held_addr j t st h0 e0 q hq
    · exact hq.2

theorem inv_pick {s s' : CSt} (hi : Inv cf s) {i t : Nat} (h : exec cf (.pick i t) s = some s') : Inv cf s' := by
  simp only [exec] at h
  split at h
  · rename_i hc; cases h
    exact inv_disp hi i _ (by simp [stOf, hc.2]) (fun _ => absurd hc.1 (by omega)) (by simp)
  · cases h

theorem inv_use {s s' : CSt} (hi : Inv cf s) {i : Nat} (h : exec cf (.use i) s = some s') : Inv cf s' := by
  simp only [exec] at h
  split at h
  · rename_i t ht
    cases h
    have hiS : i < cf.S := by
      by_cases hS : cf.S ≤ i
      · rw [hi.idle_out i hS] at ht; cases ht
      · omega
    have hsub : ∀ x ∈ starts cf s, x ∈ starts cf { s with disp := upd s.disp i (.run t s.epoch []) } := by
      intro x hx
      obtain ⟨j, hj, t', h', e⟩ := (mem_starts cf).1 hx
      have hji : j ≠ i := by intro hji; subst hji; rw [ht] at e; cases e
      exact (mem_starts cf).2 ⟨j, hj, t', h', by simp only; rw [upd_ne _ _ hji]; exact e⟩
    have hold : oldest cf { s with disp := upd s.disp i (.run t s.epoch []) } ≤ oldest cf s := by
      rcases lmin_cases s.epoch (starts cf s) with h1 | h1
      · unfold oldest; rw [h1]; exact lmin_le_init _ _
      · exact lmin_le_mem _ _ (hsub _ h1)
    have hrun : ∀ j t' st h', upd s.disp i (.run t s.epoch []) j = .run t' st h' →
        (j = i ∧ st = s.epoch ∧ h' = []) ∨ s.disp j = .run t' st h' := by
      intro j t' st h' e
      rcases run_upd e with ⟨rfl, ev⟩ | ⟨_, ev⟩
      · cases ev; exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ev
    refine
      { idle_out := fun j hj => ?_
        st_le := fun j t' st h' e => ?_
        ep_lt := hi.ep_lt
        ep_nodup := hi.ep_nodup
        ep_ge := fun r hr => Nat.le_trans hold (hi.ep_ge r hr)
        empty := fun he => ?_
        held := fun j t' st h' e q hq => ?_
        freed_ok := hi.freed_ok
        ent_inj := hi.ent_inj
        ent_ret := hi.ent_ret
        obj_nodup := hi.obj_nodup
        freed_nodup := hi.freed_nodup
        ent_lt := hi.ent_lt
        ret_lt := hi.ret_lt
        freed_lt := hi.freed_lt
        no_leak := hi.no_leak
        ent_obj := hi.ent_obj
        ret_obj := hi.ret_obj
        src := hi.src
        held_addr := fun j t' st h' e q hq => ?_
        calls := hi.calls }
    · have hji : j ≠ i := by omega
      simp only; rw [upd_ne _ _ hji]; exact hi.idle_out j hj
    · rcases hrun j t' st h' e with ⟨_, rfl, _⟩ | e0
      · exact Nat.le_refl _
      · exact hi.st_le j t' st h' e0
    · have : s.epoch ∈ starts cf { s with disp := upd s.disp i (.run t s.epoch []) } :=
        (mem_starts cf).2 ⟨i, hiS, t, [], by simp⟩
      rw [he] at this; cases this
    · rcases hrun j t' st h' e with ⟨_, _, rfl⟩ | e0
      · cases hq
      · exact hi.held j t' st h' e0 q hq
    · rcases hrun j t' st h' e with ⟨_, _, rfl⟩ | e0
      · cases hq
      · exact hi.held_addr j t' st h' e0 q hq
  · cases h

theorem inv_finish {s s' : CSt} (hi : Inv cf s) {i : Nat} (h : exec cf (.finish i) s = some s') : Inv cf s' := by
  simp only [exec] at h
  split at h
  · rename_i t0 st0 h0 ht
    cases h
    -- the state before collecting
    let s1 : CSt := { s with disp := upd s.disp i .idle }
    have hrun : ∀ j t st h', s1.disp j = .run t st h' → s.disp j = .run t st h' := by
      intro j t st h' e
      rcases run_upd e with ⟨_, ev⟩ | ⟨_, ev⟩
      · cases ev
      · exact ev
    have hO1 : ∀ j t st h', s1.disp j = .run t st h' → oldest cf s1 ≤ st := fun j t st h' e =>
      lmin_le_mem _ _ ((mem_starts cf).2 ⟨j, hi.run_lt (hrun j t st h' e), t, h', e⟩)
    have hcr := fun r => mem_collect_retired cf (s := s1) (r := r)
    have hcf := fun o => mem_collect_freed cf (s := s1) (o := o)
    have hcached : ∀ o, Cached (collect cf s1) o ↔ Cached s o := fun _ => Iff.rfl
    have hretO : ∀ o, RetO (collect cf s1) o → RetO s o := by
      rintro o ⟨r, hr, rfl⟩; exact ⟨r, ((hcr r).1 hr).1, rfl⟩
    refine
      { idle_out := fun j hj => ?_
        st_le := fun j t st h' e => hi.st_le j t st h' (hrun j t st h' e)
        ep_lt := fun r hr => hi.ep_lt r ((hcr r).1 hr).1
        ep_nodup := ?_
        ep_ge := fun r hr => ((hcr r).1 hr).2
        empty := fun he => ?_
        held := fun j t st h' e q hq => ?_
        freed_ok := fun o ho => ?_
        ent_inj := hi.ent_inj
        ent_ret := fun p a o e hr => hi.ent_ret p a o e (hretO o hr)
        obj_nodup := ?_
        freed_nodup := ?_
        ent_lt := hi.ent_lt
        ret_lt := fun r hr => hi.ret_lt r ((hcr r).1 hr).1
        freed_lt := fun o ho => by
          rcases (hcf o).1 ho with ho | ⟨r, hr, _, rfl⟩
          · exact hi.freed_lt o ho
          · exact hi.ret_lt r hr
        no_leak := fun o ho => ?_
        ent_obj := hi.ent_obj
        ret_obj := fun r hr => hi.ret_obj r ((hcr r).1 hr).1
        src := hi.src
        held_addr := fun j t st h' e q hq => hi.held_addr j t st h' (hrun j t st h' e) q hq
        calls := hi.calls }
    · by_cases hji : j = i
      · subst hji; simp [collect]
      · simp only [collect]; rw [upd_ne _ _ hji]; exact hi.idle_out j hj
    · exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hi.ep_nodup
    · -- nothing runs: everything was stamped before the epoch
      have h1 : oldest cf s1 = s.epoch := by
        unfold oldest; have : starts cf s1 = [] := he; rw [this]; rfl
      cases hl : (collect cf s1).retired with
      | nil => rfl
      | cons r rs =>
        have hr : r ∈ (collect cf s1).retired := by rw [hl]; exact List.mem_cons_self ..
        have := (hcr r).1 hr
        have := hi.ep_lt r this.1
        omega
    · rcases hi.held j t st h' (hrun j t st h' e) q hq with hc | ⟨r, hr, ho, hle⟩
      · exact Or.inl hc
      · exact Or.inr ⟨r, (hcr r).2 ⟨hr, Nat.le_trans (hO1 j t st h' e) hle⟩, ho, hle⟩
    · rcases (hcf o).1 ho with ho | ⟨r, hr, hlt, rfl⟩
      · exact ⟨fun hc => (hi.freed_ok o ho).1 ((hcached o).1 hc), fun h' => (hi.freed_ok o ho).2 (hretO o h')⟩
      · refine ⟨fun ⟨p, a, e⟩ => hi.ent_ret p a _ e ⟨r, hr, rfl⟩, ?_⟩
        rintro ⟨r2, hr2, he⟩
        have h2 := (hcr r2).1 hr2
        have := nodup_map_inj hi.obj_nodup hr h2.1 he.symm
        subst this; omega
    · exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hi.obj_nodup
    · simp only [collect]
      refine List.nodup_append.2 ⟨hi.freed_nodup,
        List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hi.obj_nodup, ?_⟩
      intro a ha b hb hab
      subst hab
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
      exact (hi.freed_ok _ ha).2 ⟨r, (List.mem_filter.1 hr).1, rfl⟩
    · rcases hi.no_leak o ho with h1 | ⟨r, hr, rfl⟩ | h1
      · exact Or.inl h1
      · by_cases hle : oldest cf s1 ≤ r.ep
        · exact Or.inr (Or.inl ⟨r, (hcr r).2 ⟨hr, hle⟩, rfl⟩)
        · exact Or.inr (Or.inr ((hcf _).2 (Or.inr ⟨r, hr, by omega, rfl⟩)))
      · exact Or.inr (Or.inr ((hcf o).2 (Or.inl h1)))
  · cases h

theorem inv_alloc {s : CSt} (hi : Inv cf s) {i p t st : Nat} {h : List (Nat × Nat)}
    (e : s.disp i = .run t st h) (hp : s.entry p = none) : Inv cf (alloc cf s i p t st h) := by
  have hiS := hi.run_lt e
  have hsj : ∀ j, stOf ((upd s.disp i (.run t st (h ++ [(p, s.objs.length)]))) j) = stOf (s.disp j) := by
    intro j; by_cases hj : j = i
    · subst hj; simp [e, stOf]
    · rw [upd_ne _ _ hj]
  have hold : oldest cf (alloc cf s i p t st h) = oldest cf s := oldest_congr cf hsj rfl
  have hstarts : starts cf (alloc cf s i p t st h) = starts cf s := starts_congr cf hsj
  have hlen : (alloc cf s i p t st h).objs.length = s.objs.length + 1 := by simp [alloc]
  have hget : ∀ o, o < s.objs.length → (alloc cf s i p t st h).objs.getD o default = s.objs.getD o default :=
    fun o ho => getD_app_lt _ _ _ ho
  have hnew : (alloc cf s i p t st h).objs.getD s.objs.length default = ⟨p, cf.addr t p, cf.val t p, cf.dp i⟩ :=
    getD_app_len _ _ _
  have hent : ∀ p' a o, (alloc cf s i p t st h).entry p' = some (a, o) →
      (p' = p ∧ a = cf.addr t p ∧ o = s.objs.length) ∨ (p' ≠ p ∧ s.entry p' = some (a, o)) := by
    intro p' a o e'
    rcases upd_cases e' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h2; exact Or.inl ⟨h1, rfl, rfl⟩
    · exact Or.inr ⟨h1, h2⟩
  have hentOld : ∀ p' a o, s.entry p' = some (a, o) → (alloc cf s i p t st h).entry p' = some (a, o) := by
    intro p' a o e'
    have : p' ≠ p := by intro hp'; subst hp'; rw [hp] at e'; cases e'
    simp only [alloc]; rw [upd_ne _ _ this]; exact e'
  have hcachedOld : ∀ o, Cached s o → Cached (alloc cf s i p t st h) o := by
    rintro o ⟨p', a, e'⟩; exact ⟨p', a, hentOld p' a o e'⟩
  have hrun : ∀ j t' st' h', (alloc cf s i p t st h).disp j = .run t' st' h' →
      (j = i ∧ t' = t ∧ st' = st ∧ h' = h ++ [(p, s.objs.length)]) ∨ (j ≠ i ∧ s.disp j = .run t' st' h') := by
    intro j t' st' h' e'
    rcases run_upd e' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h2; exact Or.inl ⟨h1, rfl, rfl, rfl⟩
    · exact Or.inr ⟨h1, h2⟩
  refine
    { idle_out := fun j hj => ?_
      st_le := fun j t' st' h' e' => ?_
      ep_lt := hi.ep_lt
      ep_nodup := hi.ep_nodup
      ep_ge := by rw [hold]; exact hi.ep_ge
      empty := by rw [hstarts]; exact hi.empty
      held := fun j t' st' h' e' q hq => ?_
      freed_ok := fun o ho => ?_
      ent_inj := fun p1 p2 a1 a2 o e1 e2 => ?_
      ent_ret := fun p' a o e' => ?_
      obj_nodup := hi.obj_nodup
      freed_nodup := hi.freed_nodup
      ent_lt := fun p' a o e' => ?_
      ret_lt := fun r hr => by rw [hlen]; exact Nat.lt_succ_of_lt (hi.ret_lt r hr)
      freed_lt := fun o ho => by rw [hlen]; exact Nat.lt_succ_of_lt (hi.freed_lt o ho)
      no_leak := fun o ho => ?_
      ent_obj := fun p' a o e' => ?_
      ret_obj := fun r hr => by rw [hget _ (hi.ret_lt r hr)]; exact hi.ret_obj r hr
      src := fun o ho => ?_
      held_addr := fun j t' st' h' e' q hq => ?_
      calls := ?_ }
  · have hji : j ≠ i := by omega
    simp only [alloc]; rw [upd_ne _ _ hji]; exact hi.idle_out j hj
  · rcases hrun j t' st' h' e' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, e0⟩
    · exact hi.st_le j t' st' h e
    · exact hi.st_le j t' st' h' e0
  · rcases hrun j t' st' h' e' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, e0⟩
    · rcases List.mem_append.1 hq with hq | hq
      · rcases hi.held j t' st' h e q hq with hc | ⟨r, hr, h1, h2⟩
        · exact Or.inl (hcachedOld _ hc)
        · exact Or.inr ⟨r, hr, h1, h2⟩
      · simp at hq; subst hq; exact Or.inl ⟨p, cf.addr t' p, by simp [alloc]⟩
    · rcases hi.held j t' st' h' e0 q hq with hc | ⟨r, hr, h1, h2⟩
      · exact Or.inl (hcachedOld _ hc)
      · exact Or.inr ⟨r, hr, h1, h2⟩
  · have hlt := hi.freed_ok o ho
    refine ⟨fun ⟨p', a, e'⟩ => ?_, hlt.2⟩
    rcases hent p' a o e' with ⟨_, _, rfl⟩ | ⟨_, e0⟩
    · exact absurd (hi.freed_lt _ ho) (Nat.lt_irrefl _)
    · exact hlt.1 ⟨p', a, e0⟩
  · rcases hent p1 a1 o e1 with ⟨h1, _, rfl⟩ | ⟨h1, e1'⟩ <;>
      rcases hent p2 a2 _ e2 with ⟨h2, _, h3⟩ | ⟨h2, e2'⟩
    · exact h1.trans h2.symm
    · exact absurd (hi.ent_lt _ _ _ e2') (by omega)
    · exact absurd (hi.ent_lt _ _ _ e1') (by omega)
    · exact hi.ent_inj p1 p2 a1 a2 o e1' e2'
  · rcases hent p' a o e' with ⟨_, _, rfl⟩ | ⟨_, e0⟩
    · rintro ⟨r, hr, he⟩; have := hi.ret_lt r hr; omega
    · exact hi.ent_ret p' a o e0
  · rw [hlen]
    rcases hent p' a o e' with ⟨_, _, rfl⟩ | ⟨_, e0⟩
    · omega
    · exact Nat.lt_succ_of_lt (hi.ent_lt _ _ _ e0)
  · rw [hlen] at ho
    by_cases hol : o = s.objs.length
    · subst hol; exact Or.inl ⟨p, cf.addr t p, by simp [alloc]⟩
    · rcases hi.no_leak o (by omega) with h1 | h1 | h1
      · exact Or.inl (hcachedOld _ h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
  · rcases hent p' a o e' with ⟨_, rfl, rfl⟩ | ⟨_, e0⟩
    · rw [hnew]
    · rw [hget _ (hi.ent_lt _ _ _ e0)]; exact hi.ent_obj _ _ _ e0
  · rw [hlen] at ho
    by_cases hol : o = s.objs.length
    · subst hol; rw [hnew]; exact ⟨t, rfl, rfl⟩
    · rw [hget _ (by omega)]; exact hi.src o (by omega)
  · rw [hlen]
    rcases hrun j t' st' h' e' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, e0⟩
    · rcases List.mem_append.1 hq with hq | hq
      · have := hi.held_addr j t' st' h e q hq
        exact ⟨Nat.lt_succ_of_lt this.1, by rw [hget _ this.1]; exact this.2⟩
      · simp at hq; subst hq; exact ⟨Nat.lt_succ_self _, by rw [hnew]⟩
    · have := hi.held_addr j t' st' h' e0 q hq
      exact ⟨Nat.lt_succ_of_lt this.1, by rw [hget _ this.1]; exact this.2⟩
  · simp only [alloc]
    rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, hi.calls]
    congr 1
    · exact List.map_congr_left (fun o ho => by rw [getD_app_lt _ _ _ (List.mem_range.1 ho)])
    · simp

/-- `retire` of the entry of `p`, with the entry unlinked (it is replaced right after). -/
def retireU (cf : CCfg) (s : CSt) (p a' o' : Nat) : CSt :=
  collect cf { s with retired := s.retired ++ [⟨a', o', s.epoch⟩], epoch := s.epoch + 1,
                      entry := upd s.entry p none }

theorem alloc_retire (cf : CCfg) {s : CSt} {i p t st a' o' : Nat} {h : List (Nat × Nat)} :
    alloc cf (retire cf s a' o') i p t st h = alloc cf (retireU cf s p a' o') i p t st h := by
  simp only [alloc, retire, retireU, collect, oldest, starts]
  congr 1
  funext j
  by_cases hj : j = p <;> simp [upd, hj]

theorem inv_retireU {s : CSt} (hi : Inv cf s) {i t st p a' o' : Nat} {h : List (Nat × Nat)}
    (e : s.disp i = .run t st h) (hp : s.entry p = some (a', o')) : Inv cf (retireU cf s p a' o') := by
  let s1 : CSt := { s with retired := s.retired ++ [⟨a', o', s.epoch⟩], epoch := s.epoch + 1,
                           entry := upd s.entry p none }
  have hO1 : ∀ j t' st' h', s.disp j = .run t' st' h' → oldest cf s1 ≤ st' := fun j t' st' h' e' =>
    lmin_le_mem _ _ ((mem_starts cf).2 ⟨j, hi.run_lt e', t', h', e'⟩)
  have hOE : oldest cf s1 ≤ s.epoch := Nat.le_trans (hO1 i t st h e) (hi.st_le i t st h e)
  have hcr : ∀ r, r ∈ (retireU cf s p a' o').retired ↔
      (r ∈ s.retired ∨ r = ⟨a', o', s.epoch⟩) ∧ oldest cf s1 ≤ r.ep := by
    intro r; simp [retireU, collect, s1]; exact or_and_right.symm
  have hcf : ∀ o, o ∈ (retireU cf s p a' o').freed ↔
      o ∈ s.freed ∨ ∃ r ∈ s.retired, r.ep < oldest cf s1 ∧ r.obj = o := by
    intro o
    simp only [retireU, collect, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (h1 | ⟨r, ⟨h1 | h1, h2⟩, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨r, h1, h2, h3⟩
      · simp at h1; subst h1; exact absurd h2 (by simp only [s1] at hOE ⊢; omega)
    · rintro (h1 | ⟨r, h1, h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨r, ⟨Or.inl h1, h2⟩, h3⟩
  have hent : ∀ p'' a o, (retireU cf s p a' o').entry p'' = some (a, o) → p'' ≠ p ∧ s.entry p'' = some (a, o) := by
    intro p'' a o e'
    rcases upd_cases e' with ⟨_, h2⟩ | ⟨h1, h2⟩
    · cases h2
    · exact ⟨h1, h2⟩
  have hentNe : ∀ p'' a o, s.entry p'' = some (a, o) → p'' ≠ p → (retireU cf s p a' o').entry p'' = some (a, o) := by
    intro p'' a o e' hne; simp only [retireU, collect]; rw [upd_ne _ _ hne]; exact e'
  have hnewIn : (⟨a', o', s.epoch⟩ : Ret) ∈ (retireU cf s p a' o').retired := (hcr _).2 ⟨Or.inr rfl, hOE⟩
  have hdisp : (retireU cf s p a' o').disp = s.disp := rfl
  have hobjs : (retireU cf s p a' o').objs = s.objs := rfl
  have hold : oldest cf (retireU cf s p a' o') = oldest cf s1 := rfl
  have ho'nr : ¬ RetO s o' := hi.ent_ret p a' o' hp
  refine
    { idle_out := hi.idle_out
      st_le := fun j t' st' h' e' => Nat.le_succ_of_le (hi.st_le j t' st' h' e')
      ep_lt := fun r hr => ?_
      ep_nodup := ?_
      ep_ge := fun r hr => by rw [hold]; exact ((hcr r).1 hr).2
      empty := fun he => ?_
      held := fun j t' st' h' e' q hq => ?_
      freed_ok := fun o ho => ?_
      ent_inj := fun p1 p2 a1 a2 o e1 e2 => hi.ent_inj p1 p2 a1 a2 o (hent _ _ _ e1).2 (hent _ _ _ e2).2
      ent_ret := fun p'' a o e' => ?_
      obj_nodup := ?_
      freed_nodup := ?_
      ent_lt := fun p'' a o e' => hi.ent_lt _ _ _ (hent _ _ _ e').2
      ret_lt := fun r hr => ?_
      freed_lt := fun o ho => ?_
      no_leak := fun o ho => ?_
      ent_obj := fun p'' a o e' => hi.ent_obj _ _ _ (hent _ _ _ e').2
      ret_obj := fun r hr => ?_
      src := hi.src
      held_addr := hi.held_addr
      calls := hi.calls }
  · rcases ((hcr r).1 hr).1 with h1 | rfl
    · exact Nat.lt_succ_of_lt (hi.ep_lt r h1)
    · exact Nat.lt_succ_self _
  · simp only [retireU, collect]
    refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
    rw [List.map_append]
    refine List.nodup_append.2 ⟨hi.ep_nodup, by simp, ?_⟩
    intro x hx y hy hxy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    simp at hy; have := hi.ep_lt r hr; omega
  · have : st ∈ starts cf (retireU cf s p a' o') := (mem_starts cf).2 ⟨i, hi.run_lt e, t, h, e⟩
    rw [he] at this; cases this
  · rcases hi.held j t' st' h' e' q hq with ⟨p'', a, e''⟩ | ⟨r, hr, h1, h2⟩
    · by_cases hpp : p'' = p
      · subst hpp; rw [hp] at e''; cases e''
        exact Or.inr ⟨_, hnewIn, rfl, hi.st_le j t' st' h' e'⟩
      · exact Or.inl ⟨p'', a, hentNe _ _ _ e'' hpp⟩
    · exact Or.inr ⟨r, (hcr r).2 ⟨Or.inl hr, Nat.le_trans (hO1 j t' st' h' e') h2⟩, h1, h2⟩
  · rcases (hcf o).1 ho with ho | ⟨r, hr, hlt, rfl⟩
    · refine ⟨fun ⟨p'', a, e'⟩ => (hi.freed_ok o ho).1 ⟨p'', a, (hent _ _ _ e').2⟩, ?_⟩
      rintro ⟨r, hr, rfl⟩
      rcases ((hcr r).1 hr).1 with h1 | rfl
      · exact (hi.freed_ok _ ho).2 ⟨r, h1, rfl⟩
      · exact (hi.freed_ok _ ho).1 ⟨p, a', hp⟩
    · refine ⟨fun ⟨p'', a, e'⟩ => hi.ent_ret p'' a _ (hent _ _ _ e').2 ⟨r, hr, rfl⟩, ?_⟩
      rintro ⟨r2, hr2, he⟩
      have h2 := (hcr r2).1 hr2
      rcases h2.1 with h3 | rfl
      · have := nodup_map_inj hi.obj_nodup hr h3 he.symm
        subst this; omega
      · exact ho'nr ⟨r, hr, he.symm⟩
  · obtain ⟨_, e0⟩ := hent _ _ _ e'
    rintro ⟨r, hr, rfl⟩
    rcases ((hcr r).1 hr).1 with h1 | rfl
    · exact hi.ent_ret _ _ _ e0 ⟨r, h1, rfl⟩
    · have := hi.ent_inj _ _ _ _ _ e0 hp; exact (hent _ _ _ e').1 this
  · simp only [retireU, collect]
    refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
    rw [List.map_append]
    refine List.nodup_append.2 ⟨hi.obj_nodup, by simp, ?_⟩
    intro x hx y hy hxy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    simp at hy; subst hy; exact ho'nr ⟨r, hr, hxy⟩
  · simp only [retireU, collect]
    refine List.nodup_append.2 ⟨hi.freed_nodup, ?_, ?_⟩
    · refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
      rw [List.map_append]
      refine List.nodup_append.2 ⟨hi.obj_nodup, by simp, ?_⟩
      intro x hx y hy hxy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      simp at hy; subst hy; exact ho'nr ⟨r, hr, hxy⟩
    · intro x hx y hy hxy
      subst hxy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
      rcases List.mem_append.1 (List.mem_filter.1 hr).1 with h1 | h1
      · exact (hi.freed_ok _ hx).2 ⟨r, h1, rfl⟩
      · simp at h1; subst h1; exact (hi.freed_ok _ hx).1 ⟨p, a', hp⟩
  · rcases ((hcr r).1 hr).1 with h1 | rfl
    · exact hi.ret_lt r h1
    · exact hi.ent_lt _ _ _ hp
  · rcases (hcf o).1 ho with ho | ⟨r, hr, _, rfl⟩
    · exact hi.freed_lt o ho
    · exact hi.ret_lt r hr
  · rcases hi.no_leak o ho with ⟨p'', a, e'⟩ | ⟨r, hr, rfl⟩ | h1
    · by_cases hpp : p'' = p
      · subst hpp; rw [hp] at e'; cases e'
        exact Or.inr (Or.inl ⟨_, hnewIn, rfl⟩)
      · exact Or.inl ⟨p'', a, hentNe _ _ _ e' hpp⟩
    · by_cases hle : oldest cf s1 ≤ r.ep
      · exact Or.inr (Or.inl ⟨r, (hcr r).2 ⟨Or.inl hr, hle⟩, rfl⟩)
      · exact Or.inr (Or.inr ((hcf _).2 (Or.inr ⟨r, hr, by omega, rfl⟩)))
    · exact Or.inr (Or.inr ((hcf o).2 (Or.inl h1)))
  · rcases ((hcr r).1 hr).1 with h1 | rfl
    · exact hi.ret_obj r h1
    · exact hi.ent_obj _ _ _ hp

theorem inv_get {s s' : CSt} (hi : Inv cf s) {i p : Nat} (h : exec cf (.get i p) s = some s') : Inv cf s' := by
  simp only [exec] at h
  split at h
  · rename_i t st h0 e
    split at h
    · rename_i hp; cases h; exact inv_alloc hi e hp
    · rename_i a' o' hp
      split at h
      · rename_i ha; cases h
        refine inv_disp hi i _ (by simp [stOf, e]) (fun hS => absurd (hi.run_lt e) (by omega)) ?_
        intro t1 st1 h1 ev; cases ev
        refine ⟨h0, e, fun q hq => ?_⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact Or.inl hq
        · simp at hq; subst hq
          exact Or.inr ⟨Or.inl ⟨p, a', hp⟩, hi.ent_lt _ _ _ hp, by rw [hi.ent_obj _ _ _ hp, ha]⟩
      · split at h
        · cases h
        · cases h
          rw [alloc_retire cf]
          exact inv_alloc (inv_retireU hi e hp) e (by simp [retireU, collect])
  · cases h

theorem inv_reuse {s s' : CSt} (hi : Inv cf s) {i p : Nat} {r : Ret} (h : exec cf (.reuse i p r) s = some s') :
    Inv cf s' := by
  simp only [exec] at h
  split at h
  · rename_i t st h0 e
    split at h
    · cases h
    · rename_i a' o' hp
      split at h
      · rename_i hc
        obtain ⟨_, hr, hid⟩ := hc
        cases h
        have hnd : s.retired.Nodup := nodup_of_map hi.ep_nodup
        have hmemE : ∀ r0, r0 ∈ s.retired.erase r ↔ r0 ≠ r ∧ r0 ∈ s.retired := fun r0 => hnd.mem_erase_iff
        let r' : Ret := { r with ep := s.epoch }
        let s' : CSt := { s with retired := s.retired.erase r ++ [r'], epoch := s.epoch + 1,
                                 disp := upd s.disp i (.run t st (h0 ++ [(p, r.obj)])) }
        have hmem : ∀ r0, r0 ∈ s'.retired ↔ (r0 ≠ r ∧ r0 ∈ s.retired) ∨ r0 = r' := by
          intro r0; simp only [s', List.mem_append, List.mem_singleton, hmemE]
        have hretO : ∀ o, RetO s' o ↔ RetO s o := by
          intro o; constructor
          · rintro ⟨r0, h1, rfl⟩
            rcases (hmem r0).1 h1 with ⟨_, h2⟩ | rfl
            · exact ⟨r0, h2, rfl⟩
            · exact ⟨r, hr, rfl⟩
          · rintro ⟨r0, h1, rfl⟩
            by_cases h2 : r0 = r
            · subst h2; exact ⟨r', (hmem r').2 (Or.inr rfl), rfl⟩
            · exact ⟨r0, (hmem r0).2 (Or.inl ⟨h2, h1⟩), rfl⟩
        have hsj : ∀ j, stOf (s'.disp j) = stOf (s.disp j) := by
          intro j; by_cases hj : j = i
          · subst hj; simp [s', e, stOf]
          · simp only [s']; rw [upd_ne _ _ hj]
        have hstarts : starts cf s' = starts cf s := starts_congr cf hsj
        have hrun : ∀ j t' st' h', s'.disp j = .run t' st' h' →
            (j = i ∧ t' = t ∧ st' = st ∧ h' = h0 ++ [(p, r.obj)]) ∨ (j ≠ i ∧ s.disp j = .run t' st' h') := by
          intro j t' st' h' e'
          rcases run_upd e' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases h2; exact Or.inl ⟨h1, rfl, rfl, rfl⟩
          · exact Or.inr ⟨h1, h2⟩
        have hstE := hi.st_le i t st h0 e
        refine
          { idle_out := fun j hj => ?_
            st_le := fun j t' st' h' e' => ?_
            ep_lt := fun r0 hr0 => ?_
            ep_nodup := ?_
            ep_ge := fun r0 hr0 => ?_
            empty := fun he => ?_
            held := fun j t' st' h' e' q hq => ?_
            freed_ok := fun o ho => ⟨(hi.freed_ok o ho).1, fun h' => (hi.freed_ok o ho).2 ((hretO o).1 h')⟩
            ent_inj := hi.ent_inj
            ent_ret := fun p'' a o e' h' => hi.ent_ret p'' a o e' ((hretO o).1 h')
            obj_nodup := ?_
            freed_nodup := hi.freed_nodup
            ent_lt := hi.ent_lt
            ret_lt := fun r0 hr0 => ?_
            freed_lt := hi.freed_lt
            no_leak := fun o ho => ?_
            ent_obj := hi.ent_obj
            ret_obj := fun r0 hr0 => ?_
            src := hi.src
            held_addr := fun j t' st' h' e' q hq => ?_
            calls := hi.calls }
        · have hji : j ≠ i := fun hji => by subst hji; exact absurd (hi.run_lt e) (by omega)
          simp only; rw [upd_ne _ _ hji]; exact hi.idle_out j hj
        · rcases hrun j t' st' h' e' with ⟨_, _, rfl, _⟩ | ⟨_, e0⟩
          · exact Nat.le_succ_of_le hstE
          · exact Nat.le_succ_of_le (hi.st_le j t' st' h' e0)
        · rcases (hmem r0).1 hr0 with ⟨_, h2⟩ | rfl
          · exact Nat.lt_succ_of_lt (hi.ep_lt r0 h2)
          · exact Nat.lt_succ_self _
        · simp only [List.map_append]
          refine List.nodup_append.2 ⟨List.Nodup.sublist (List.Sublist.map _ List.erase_sublist) hi.ep_nodup,
            by simp, ?_⟩
          intro x hx y hy hxy
          obtain ⟨r0, h1, rfl⟩ := List.mem_map.1 hx
          simp at hy; subst hy
          have := hi.ep_lt r0 ((hmemE r0).1 h1).2; omega
        · have hO' : oldest cf s' ≤ st := lmin_le_mem _ _ (by
            rw [hstarts]; exact (mem_starts cf).2 ⟨i, hi.run_lt e, t, h0, e⟩)
          rcases (hmem r0).1 hr0 with ⟨_, h2⟩ | rfl
          · have h3 := hi.ep_ge r0 h2
            have h4 := hi.ep_lt r0 h2
            rcases lmin_cases s.epoch (starts cf s) with h5 | h5
            · exact absurd h3 (by unfold oldest; rw [h5]; omega)
            · exact Nat.le_trans (lmin_le_mem _ _ (by rw [hstarts]; exact h5)) h3
          · exact Nat.le_trans hO' hstE
        · have : st ∈ starts cf s' := by rw [hstarts]; exact (mem_starts cf).2 ⟨i, hi.run_lt e, t, h0, e⟩
          rw [he] at this; cases this
        · have hr'In : r' ∈ s'.retired := (hmem r').2 (Or.inr rfl)
          have hkeep : ∀ st0, (∃ r0 ∈ s.retired, r0.obj = q.2 ∧ st0 ≤ r0.ep) → st0 ≤ s.epoch →
              ∃ r0 ∈ s'.retired, r0.obj = q.2 ∧ st0 ≤ r0.ep := by
            rintro st0 ⟨r0, h1, h2, h3⟩ h4
            by_cases h5 : r0 = r
            · subst h5; exact ⟨r', hr'In, h2, h4⟩
            · exact ⟨r0, (hmem r0).2 (Or.inl ⟨h5, h1⟩), h2, h3⟩
          rcases hrun j t' st' h' e' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, e0⟩
          · rcases List.mem_append.1 hq with hq | hq
            · rcases hi.held j t' st' h0 e q hq with hc | hc
              · exact Or.inl hc
              · exact Or.inr (hkeep _ hc hstE)
            · simp at hq; subst hq; exact Or.inr ⟨r', hr'In, rfl, hstE⟩
          · rcases hi.held j t' st' h' e0 q hq with hc | hc
            · exact Or.inl hc
            · exact Or.inr (hkeep _ hc (hi.st_le j t' st' h' e0))
        · simp only [List.map_append]
          refine List.nodup_append.2 ⟨List.Nodup.sublist (List.Sublist.map _ List.erase_sublist) hi.obj_nodup,
            by simp, ?_⟩
          intro x hx y hy hxy
          obtain ⟨r0, h1, rfl⟩ := List.mem_map.1 hx
          simp at hy; subst hy
          have h2 := (hmemE r0).1 h1
          exact h2.1 (nodup_map_inj hi.obj_nodup h2.2 hr hxy)
        · rcases (hmem r0).1 hr0 with ⟨_, h2⟩ | rfl
          · exact hi.ret_lt r0 h2
          · exact hi.ret_lt r hr
        · rcases hi.no_leak o ho with h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl ((hretO o).2 h1))
          · exact Or.inr (Or.inr h1)
        · rcases (hmem r0).1 hr0 with ⟨_, h2⟩ | rfl
          · exact hi.ret_obj r0 h2
          · exact hi.ret_obj r hr
        · rcases hrun j t' st' h' e' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, e0⟩
          · rcases List.mem_append.1 hq with hq | hq
            · exact hi.held_addr j t' st' h0 e q hq
            · simp at hq; subst hq; exact ⟨hi.ret_lt r hr, by rw [hi.ret_obj r hr, hid]⟩
          · exact hi.held_addr j t' st' h' e0 q hq
      · cases h
  · cases h

theorem inv_step (hT : cf.throws = false) {s s' : CSt} (hi : Inv cf s) {m : CMove}
    (h : exec cf m s = some s') : Inv cf s' := by
  cases m with
  | pick i t => exact inv_pick hi h
  | use i => exact inv_use hi h
  | get i p => exact inv_get hi h
  | reuse i p r => exact inv_reuse hi h
  | finish i => exact inv_finish hi h
  | fail i p =>
    simp only [exec] at h
    split at h
    · split at h
      · cases h
      · split at h
        · rename_i hc; rw [hT] at hc; simp at hc
        · cases h
    · cases h

theorem reach_inv (hT : cf.throws = false) {s : CSt} (h : Reach cf s) : Inv cf s := by
  induction h with
  | init => exact inv_init cf
  | step m _ he ih => exact inv_step hT ih he

end Pres

/-! ## The theorems -/

/-- What a running dispatch got from the cache is not destroyed. -/
theorem no_uaf (hT : cf.throws = false) {s : CSt} (h : Reach cf s) {i t st : Nat} {hl : List (Nat × Nat)}
    (e : s.disp i = .run t st hl) {q : Nat × Nat} (hq : q ∈ hl) : q.2 ∉ s.freed := by
  have hi := reach_inv hT h
  intro hf
  rcases hi.held i t st hl e q hq with hc | ⟨r, hr, ho, _⟩
  · exact (hi.freed_ok _ hf).1 hc
  · exact (hi.freed_ok _ hf).2 ⟨r, hr, ho⟩

/-- No object is destroyed twice, and every object is cached, retired or destroyed. -/
theorem freed_nodup (hT : cf.throws = false) {s : CSt} (h : Reach cf s) : s.freed.Nodup :=
  (reach_inv hT h).freed_nodup

theorem no_leak (hT : cf.throws = false) {s : CSt} (h : Reach cf s) :
    ∀ o < s.objs.length, Cached s o ∨ RetO s o ∨ o ∈ s.freed :=
  (reach_inv hT h).no_leak

/-- An address identifies a payload: its path and its content. -/
def AddrOK : Prop := ∀ t p t' p', cf.addr t p = cf.addr t' p' → p = p' ∧ cf.val t p = cf.val t' p'

/-- Each object a dispatch of `t` got for `p` was deserialised for path `p` and is the one
valid for `t`. -/
theorem consistent (hT : cf.throws = false) (hA : AddrOK cf) {s : CSt} (h : Reach cf s) {i t st : Nat}
    {hl : List (Nat × Nat)} (e : s.disp i = .run t st hl) {q : Nat × Nat} (hq : q ∈ hl) :
    (s.objs.getD q.2 default).path = q.1 ∧ (s.objs.getD q.2 default).val = cf.val t q.1 := by
  have hi := reach_inv hT h
  obtain ⟨hlt, ha⟩ := hi.held_addr i t st hl e q hq
  obtain ⟨t0, h1, h2⟩ := hi.src q.2 hlt
  obtain ⟨hp, hv⟩ := hA _ _ _ _ (h1.trans ha)
  exact ⟨hp, h2.symm.trans (hp ▸ hv)⟩

/-- The retired objects are at most the `retire`s and `reuse`s since the oldest running
dispatch started. -/
theorem retired_bound (hT : cf.throws = false) {s : CSt} (h : Reach cf s) :
    s.retired.length ≤ s.epoch - oldest cf s := by
  have hi := reach_inv hT h
  have := nodup_len_le s.epoch (oldest cf s) (s.retired.map Ret.ep) hi.ep_nodup (by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact ⟨hi.ep_ge r hr, hi.ep_lt r hr⟩)
  simpa using this

/-- With no dispatch running, nothing is kept. -/
theorem retired_empty (hT : cf.throws = false) {s : CSt} (h : Reach cf s)
    (hn : ∀ i t st hl, s.disp i ≠ .run t st hl) : s.retired = [] := by
  have hi := reach_inv hT h
  apply hi.empty
  cases hs : starts cf s with
  | nil => rfl
  | cons x xs =>
    obtain ⟨i, _, t, hl, e⟩ := (mem_starts cf).1 (show x ∈ starts cf s by rw [hs]; exact List.mem_cons_self ..)
    exact absurd e (hn i t x hl)

/-- Every object is announced (`CCDBDeserialised`) exactly once, to the data processor which
deserialised it. -/
theorem announced (hT : cf.throws = false) {s : CSt} (h : Reach cf s) :
    s.calls = (List.range s.objs.length).map (fun o => ((s.objs.getD o default).dp, o)) :=
  (reach_inv hT h).calls


/-! ## Unbounded: any number of retired objects with two streams -/

/-- After stream 1 went through timeslices `1 … k` while stream 0 runs timeslice 0. -/
theorem CSt.ext' {a b : CSt} (h1 : a.objs = b.objs) (h2 : ∀ p, a.entry p = b.entry p)
    (h3 : a.retired = b.retired) (h4 : a.epoch = b.epoch) (h5 : ∀ i, a.disp i = b.disp i)
    (h6 : a.freed = b.freed) (h7 : a.calls = b.calls) : a = b := by
  cases a; cases b; simp only at *; subst h1 h3 h4 h6 h7
  rw [show _ = _ from funext h2, show _ = _ from funext h5]

def growSt (k : Nat) : CSt where
  objs := (List.range (k + 1)).map (fun j => ⟨0, 100 + j, j, 0⟩)
  entry := fun p => if p = 0 then some (100 + k, k) else none
  retired := (List.range k).map (fun j => ⟨100 + j, j, j⟩)
  epoch := k
  disp := fun i => if i = 0 then .run 0 0 [(0, 0)] else .idle
  freed := []
  calls := (List.range (k + 1)).map (fun j => (0, j))

theorem grow_start : runMoves cfGrow [.pick 0 0, .use 0, .get 0 0] CSt.init = some (growSt 0) := by
  have : runMoves cfGrow [.pick 0 0, .use 0, .get 0 0] CSt.init =
      some (alloc cfGrow { CSt.init with disp := upd (upd CSt.init.disp 0 (.picked 0)) 0 (.run 0 0 []) } 0 0 0 0 []) := rfl
  rw [this]
  refine congrArg some (CSt.ext' rfl (fun p => ?_) rfl rfl (fun i => ?_) rfl rfl)
  · by_cases hp : p = 0 <;> simp [alloc, growSt, CSt.init, upd, hp, cfGrow]
  · by_cases hi : i = 0 <;> simp [alloc, growSt, CSt.init, upd, hi]

theorem collect_eq_self {s : CSt} (h : oldest cf s = 0) : collect cf s = s := by
  cases s; simp [collect, h]

theorem oldest_grow {s : CSt} (h : s.disp 0 = .run 0 0 [(0, 0)]) : oldest cfGrow s = 0 :=
  Nat.le_zero.1 (lmin_le_mem _ _ ((mem_starts cfGrow).2 ⟨0, by decide, 0, _, h⟩))

theorem grow_step (k : Nat) :
    runMoves cfGrow [.pick 1 (k + 1), .use 1, .get 1 0, .finish 1] (growSt k) = some (growSt (k + 1)) := by
  have hany : ¬∃ x, x ∈ List.map (fun j => ({ id := 100 + j, obj := j, ep := j } : Ret)) (List.range k) ∧
      x.id = 100 + (k + 1) := by
    simp only [List.mem_map, List.mem_range]
    rintro ⟨_, ⟨j, hj, rfl⟩, he⟩; simp at he; omega
  have ha : ∀ t p, cfGrow.addr t p = 100 + t := fun _ _ => rfl
  have hv : ∀ t p, cfGrow.val t p = t := fun _ _ => rfl
  have hd : ∀ i, cfGrow.dp i = 0 := fun _ => rfl
  have hS : cfGrow.S = 2 := rfl
  simp only [runMoves, exec, growSt, alloc, retire, ha, hv, hd, hS]
  simp [upd]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hany)]
  rw [collect_eq_self _ (oldest_grow (by simp [upd]))]
  simp only [Option.bind]
  rw [collect_eq_self _ (oldest_grow (by simp [upd]))]
  refine congrArg some ?_
  refine CSt.ext' ?_ (fun p => ?_) ?_ rfl (fun i => ?_) rfl ?_
  · simp [List.range_succ]
  · by_cases hp : p = 0 <;> simp [upd, hp]
  · simp [List.range_succ]
  · by_cases hi : i = 0 <;> by_cases hi1 : i = 1 <;> simp [upd, hi, hi1]
  · simp [List.range_succ]

theorem unbounded (n : Nat) : ∃ s, Reach cfGrow s ∧ s.retired.length = n ∧ cfGrow.S = 2 := by
  have : ∀ k, Reach cfGrow (growSt k) := by
    intro k
    induction k with
    | zero => exact reach_of_runMoves cfGrow .init grow_start
    | succ k ih => exact reach_of_runMoves cfGrow ih (grow_step k)
  exact ⟨growSt n, this n, by simp [growSt], rfl⟩

end DPL.CC
