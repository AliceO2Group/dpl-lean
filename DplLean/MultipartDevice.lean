import DplLean.MultipartViews

/-!
# The device, forwarding and proxy copies of the block arithmetic

Source: O2 remote/dev 4d9629c314bc (copies in ~/src/data/multipart-20261211/src/).

* `getInputTypes` = the `getInputTypes` lambda of `DataProcessingDevice::handleData`
  (DataProcessingDevice.cxx:1946-2018), with `insertInputInfo` (:1936-1944).
* `hvm` = the Data case of `handleValidMessages` (:2047-2070): which messages each
  `DataRelayer::relay` call gets (since #16395, 0b9706ca1c16, its header lookup passes the
  part size, :2133 at 10e621402a6d: the bounded walk `MultipartStack.getTB`; headers are
  typed messages here, so `hvm` is unchanged); `relayChunks` = `saveInSlot`'s split of those
  messages into cache parts (DataRelayer.cxx:540-567; at 0d267ec5d787, #16330 merged, the
  same split with each part appended by `arena.appendToInput`, :526-552).
* `routeFwd` / `cleanFwd` = `DataProcessingHelpers::routeForwardedMessages` /
  `cleanForwardedMessages` (DataProcessingHelpers.cxx:269-387, 389-431).
* `proxy` = the block loop of `dplModelAdaptor` (ExternalFairMQDeviceProxy.cxx:511-600)
  with `getFinalIndex` (:223-240); `injectMissing` = the block loop of
  `injectMissingData` (:285-345); `o2Adaptor` = `o2DataModelAdaptor` (:208-221).
* `cleanupRecord` = DataProcessingDevice.cxx:2375-2405.

`Parts::At` is checked (`look true`), `std::span::operator[]` and the raw pointer
handed to `relay` are not.

**Before #16354.** O2 #16354 ("DPL: validate multipart layouts where they enter a device",
merged as 22b846f5a206, on remote/dev 73f2b83c8f62) changed `getInputTypes`, the
forwarding walk and the four proxy functions. This module is the code before it
(remote/dev up to e0117406d359; its citations of those functions are historical in
citations.json). `getInputTypes` on dev is `MultipartFix.getInputTypesFix`; the bound and
null-header checks #16354 adds to `routeFwd`, `cleanFwd`, `proxy`, `injectMissing` and
`o2Adaptor` are not modelled. `hvm`, `relayChunks` and `cleanupRecord` are unchanged.
-/

namespace DPL.Multipart

/-! ## getInputTypes -/

inductive IT where
  | invalid
  | data
  | sourceInfo
  | domainInfo
  deriving DecidableEq, Repr

structure Entry where
  pos : Nat
  len : Nat
  ty : IT
  deriving DecidableEq, Repr

structure GS where
  res : List Entry
  nTot : Nat
  deriving DecidableEq, Repr

/-- `insertInputInfo(position, length, type)` (:1936-1944). -/
def GS.ins (s : GS) (pos len : Nat) (ty : IT) : GS :=
  ⟨s.res ++ [⟨pos, len, ty⟩], s.nTot + (if ty ≠ .invalid ∧ 1 < len then len - 1 else 0)⟩

/-- The old-style inner `for (; pi + 2 < final; pi += 2)` inserts `j` more pairs. -/
def oldEntries (s : GS) (pi j : Nat) : GS :=
  (List.range j).foldl (fun s k => s.ins (pi + 2 * (k + 1)) 2 .data) (s.ins pi 2 .data)

def gitStep (r : List Msg) (pi : Nat) (s : GS) : R (St GS (Option (List Entry))) := do
  let m ← look true r pi
  let sih ← m.sih pi
  let _ ← m.dh? pi
  if sih then pure (.cont (pi + 2) (s.ins pi 2 .sourceInfo)) else
  let dih ← m.dih pi
  if dih then pure (.cont (pi + 2) (s.ins pi 2 .domainInfo)) else
  match ← m.dh? pi with
  | none => pure (.cont (pi + 2) (s.ins pi 0 .invalid))
  | some d =>
    let p ← look true r (pi + 1)
    if p = .null then .err (.nullDeref (pi + 1))
    else if !d.psOk then pure (.cont (pi + 2) (s.ins pi 0 .invalid))
    else if !m.dph then pure (.cont (pi + 2) (s.ins pi 2 .invalid))
    else if pNew d then
      -- insertInputInfo(pi, sp + 1, Data); pi += sp - 1; then the loop's pi += 2
      pure (.cont (pi + (d.sp - 1) + 2) (s.ins pi (u32 (d.sp + 1)) .data))
    else
      let fin := pi + u32 (2 * nPairs d)
      if r.length < fin then pure (.cont (pi + 2) (s.ins pi 0 .invalid))
      else
        let j := (fin - pi - 1) / 2
        pure (.cont (pi + 2 * j + 2) (oldEntries s pi j))

def gitFin (r : List Msg) (s : GS) : R (Option (List Entry)) :=
  if s.res.length + s.nTot ≠ r.length then .ok none else .ok (some s.res)

/-- `getInputTypes()`: `none` is the `std::nullopt` of the final consistency check. -/
def getInputTypes (r : List Msg) : R (Option (List Entry)) :=
  loop r.length (gitStep r) (gitFin r) (r.length + 1) 0 ⟨[], 0⟩

/-! ## handleValidMessages, relay, saveInSlot -/

structure Relay where
  pos : Nat
  /-- `int nMessages`, passed to `relay` as `size_t` -/
  nMsg : Int
  nPay : Nat
  deriving DecidableEq, Repr

/-- `unsigned int` → `int` -/
def i32 (x : Nat) : Int := if x < 2147483648 then x else (x : Int) - 4294967296

/-- `std::stable_sort` by (type, position) of entries whose positions increase. -/
def sortEntries (es : List Entry) : List Entry :=
  es.filter (·.ty = .invalid) ++ es.filter (·.ty = .data) ++
    es.filter (·.ty = .sourceInfo) ++ es.filter (·.ty = .domainInfo)

def hvmLoop (r : List Msg) (es : List Entry) : Nat → Int → List Relay → R (List Relay)
  | 0, _, _ => .err .diverge
  | f + 1, ii, acc =>
    if ii < 0 ∨ (es.length : Int) ≤ ii then .ok acc else
    match es[ii.toNat]? with
    | none => .ok acc
    | some e =>
      if e.ty ≠ .data then hvmLoop r es f (ii + 1) acc
      else if 2 < e.len then hvmLoop r es f (ii + 1) (acc ++ [⟨e.pos, e.len, e.len - 1⟩])
      else
        match look true r e.pos with
        | .err x => .err x
        | .ok m =>
          match m.dh? e.pos with
          | .err x => .err x
          | .ok none => .err (.nullDeref e.pos)
          | .ok (some d) =>
            let nM : Int := i32 (if d.sp = 0 then 2 else u32 (2 * d.sp))
            -- ii += (nMessages / 2) - 1; then ++ii
            hvmLoop r es f (ii + (nM.tdiv 2 - 1) + 1) (acc ++ [⟨e.pos, nM, 1⟩])

/-- The `relay` calls of `handleValidMessages` for the entries of `getInputTypes`. -/
def hvm (r : List Msg) (es : List Entry) : R (List Relay) :=
  hvmLoop r (sortEntries es) ((sortEntries es).length + 1) 0 []

/-- Highest message index `relay` touches (`messages[0 .. nMessages)` from `pos`, and
`saveInSlot`'s `nPayloads + 1` chunks). `relay` gets a raw pointer: anything at or past
`parts.Size()` is out of bounds. -/
def Relay.reach (c : Relay) : Int :=
  let n := c.nMsg.toNat
  let k := c.nPay + 1
  c.pos + ((n + k - 1) / k) * k

/-- `saveInSlot`: the parts stored in the cache (header index, payloads). -/
def relayChunks (c : Relay) : List (Nat × Nat) :=
  let k := c.nPay + 1
  (List.range ((c.nMsg.toNat + k - 1) / k)).map fun j => (c.pos + j * k, c.nPay)

/-! ## Forwarding -/

/-- One step of `routeForwardedMessages`; `fwd d` = a forward route matches,
`copy` = the copy path (`copyByDefault || choices > 1`), which dereferences every
message of the block. Output: (first message, count) of each forwarded block. -/
def fwdStep (r : List Msg) (consume copy : Bool) (fwd : DH → Bool) (pi : Nat)
    (out : List (Nat × Nat)) : R (St (List (Nat × Nat)) (List (Nat × Nat))) := do
  let m ← look false r pi
  if m = .null then .err (.nullDeref pi) else
  if m = .empty then pure (.cont (pi + 2) out) else
  if (← m.dih pi) then pure (.cont (pi + 2) out) else
  if (← m.sih pi) then pure (.cont (pi + 2) out) else
  match ← m.dh? pi with
  | none => pure (.cont (pi + 2) out)
  | some d =>
    if !m.dph then pure (.cont (pi + 2) out) else
    let p ← look false r (pi + 1)
    let n := if pNew d then u32 (d.sp + 1) else u32 (2 * nPairs d)
    if p = .null ∧ consume then pure (.cont (pi + n) out)
    else if !fwd d then pure (.cont (pi + n) out)
    else do
      for q in List.range n do
        let mq ← look false r (pi + q)
        if copy ∧ mq = .null then .err (.nullDeref (pi + q))
      pure (.cont (pi + n) (out ++ [(pi, n)]))

def routeFwd (r : List Msg) (consume copy : Bool) (fwd : DH → Bool) : R (List (Nat × Nat)) :=
  loop r.length (fwdStep r consume copy fwd) .ok (r.length + 1) 0 []

/-- `cleanForwardedMessages`: the same walk, without the copy loop. Output: the blocks
visited. -/
def cleanStep (r : List Msg) (pi : Nat) (out : List (Nat × Nat)) :
    R (St (List (Nat × Nat)) (List (Nat × Nat))) := do
  let m ← look false r pi
  if m = .null then .err (.nullDeref pi) else
  if m = .empty then pure (.cont (pi + 2) out) else
  if (← m.dih pi) || (← m.sih pi) then pure (.cont (pi + 2) out) else
  match ← m.dh? pi with
  | none => pure (.cont (pi + 2) out)
  | some d =>
    if !m.dph then pure (.cont (pi + 2) out) else
    let _ ← look false r (pi + 1)
    let n := if pNew d then u32 (d.sp + 1) else u32 (2 * nPairs d)
    pure (.cont (pi + n) (out ++ [(pi, n)]))

def cleanFwd (r : List Msg) : R (List (Nat × Nat)) :=
  loop r.length (cleanStep r) .ok (r.length + 1) 0 []

/-! ## The external proxy -/

/-- `getFinalIndex(dh, msgidx)` (size_t; the old-style product is uint32). -/
def finalIndex (d : DH) (msgidx : Nat) : Nat :=
  if pNew d then msgidx + d.sp + 1 else msgidx + u32 (2 * nPairs d)

/-- `size_t` → `int` -/
def toInt (x : Nat) : Int := i32 (u32 x)

/-- One step of `dplModelAdaptor`'s loop; `ch d` = a channel matches. Output: the
blocks moved to an output channel. -/
def pxStep (r : List Msg) (ch : DH → Bool) (msgidx : Nat) (out : List (Nat × Nat)) :
    R (St (List (Nat × Nat)) (List (Nat × Nat))) := do
  let m ← look true r msgidx
  if m = .null then pure (.cont (msgidx + 2) out) else
  match ← m.dh? msgidx with
  | none => pure (.cont (if 0 < msgidx then msgidx + 1 else msgidx + 2) out)
  | some d =>
    if !m.dph then pure (.cont (msgidx + 2) out) else
    let fin := toInt (finalIndex d msgidx)
    -- `finalBlockIndex > parts.Size()`: int compared as size_t
    if fin < 0 ∨ (r.length : Int) < fin then pure (.cont (msgidx + 2) out)
    else if ch d then
      -- for (; msgidx < final; ++msgidx) AddPart(At(msgidx)); msgidx -= 2; then += 2
      pure (.cont (max msgidx fin.toNat) (out ++ [(msgidx, fin.toNat)]))
    else
      -- msgidx = finalBlockIndex - 2; then += 2
      pure (.cont fin.toNat out)

def proxy (r : List Msg) (ch : DH → Bool) : R (List (Nat × Nat)) :=
  loop r.length (pxStep r ch) .ok (r.length + 1) 0 []

/-- `injectMissingData`'s loop, with `mt d` = the DataHeader matches a route that is
not yet present (and some route is never found, so the loop does not `break`). State:
(DPH seen, payload messages whose size was read). -/
def imStep (r : List Msg) (mt : DH → Bool) (msgidx : Nat) (s : Bool × List Nat) :
    R (St (Bool × List Nat) (Bool × List Nat)) := do
  let m ← look true r msgidx
  let dh ← m.dh? msgidx        -- :290, before the null check at :296
  if (← m.sih msgidx) then pure (.cont (msgidx + 2) s) else
  match dh with
  | none => pure (.cont (if 0 < msgidx then msgidx + 1 else msgidx + 2) s)
  | some d =>
    if !s.1 ∧ !m.dph then .err (.nullDeref msgidx) else   -- dph->startTime (:316)
    let last := toInt (finalIndex d msgidx)
    let step := if pNew d then 1 else 2
    let reads := if mt d then
        (List.range (last.toNat - (msgidx + 1))).filter (· % step = 0) |>.map (msgidx + 1 + ·)
      else []
    for q in reads do
      let mq ← look true r q
      if mq = .null then .err (.nullDeref q)
    -- msgidx = msgidxLast - 2; then += 2
    pure (.cont last.toNat (true, s.2 ++ reads))

def injectMissing (r : List Msg) (mt : DH → Bool) : R (Bool × List Nat) :=
  loop r.length (imStep r mt) .ok (r.length + 1) 0 (false, [])

/-- `o2DataModelAdaptor`: every even message is a header, `*dh` unchecked. -/
def o2Adaptor (r : List Msg) : R (List (Nat × Nat)) :=
  (List.range (r.length / 2)).mapM fun i => do
    let m ← look true r (2 * i)
    match ← m.dh? (2 * i) with
    | none => .err (.nullDeref (2 * i))
    | some _ => pure (2 * i, 2 * i + 1)

/-! ## cleanupRecord -/

/-- `cleanupRecord` over the record's inputs (`ins[pi]` = header of `getByPos(pi)`,
`empty` = no header): the inputs whose "parts" signpost is ended. -/
def cleanupLoop (ins : List Msg) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | f + 1, pi, acc =>
    if ins.length ≤ pi then acc else
    match ins[pi]? with
    | some (.hdr (.dh d) _) =>
      -- `pi += sp - 1` skips *inputs*; the other branch's `size_t pi = pi + ...` is dead
      cleanupLoop ins f (if pNew d then pi + (d.sp - 1) + 1 else pi + 1) (acc ++ [pi])
    | _ => cleanupLoop ins f (pi + 1) acc

def cleanupRecord (ins : List Msg) : List Nat := cleanupLoop ins (ins.length + 1) 0 []

/-- What it should end: every input with a DataHeader. -/
def cleanupSpec (ins : List Msg) : List Nat :=
  (List.range ins.length).filter fun pi => match ins[pi]? with
    | some (.hdr (.dh _) _) => true
    | _ => false

end DPL.Multipart
