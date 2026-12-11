import DplLean.Multipart

/-!
# The DataModelViews copies of the block arithmetic

Source: Framework/Core/include/Framework/DataModelViews.h on remote/dev 4d9629c314bc
(copy: ~/src/data/multipart-20261211/src/DataModelViews.h). Each view is a `loop`
over the span `r` with unchecked `r[mi]` (`look false`). The uint32 arithmetic of
the jumps is kept (`newJump`, `oldJump`).

* `countPayloads` = `count_payloads` (:28-50), `countParts` = `count_parts` (:68-98),
  `getPair` = `get_pair` (:103-140), `nextPair` = `get_next_pair` (:152-178),
  `dataref` = `get_dataref_indices` (:180-207), `getHeader`/`getPayload` (:209-231),
  `numPayloads` = `get_num_payloads` (:233-268).
* `partRange` is the `InputSpan::PartRange` iteration (InputSpan.h:210-226): begin is
  end when `size() == 0` (`size()` = the span's nofParts getter), else `{0, 1}`, then
  `get_next_pair` until `headerIdx >= size` (the `nextIndicesGetter` of
  DataProcessingDevice.cxx:2298 / DataRelayer.cxx:236, 833).
* `refDPD` / `refRelayer` are the `indicesGetter`s that turn indices into a DataRef:
  DataProcessingDevice.cxx:2274 checks both indices, DataRelayer.cxx:220-232 and
  :817-829 index `partial[idx][...]` unchecked.
-/

namespace DPL.Multipart

/-- `mi += header->splitPayloadParts + 1` (uint32). -/
def newJump (d : DH) : Nat := u32 (d.sp + 1)

/-- `mi += sp ? 2 * sp : 2` (uint32). -/
def oldJump (d : DH) : Nat := if d.sp = 0 then 2 else u32 (2 * d.sp)

/-- Read `r[mi]` and its DataHeader, throwing "Not a DataHeader" if absent. -/
def needDH (r : List Msg) (mi : Nat) : R DH := do
  let m ← look false r mi
  match ← m.dh? mi with
  | none => .err (.thrown .notDataHeader)
  | some d => pure d

def cpStep (r : List Msg) (mi count : Nat) : R (St Nat Nat) := do
  let d ← needDH r mi
  if vNew d then pure (.cont (mi + newJump d) (count + d.sp))
  else pure (.cont (mi + oldJump d) (count + nPairs d))

/-- `r | count_payloads{}` -/
def countPayloads (r : List Msg) : R Nat := loop r.length (cpStep r) .ok (r.length + 1) 0 0

def cpartStep (r : List Msg) (mi count : Nat) : R (St Nat Nat) := do
  let m ← look false r mi
  let dh ← m.dh? mi
  let sih ← m.sih mi
  let dih ← m.dih mi
  match dh with
  | none => if dih || sih then pure (.cont (mi + 2) (count + 1)) else .err (.thrown .headerInfoNotFound)
  | some d =>
    if dih || sih then pure (.cont (mi + 2) (count + 1))
    else if vNew d then pure (.cont (mi + newJump d) (count + 1))
    else pure (.cont (mi + oldJump d) (count + nPairs d))

/-- `r | count_parts{}` -/
def countParts (r : List Msg) : R Nat := loop r.length (cpartStep r) .ok (r.length + 1) 0 0

def gpStep (r : List Msg) (pairId : Nat) (mi count : Nat) : R (St Nat (Nat × Nat)) := do
  let d ← needDH r mi
  let diff := pairId - count
  if vNew d then
    if pairId < count + d.sp then pure (.done (mi, mi + 1 + diff))
    else pure (.cont (mi + newJump d) (count + d.sp))
  else if 1 < d.sp then
    if diff < d.sp then pure (.done (mi + 2 * diff, mi + 2 * diff + 1))
    else pure (.cont (mi + u32 (2 * d.sp)) (count + d.sp))
  else
    if pairId = count then pure (.done (mi, mi + 1))
    else pure (.cont (mi + 2) (count + 1))

/-- `r | get_pair{pairId}` -/
def getPair (r : List Msg) (pairId : Nat) : R (Nat × Nat) :=
  loop r.length (gpStep r pairId) (fun _ => .err (.thrown .payloadNotFound)) (r.length + 1) 0 0

/-- `r | get_next_pair{current}` (size_t arithmetic, no wrap). -/
def nextPair (r : List Msg) (c : Nat × Nat) : R (Nat × Nat) := do
  let d ← needDH r c.1
  if vNew d then
    if c.2 < c.1 + d.sp then pure (c.1, c.2 + 1)
    else pure (c.1 + d.sp + 1, c.1 + d.sp + 2)
  else pure (c.1 + 2, c.1 + 3)

def drStep (r : List Msg) (part sub : Nat) (mi count : Nat) : R (St Nat (Nat × Nat)) := do
  let d ← needDH r mi
  if part = count then pure (.done (mi, mi + 1 + sub))
  else if vNew d then pure (.cont (mi + newJump d) (count + 1))
  else pure (.cont (mi + 2) (count + 1))

/-- `r | get_dataref_indices{part, sub}` -/
def dataref (r : List Msg) (part sub : Nat) : R (Nat × Nat) :=
  loop r.length (drStep r part sub) (fun _ => .err (.thrown .payloadNotFound)) (r.length + 1) 0 0

/-- `r | get_header{p}`: `r[headerIdx]`, unchecked. -/
def getHeader (r : List Msg) (p : Nat) : R Msg := do
  let x ← dataref r p 0
  look false r x.1

/-- `r | get_payload{p, s}`: `r[payloadIdx]`, unchecked. -/
def getPayload (r : List Msg) (p s : Nat) : R Msg := do
  let x ← dataref r p s
  look false r x.2

def npStep (r : List Msg) (n : Nat) (mi count : Nat) : R (St Nat Nat) := do
  let d ← needDH r mi
  if vNew d then
    if n = count then pure (.done d.sp)
    else pure (.cont (mi + newJump d) (count + 1))
  else
    if n < count + nPairs d then pure (.done 1)
    else pure (.cont (mi + u32 (2 * nPairs d)) (count + nPairs d))

/-- `r | get_num_payloads{n}` -/
def numPayloads (r : List Msg) (n : Nat) : R Nat :=
  loop r.length (npStep r n) (fun _ => .ok 0) (r.length + 1) 0 0

/-- `PartRange` iteration with `get_next_pair`, `fuel` steps. -/
def iterFrom (r : List Msg) : Nat → Nat × Nat → R (List (Nat × Nat))
  | 0, _ => .err .diverge
  | f + 1, c => do
    let c' ← nextPair r c
    if c'.1 < r.length then (c :: ·) <$> iterFrom r f c' else pure [c]

instance : Functor R where map f x := x >>= fun a => .ok (f a)

/-- `for (auto& ref : span.parts(i))`, with `nof` = the span's `getNofParts(i)`. -/
def partRange (r : List Msg) (nof : Nat) : R (List (Nat × Nat)) :=
  if nof = 0 then .ok [] else iterFrom r (r.length + 1) (0, 1)

/-- The DataProcessingDevice `indicesGetter` (DataProcessingDevice.cxx:2274-2289):
checked. Returns (header present, payload present). -/
def refDPD (r : List Msg) (c : Nat × Nat) : R (Bool × Bool) :=
  if r.length ≤ c.1 then .ok (false, false)
  else .ok (r[c.1]? != some .null, decide (c.2 < r.length) && r[c.2]? != some .null)

/-- The DataRelayer `indicesGetter` (DataRelayer.cxx:220-232, :817-829):
`partial[idx][indices.headerIdx]`, `partial[idx][indices.payloadIdx]` unchecked. -/
def refRelayer (r : List Msg) (c : Nat × Nat) : R (Bool × Bool) :=
  if r = [] then .ok (false, false)
  else do
    let h ← look false r c.1
    let p ← look false r c.2
    pure (h != .null, h != .null && p != .null)

/-! ## Replays of test_DataModelViews (Framework/Core/test/test_DataModelViews.cxx) -/

/-- A test header: `makeHeader(sp, si)` (DataHeader + DataProcessingHeader). -/
def H (sp si : Nat) : Msg := .hdr (.dh ⟨sp, si, true⟩) true
def P : Msg := .pay

def tSingle : List Msg := [H 0 0, P]
def tOld3 : List Msg := [H 3 0, P, H 3 1, P, H 3 2, P]
def tNew3 : List Msg := [H 3 3, P, P, P]
def tMixed : List Msg := [H 0 0, P, H 2 2, P, P]

-- SinglePair
#guard countParts tSingle == .ok 1
#guard countPayloads tSingle == .ok 1
#guard numPayloads tSingle 0 == .ok 1
#guard getPair tSingle 0 == .ok (0, 1)
#guard (match nextPair tSingle (0, 1) with | .ok c => decide (tSingle.length ≤ c.1) | _ => false)
-- OldStyleMultipart
#guard countParts tOld3 == .ok 3
#guard countPayloads tOld3 == .ok 3
#guard (List.range 3).all fun i => numPayloads tOld3 i == .ok 1
#guard (List.range 3).all fun i => getPair tOld3 i == .ok (2 * i, 2 * i + 1)
#guard partRange tOld3 3 == .ok [(0, 1), (2, 3), (4, 5)]
-- NewStyleMultiPayload
#guard countParts tNew3 == .ok 1
#guard countPayloads tNew3 == .ok 3
#guard numPayloads tNew3 0 == .ok 3
#guard (List.range 3).all fun i => getPair tNew3 i == .ok (0, 1 + i)
#guard partRange tNew3 3 == .ok [(0, 1), (0, 2), (0, 3)]
-- MixedLayout
#guard countParts tMixed == .ok 2
#guard countPayloads tMixed == .ok 3
#guard getPair tMixed 0 == .ok (0, 1)
#guard getPair tMixed 1 == .ok (2, 3)
#guard getPair tMixed 2 == .ok (2, 4)
#guard partRange tMixed 3 == .ok [(0, 1), (2, 3), (2, 4)]
-- and the spec agrees on all four
#guard spec tSingle == some [⟨0, 2, false, [(0, 1)]⟩]
#guard (spec tOld3).map payloadsOf == some [(0, 1), (2, 3), (4, 5)]
#guard (spec tNew3).map payloadsOf == some [(0, 1), (0, 2), (0, 3)]
#guard (spec tMixed).map payloadsOf == some [(0, 1), (2, 3), (2, 4)]
#guard (spec tMixed).map partsOf == some [(0, 1), (2, 2)]

/-- test_DataRelayer `SplitPayloadSequence` (test_DataRelayer.cxx:790-857): the cell
after relaying 1+100, 1+1, 1+42. -/
def tSeq : List Msg :=
  [H 100 100] ++ List.replicate 100 P ++ [H 1 1, P, H 42 42] ++ List.replicate 42 P

#guard countParts tSeq == .ok 3
#guard numPayloads tSeq 0 == .ok 100
#guard numPayloads tSeq 1 == .ok 1
#guard numPayloads tSeq 2 == .ok 42
#guard dataref tSeq 1 0 == .ok (101, 102)
#guard dataref tSeq 2 41 == .ok (103, 145)
#guard (spec tSeq).map partsOf == some [(0, 100), (101, 1), (103, 42)]

/-- test_DataRelayer `SplitPayloadPairs` (:745-783): 100 old-style pairs. -/
def tPairs : List Msg := (List.range 100).flatMap fun i => [H 100 i, P]

#guard countParts tPairs == .ok 100
#guard numPayloads tPairs 0 == .ok 1
#guard (spec tPairs).map (·.length) == some 1

end DPL.Multipart
