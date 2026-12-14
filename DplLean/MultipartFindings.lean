import DplLean.MultipartDevice

/-!
# Findings: concrete message lists on which a copy hangs, reads out of range, or
disagrees with the spec

Every statement is checked by the kernel (`decide`) or proved; C++ lines are on O2
remote/dev 4d9629c314bc. `Hd sp si` is a header message whose stack is
DataHeader(sp, si) + DataProcessingHeader, as every DPL producer writes it.

**Status.** M1-M3 are fixed on remote/dev by #16354 (22b846f5a206, in 73f2b83c8f62): the
traces below are of the code before it (e0117406d359 and earlier). For `getInputTypes`
the fix is modelled (`MultipartFix`: every list here is rejected); for the forwarding walk
and the proxy it is not. M4 (`getNofParts`, `cleanupRecord`) is not fixed.
-/

namespace DPL.Multipart

def Hd (sp si : Nat) : Msg := .hdr (.dh ⟨sp, si, true⟩) true
/-- A DataHeader without a DataProcessingHeader. -/
def HnoDph (sp si : Nat) : Msg := .hdr (.dh ⟨sp, si, true⟩) false

/-! ## M1: `splitPayloadParts = 2^31` hangs the receiving device

DataProcessingDevice.cxx:2002 `(dh->splitPayloadParts > 0 ? dh->splitPayloadParts : 1) * 2`
is uint32 and wraps to 0, so `finalSplitPayloadIndex = pi` passes the `> parts.Size()`
check and the pair is accepted as Data. `handleValidMessages` then computes
`nMessages = dh->splitPayloadParts * 2 = 0` (:2065) and `ii += (nMessages / 2) - 1`
(:2067), i.e. `ii -= 1`, and the `for` loop's `++ii` comes back to the same entry:
`relay` is called with `nMessages = 0` forever. The same wrap makes `count_parts`,
`count_payloads` (DataModelViews.h:45, :94 `mi += 2 * sp` adds 0),
`routeForwardedMessages` / `cleanForwardedMessages` (DataProcessingHelpers.cxx:319,
:418 `numberOfMessages = 0`) and the proxy (`getFinalIndex`,
ExternalFairMQDeviceProxy.cxx:236, then `msgidx -= 2` / `+= 2`, :588-590; the
`assert` at :238 fires only with asserts compiled in) loop forever. -/

def mWrap : List Msg := [Hd 2147483648 0, P]

theorem m1_accepted : getInputTypes mWrap = .ok (some [⟨0, 2, .data⟩]) := by decide

theorem m1_hvm_hangs : ∀ f acc,
    hvmLoop mWrap (sortEntries [⟨0, 2, .data⟩]) f 0 acc = .err .diverge := by
  intro f
  induction f with
  | zero => intro acc; rfl
  | succ f ih => intro acc; simp only [hvmLoop]; exact ih _

theorem m1_countParts_hangs : ∀ f, loop mWrap.length (cpartStep mWrap) .ok f 0 0 = .err .diverge :=
  fun f => loop_stuck _ _ _ 0 (by decide) (· + 2147483648) (fun s => by
    simp [cpartStep, look, mWrap, Msg.dh?, Msg.sih, Msg.dih, Hd, vNew, oldJump, nPairs, u32, W]) f 0

theorem m1_countPayloads_hangs : ∀ f, loop mWrap.length (cpStep mWrap) .ok f 0 0 = .err .diverge :=
  fun f => loop_stuck _ _ _ 0 (by decide) (· + 2147483648) (fun s => by
    simp [cpStep, needDH, look, mWrap, Msg.dh?, Hd, vNew, oldJump, nPairs, u32, W]) f 0

theorem m1_route_hangs (consume copy : Bool) :
    ∀ f, loop mWrap.length (fwdStep mWrap consume copy (fun _ => true)) .ok f 0 [] = .err .diverge := by
  intro f
  apply loop_stuck _ _ _ 0 (by decide) (· ++ [(0, 0)])
  intro s
  cases consume <;> cases copy <;>
    simp [fwdStep, look, mWrap, Hd, P, Msg.dih, Msg.sih, Msg.dh?, Msg.dph, pNew, nPairs, u32, W]

theorem m1_clean_hangs : ∀ f, loop mWrap.length (cleanStep mWrap) .ok f 0 [] = .err .diverge :=
  fun f => loop_stuck _ _ _ 0 (by decide) (· ++ [(0, 0)]) (fun _ => rfl) f []

theorem m1_proxy_hangs (ch : DH → Bool) :
    ∀ f, loop mWrap.length (pxStep mWrap ch) .ok f 0 [] = .err .diverge := by
  intro f
  apply loop_stuck _ _ _ 0 (by decide) (fun out => if ch ⟨2147483648, 0, true⟩ then out ++ [(0, 0)] else out)
  intro s
  simp only [pxStep, look, mWrap, Msg.dh?, Hd]
  cases h : ch ⟨2147483648, 0, true⟩ <;> simp [h, Msg.dph, finalIndex, pNew, toInt, i32, u32, W, nPairs]

/-- The new-style twin, `sp = si = 2^32 - 1`: `mi += sp + 1` (uint32) adds 0 in
`count_parts` / `count_payloads` (DataModelViews.h:91, :42) and
`numberOfMessages = sp + 1 = 0` in the forwarding (DataProcessingHelpers.cxx:315,
:414); in the proxy `getFinalIndex` is `msgidx + 2^32`, which `int finalBlockIndex`
(:563) truncates to `msgidx`, and `msgidx -= 2` (:588) then `+= 2` lands on it again. `getInputTypes` rejects it (`std::nullopt`), so it
reaches the views only through a proxy. -/
def mWrapNew : List Msg := [Hd 4294967295 4294967295, P]

theorem m1n_rejected : getInputTypes mWrapNew = .ok none := by decide

theorem m1n_countParts_hangs : ∀ f, loop mWrapNew.length (cpartStep mWrapNew) .ok f 0 0 = .err .diverge :=
  fun f => loop_stuck _ _ _ 0 (by decide) (· + 1) (fun s => by
    simp [cpartStep, look, mWrapNew, Msg.dh?, Msg.sih, Msg.dih, Hd, vNew, newJump, u32, W]) f 0

theorem m1n_route_hangs : ∀ f,
    loop mWrapNew.length (fwdStep mWrapNew false false (fun _ => false)) .ok f 0 [] = .err .diverge :=
  fun f => loop_stuck _ _ _ 0 (by decide) id (fun _ => rfl) f []

theorem m1n_proxy_hangs : ∀ f, loop mWrapNew.length (pxStep mWrapNew (fun _ => true)) .ok f 0 [] = .err .diverge :=
  fun f => loop_stuck _ _ _ 0 (by decide) (· ++ [(0, 0)]) (fun _ => by
    simp [pxStep, look, mWrapNew, Hd, Msg.dh?, Msg.dph, finalIndex, pNew, toInt, i32, u32, W]) f []

/-- `get_dataref_indices` / `get_num_payloads` do not hang on it (their counter moves),
but every part is the same header: `get_header{5}` is message 0, and
`get_payload{0, 1}` reads message 2 of a 2-message span. -/
theorem m1n_dataref : loop mWrapNew.length (drStep mWrapNew 5 0) (fun _ => .err (.thrown .payloadNotFound)) 7 0 0
    = .ok (0, 1) := by decide

theorem m1n_payload_oob : getPayload mWrapNew 0 1 = .err (.oob 2) := by decide

/-! ## M2: a truncated block slips past `getInputTypes`' final check

`getInputTypes` checks `results.size() + nTotalPayloads == parts.Size()`
(DataProcessingDevice.cxx:2014). An Invalid entry (no DataProcessingHeader, a
payloadSize mismatch, or no DataHeader at an even position) adds 1 for 2 messages; a
new-style block whose payloads run past the end adds `sp + 1` for fewer messages and
is never bounds-checked (:1992-1996, unlike the old-style branch at :2003). The two
cancel, the parts are accepted, and `handleValidMessages` hands `relay` a raw pointer
`&parts.At(2)` with `nMessages = 3` (:2087-2088): `saveInSlot` moves its `messages[2]` (parts[4]), one
past the end of the `fParts` vector (DataRelayer.cxx:559-563), and the `onInsertion`
forwarding gets the same 3-message span (DataRelayer.cxx:540-543). At 0d267ec5d787
(#16330 merged) `saveInSlot` builds the same `nPayloads + 1` span and hands it to
`arena.appendToInput` (0d267ec5d787 DataRelayer.cxx:544-548), which moves the same messages. -/
def mComp : List Msg := [HnoDph 1 0, P, Hd 2 2, P]

theorem m2_accepted :
    getInputTypes mComp = .ok (some [⟨0, 2, .invalid⟩, ⟨2, 3, .data⟩]) := by decide

theorem m2_relay : hvm mComp [⟨0, 2, .invalid⟩, ⟨2, 3, .data⟩] = .ok [⟨2, 3, 2⟩] := by decide

theorem m2_relay_oob : (⟨2, 3, 2⟩ : Relay).reach = 5 ∧ mComp.length = 4 := by decide

/-- The same with a payloadSize mismatch and with a non-DataHeader message. -/
theorem m2_variants :
    getInputTypes [.hdr (.dh ⟨1, 0, false⟩) true, P, Hd 3 3, P, P] =
      .ok (some [⟨0, 0, .invalid⟩, ⟨2, 4, .data⟩]) ∧
    getInputTypes [P, P, Hd 2 2, P] = .ok (some [⟨0, 0, .invalid⟩, ⟨2, 3, .data⟩]) := by decide

/-- Once in the cache, the truncated cell is read out of range by the relayer's
`indicesGetter` (DataRelayer.cxx:224-225, :821-822 index `partial[idx][payloadIdx]`
unchecked); the DataProcessingDevice getter (:2274-2282) checks and yields a null
payload. -/
theorem m2_cell_relayer : (partRange [Hd 3 3, P] 1 >>= fun cs => cs.mapM (refRelayer [Hd 3 3, P]))
    = .err (.oob 2) := by decide

theorem m2_cell_dpd : (partRange [Hd 3 3, P] 1 >>= fun cs => cs.mapM (refDPD [Hd 3 3, P]))
    = .ok [(true, true), (true, false), (true, false)] := by decide

/-! ## M3: smaller out-of-range accesses -/

/-- An odd message count: `parts.At(pi + 1)` (DataProcessingDevice.cxx:1975) throws
`std::out_of_range`. -/
theorem m3_odd : getInputTypes [Hd 0 0] = .err (.atThrow 1) := by decide

/-- `routeForwardedMessages` on a truncated span: `messages[pi + 1]`
(DataProcessingHelpers.cxx:309) and `messages[ppi]` (:364, :372) are unchecked. -/
theorem m3_route : routeFwd [Hd 0 0] false true (fun _ => true) = .err (.oob 1) ∧
    routeFwd [Hd 2 2, P] false true (fun _ => true) = .err (.oob 2) := by decide

/-- `injectMissingData` reads the payload sizes up to `getFinalIndex` with no check
against `parts.Size()` (ExternalFairMQDeviceProxy.cxx:336-340); `dplModelAdaptor` checks
(:563-567) and skips the same block. -/
theorem m3_inject : injectMissing [Hd 2 0, P] (fun _ => true) = .err (.atThrow 3) ∧
    proxy [Hd 2 0, P] (fun _ => true) = .ok [] := by decide

/-- `injectMissingData` dereferences `dph` when the first DataHeader has no
DataProcessingHeader (:309, :319 `dph->startTime`), and calls `GetData()` on a null
message before its own null check (:282 vs :288). -/
theorem m3_inject_null : injectMissing [HnoDph 1 0, P] (fun _ => true) = .err (.nullDeref 0) ∧
    injectMissing [.null, P] (fun _ => true) = .err (.nullDeref 0) := by decide

/-- `o2DataModelAdaptor` treats every even message as a header and dereferences
`*dh` unchecked (:213-216): a new-style block makes it dereference null. -/
theorem m3_o2adaptor : o2Adaptor [Hd 2 2, P, P, Hd 0 0, P] = .err (.nullDeref 2) := by decide

/-- `get_pair` on a span that does not start at the first pair of an old-style block
returns indices past the end instead of throwing (DataModelViews.h:124-129). Only the
tests call `get_pair`. -/
theorem m3_get_pair : getPair [Hd 3 1, P, Hd 3 2, P] 2 = .ok (4, 5) := by decide

/-! ## M4: disagreements on well-formed input -/

/-- `InputSpan::getNofParts` is `count_payloads` for the span given to the data
processor (DataProcessingDevice.cxx:2292) but `count_parts` for the spans given to the
completion policy and the expiration checkers (DataRelayer.cxx:216, :813). For a
new-style block of N ≥ 2 payloads they differ (1 vs N) although `parts()` iterates the
same N refs in both; `InputRecord::getByPos(pos, part)` with `0 < part < N` throws
"Invalid message part index" (InputRecord.cxx:96-97) only on the relayer spans. -/
theorem m4_nofParts :
    countParts tNew3 = .ok 1 ∧ countPayloads tNew3 = .ok 3 ∧
    partRange tNew3 1 = .ok [(0, 1), (0, 2), (0, 3)] ∧ spec tNew3 ≠ none := by decide

/-- `cleanupRecord` (DataProcessingDevice.cxx:2375-2405) walks record *inputs* but skips
`splitPayloadParts - 1` of them after a new-style input, as if they were messages; the
other branch declares a new `size_t pi = pi + ...` (:2403) initialised from itself.
Only the `parts` signposts are affected. -/
theorem m4_cleanup :
    cleanupRecord [Hd 3 3, Hd 0 0, Hd 0 0, Hd 0 0] = [0, 3] ∧
    cleanupSpec [Hd 3 3, Hd 0 0, Hd 0 0, Hd 0 0] = [0, 1, 2, 3] := by decide

end DPL.Multipart
