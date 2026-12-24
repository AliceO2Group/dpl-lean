import DplLean.OutboundFindings

/-!
# The outbound theorems at the boundary of ktf's MT PR 2 (O2 #16365)

PR 2 is O2 #16365, head 91f193b9116c: eight commits on remote/dev 57bee18751eb. It is on dev:
merged unchanged (the same diffs, in the same order) as 22374fc96173, 3a41bb11ff47,
ed0fb97183ce, 92b25e499c29, 879d5923bd2a, fba72549e24a, 92b695f8031e and a1e17dc7cb07, in
remote/dev ed96b9425bee. Its `Framework/` differs from 91f193b9116c's only in the files of
#16360 and of ed96b9425bee, so the code cited below at 91f193b9116c is at the same lines on
dev, `Flags.pr2` are the flags of dev, and what holds at PR 2 holds on dev, up to
19515049bf52. **Historical since #16376** (MT PR 3, merged at 97ae25d428d9): dev then has
`keepPicked` (9e2b6ce72857, `validateSlot` keeps picked slots) and the `dispatchMutex`
(c00fec70e13d), but not the picked-slot skip of 9e532ddd7915 nor `asQueuer`; the flags of
that dev are not stated here. The `validateSlot` and dispatch citations below are of PR 2
(historical in citations.json).
Its first commit, the `OutboundQueue` (local 796807fa3586), is already on dev as
57bee18751eb ("add an ordered hand-off for outbound work"). The PR has the rest:
2433feb48511 (forwarding, local adc221a95ed0), 402894a461a4 (outputs, d5c35657da94),
56e9167ceef2 (oldest possible timeslice, 924f638fb56a), 69b76b63033e (the queues safe for
many threads, c04a874af982), 17df680d099c (end of stream, 970ff54cdb0d), 3c2e804df6fa
(`cas`, 683e8ebcb2df), 084ca6ad2731 (`hold` and `markFirst`, 02b4c4998837) and
91f193b9116c (the early dispatch, 6cda3f547ed0). Each is the same diff as the local commit
in parentheses, and 91f193b9116c has the tree of 6cda3f547ed0.

## The flags at the boundary (read in the C++ at 91f193b9116c)

* `hold`: `TimesliceIndex::updateOldestPossibleOutput` (TimesliceIndex.cxx:216-260 at
  91f193b9116c) lowers the result to the oldest of `mDispatching`, under
  `mDispatchingMutex`, after the slot scan. **Set.**
* `markFirst`: `getInputSpan` (DataProcessingDevice.cxx:2276-2304 at 91f193b9116c) calls
  `markAsDispatching({timeslice}, std::exchange(dispatching, {timeslice}))` before
  `relayer.completeSlot(slot, op)`. The batch ends with
  `markAsDispatching({INVALID}, dispatching)` (:2710). **Set.**
* `cas`: both `DataProcessingHelpers::sendOldestPossibleTimeframe` overloads
  (DataProcessingHelpers.cxx:179-193 and :195-207 at 91f193b9116c) check
  `oldestForChannel`, queue and drain (`doSendOldestPossibleTimeframe`, :157-177) and
  record, all under `outboundMutex`. **Set.**
* `asQueuer`: `OutboundItem` has no `dataProcessorId` (OutboundQueue.h:32-56 at
  91f193b9116c). `DataProcessingHelpers::drainOutbound(ref)` (:120-155) sends every item
  with the drainer's `FairMQDeviceProxy`, `DataSender` and `DeviceSpec`. **Not set.**
* `keepPicked`: `TimesliceIndex::validateSlot` (TimesliceIndex.cxx:191-203 at
  91f193b9116c) keeps only dirty slots. There is no `mPicked` (it comes with
  8237733a0738, after PR 2; on dev since #16376). **Not set.**
* `noRepick`: `getReadyToProcess` does not skip handed-out slots, and nothing serialises
  the streams of a processor. With `DPL_THREADPOOL_SIZE=N > 0` the device runs `doRun` on
  N pool streams (`uv_queue_work(..., run_callback, run_completion)`,
  DataProcessingDevice.cxx:1445-1451 at 91f193b9116c) as well as on the loop. There is no
  `dispatchMutex` (61e9fff9e543) and no picked-slot skip (9e532ddd7915); both come after
  PR 2. **Not set.**

So `Flags.pr2` has `hold`, `markFirst` and `cas` set, and `asQueuer`, `keepPicked` and
`noRepick` not set. The last two are not PR 2's subject, but `no_overtake` needs them.

## What holds at PR 2

* `fifo`, `sent_prefix`, `drain_terminates` and `sent_in_push_order` need no flag
  (`pr2_fifo`, `pr2_drain_terminates`).
* `ann_monotone` needs only `cas`, so it holds (`pr2_ann_monotone`,
  `pr2_ann_monotone_sent`).
* `no_overtake`, `no_overtake_sent` and `announced_le_pending` need `hold`, `markFirst`,
  `keepPicked` and `noRepick`. At PR 2 they hold for every run which never drops a picked
  slot and never hands one out again (`ReachG`: `pr2_no_overtake_guarded`,
  `pr2_announced_le_pending_guarded`). That includes every run with `DPL_THREADPOOL_SIZE`
  unset or 0, where the loop does everything in turn. With a pool they fail
  (`pr2_overtakes`): two traces send an announcement of 9 before data of timeslice 5.
  - `tKeep` (the window of 8237733a0738, one stream). A pool stream has picked slot 0
    (timeslice 5). The loop receives an oldest possible input of 9, and `validateSlot`
    invalidates the clean slot. The announcer sees no valid slot and nothing in
    `mDispatching`, and announces 9. Then the stream marks 5 and sends output of 5. In
    the C++ the slot's inputs were pruned, which is the loss 8237733a0738's message
    reports. So the output of 5 exists only if the task sends output for a dispatch whose
    inputs are gone. The announcement passing a dispatch in flight does not depend on
    that.
  - `tRepick` (the window of F1, two streams). Stream 1 is handed slot 0 again while
    stream 0 still has it. Stream 0 completes, sends and ends its batch. The announcer
    sees neither the slot nor a mark, and announces 9. Stream 1 then marks 5 and sends
    output of 5. F1's other consequences (Findings.lean) come on top: stream 1 may run a
    newer timeslice's inputs as 5.
* `drained_as_queuer` needs `asQueuer`, so it fails (`pr2_wrong_dp`). What that costs:
  `asQueuer` changes only whose services an item is attributed to. It never changes what
  is sent or in which order (`run_forget`, `pr2_same_items`). With one data processor per
  device, every stream and every drainer is data processor 0, and the attribution is
  right whatever the flag (`one_dp_drained_as_queuer`). At PR 2 a device always runs
  exactly one data processor: several per device come with 35f512436e7d ("run several
  data processors in one device"), after PR 2 and before 410a01e526cc. So at PR 2
  `asQueuer = false` costs nothing. 410a01e526cc is needed from 35f512436e7d on. There an
  item of data processor 1 drained by a thread of data processor 0 goes out through data
  processor 0's proxy (its channel index read in the wrong proxy), `DataSender` and spec.

## Drain granularity at PR 2

At 91f193b9116c, `drainOutbound` holds the recursive `outboundMutex` for the whole
`while (outbound.pop(item))` loop, as at the tip. A push which finds the queue full drains
under the same lock and pushes again (`queueOutbound`, :104-115). The second push cannot
fail: an item takes one pool slot, and the drain released them all. PR 2's
`doSendOldestPossibleTimeframe` queues and drains inside the caller's check-and-record,
as the tip's does. `sendEndOfStream` (:55-74) queues and drains.

In the model a drain pops one item (`Ev.drain`). A C++ drain is then a sequence of model
drains with no other step between them, and `Ev.ann` / `Ev.eos` followed by drains cover
the oldest possible and end-of-stream paths. The model has more interleavings than PR 2's
C++, as it has for the tip, so the drain granularity needs no adjustment.

After PR 2 these functions gain `forDataProcessor` (410a01e526cc), the timeline signposts
(3dd6000d946b) and the end of stream sent in process (7ad513a8588d). None of these
changes the order.

**In O2 #16376** (MT PR 3, merged as 828b3dec855a..97ae25d428d9) the commits of ktf's stack cited here are:
8237733a0738 → 9e2b6ce72857, 61e9fff9e543 → c00fec70e13d, 7ad513a8588d → 828b3dec855a. The
patches are the same; the analysis above stays at the revisions it names.
-/

namespace DPL.Outbound
open Sys

/-- The flags at the boundary of PR 2 (O2 #16365, head 91f193b9116c). -/
def Flags.pr2 : Flags := { asQueuer := false, keepPicked := false, noRepick := false }

theorem pr2_flags : Flags.pr2.hold = true ∧ Flags.pr2.markFirst = true ∧ Flags.pr2.cas = true ∧
    Flags.pr2.asQueuer = false ∧ Flags.pr2.keepPicked = false ∧ Flags.pr2.noRepick = false := by decide

/-! ## What holds at PR 2 without a guard -/

theorem pr2_fifo {s : Sys} (h : Reach s) : s.sent.map Prod.snd ++ s.queue = s.log := fifo h

theorem pr2_drain_terminates (d : Nat) (s : Sys) : ∃ s', drainN d s.queue.length s = some s' ∧
    s'.queue = [] ∧ s'.sent.map Prod.snd = s.sent.map Prod.snd ++ s.queue ∧ s'.log = s.log :=
  drain_terminates d s

/-- **683e8ebcb2df is in PR 2**: the values announced on a channel strictly increase. -/
theorem pr2_ann_monotone {s : Sys} (h : Reach s) (hf : s.f = Flags.pr2) : s.log.Pairwise MonoR :=
  ann_monotone h (by rw [hf]; rfl)

theorem pr2_ann_monotone_sent {s : Sys} (h : Reach s) (hf : s.f = Flags.pr2) :
    (s.sent.map Prod.snd).Pairwise MonoR := by
  have := pr2_ann_monotone h hf
  rw [← fifo h] at this
  exact (List.pairwise_append.mp this).1

/-! ## `no_overtake` at PR 2: with the guards of 8237733a0738 and the F1 fix, and not without -/

/-- The step neither drops nor hands out again a picked slot: what `keepPicked` and
`noRepick` forbid. -/
def Guarded (s : Sys) : Ev → Prop
  | .drop k => (s.slots k).picked = false
  | .pick _ k => (s.slots k).picked = false
  | _ => True

/-- The same state with both guards set. -/
def Sys.guard (s : Sys) : Sys := { s with f := { s.f with keepPicked := true, noRepick := true } }

/-- A guarded step is a step with the guards set. -/
theorem step_guard {s : Sys} {e : Ev} (hg : Guarded s e) : step s.guard e = (step s e).map Sys.guard := by
  cases e <;> simp only [Guarded] at hg <;> simp only [step] <;> (repeat' split) <;>
    first | rfl | (simp_all [Sys.guard, Sys.push]; done) | (simp_all [Sys.guard, Sys.push]; omega)

/-- Reachable by guarded steps only. -/
inductive ReachG : Sys → Prop
  | init {s} : Init s → ReachG s
  | step {s s' e} : ReachG s → Guarded s e → step s e = some s' → ReachG s'

theorem ReachG.reach {s : Sys} (h : ReachG s) : Reach s := by
  induction h with
  | init hi => exact .init hi
  | step _ _ hs ih => exact .step ih hs

theorem ReachG.guard {s : Sys} (h : ReachG s) : Reach s.guard := by
  induction h with
  | init hi => exact .init hi
  | step _ hg hs ih => exact .step ih (by rw [step_guard hg, hs]; rfl)

/-- **No overtaking at PR 2, for runs which never drop nor re-pick a picked slot** (for
example without a thread pool). -/
theorem pr2_no_overtake_guarded {s : Sys} (h : ReachG s) (hf : s.f = Flags.pr2) :
    (s.sent.map Prod.snd).Pairwise OrdR :=
  no_overtake_sent (s := s.guard) h.guard (by simp [Sys.guard, hf, Flags.pr2])
    (by simp [Sys.guard, hf, Flags.pr2]) rfl rfl

theorem pr2_announced_le_pending_guarded {s : Sys} (h : ReachG s) (hf : s.f = Flags.pr2) :
    ∀ it ∈ s.log, it.kind = .oldest →
      (∀ i, i < s.nStreams → (s.streams i).ph ≠ .idle → it.v ≤ (s.streams i).ts) ∧
      (∀ k, k < s.nSlots → (s.slots k).valid = true → it.v ≤ (s.slots k).ts) ∧ it.v ≤ s.oldestIn :=
  announced_le_pending (s := s.guard) h.guard (by simp [Sys.guard, hf, Flags.pr2])
    (by simp [Sys.guard, hf, Flags.pr2]) rfl rfl

def evKeep : List Ev :=
  [.relay 0 5, .pick 0 0, .upIn 9, .drop 0, .scan 0, .readD 0, .ann 0 0, .done 0,
   .mark 0, .free 0, .out 0 0, .fin 0, .drain 0, .drain 0]

/-- The window of 8237733a0738 at PR 2: the picked slot of 5 is dropped, 9 is announced,
and the data of 5 follows. -/
theorem tKeep_pr2 :
    sentOf ((mkSys Flags.pr2 1 1).run evKeep) =
      some [{ kind := .oldest, ch := 0, v := 9 }, { kind := .data, ch := 0, v := 5 }] := by decide

/-- At the tip the picked slot is not dropped. -/
theorem tKeep_current : (mkSys Flags.current 1 1).run evKeep = none := by decide

def evRepick : List Ev :=
  [.relay 0 5, .pick 0 0, .pick 1 0, .mark 0, .free 0, .out 0 0, .fin 0,
   .upIn 9, .scan 0, .readD 0, .ann 0 0, .done 0,
   .mark 1, .free 1, .out 1 0, .fin 1, .drain 0, .drain 0, .drain 0]

/-- The window of F1 at PR 2: stream 1 has slot 0 (timeslice 5) too, and has not marked
it when 9 is announced. -/
theorem tRepick_pr2 :
    sentOf ((mkSys Flags.pr2 1 2).run evRepick) =
      some [{ kind := .data, ch := 0, v := 5 }, { kind := .oldest, ch := 0, v := 9 },
        { kind := .data, ch := 0, v := 5 }] := by decide

/-- At the tip the second pick is not possible. -/
theorem tRepick_current : (mkSys Flags.current 1 2).run evRepick = none := by decide

theorem run_reach : ∀ (es : List Ev) (s s' : Sys), Reach s → s.run es = some s' → Reach s'
  | [], _, _, h, hr => by cases hr; exact h
  | e :: es, s, s', h, hr => by
    simp only [Sys.run] at hr
    cases hs : step s e with
    | none => rw [hs] at hr; cases hr
    | some s1 => rw [hs] at hr; exact run_reach es s1 s' (.step h hs) hr

theorem run_f : ∀ (es : List Ev) (s s' : Sys), s.run es = some s' → s'.f = s.f
  | [], _, _, hr => by cases hr; rfl
  | e :: es, s, s', hr => by
    simp only [Sys.run] at hr
    cases hs : step s e with
    | none => rw [hs] at hr; cases hr
    | some s1 => rw [hs] at hr; rw [run_f es s1 s' hr, step_f hs]

/-- So `no_overtake_sent` does not hold at PR 2's flags. -/
theorem pr2_overtakes : ∃ s, Reach s ∧ s.f = Flags.pr2 ∧ ¬ (s.sent.map Prod.snd).Pairwise OrdR := by
  cases ht : (mkSys Flags.pr2 1 1).run evKeep with
  | none => have := tKeep_pr2; rw [ht] at this; cases this
  | some s =>
    refine ⟨s, run_reach _ _ _ (.init (mkSys_init _ _ _ _)) ht, by rw [run_f _ _ _ ht]; rfl, fun hp => ?_⟩
    have h2 := tKeep_pr2
    rw [ht] at h2
    simp only [sentOf, Option.map_some, Option.some.injEq] at h2
    rw [h2] at hp
    have := List.rel_of_pairwise_cons hp (List.mem_singleton_self _) rfl rfl rfl
    simp at this

/-! ## `asQueuer` at PR 2: attribution only -/

/-- The same state as if `asQueuer` were set: every item sent is attributed to the data
processor which queued it. -/
def Sys.forget (s : Sys) : Sys :=
  { s with f := { s.f with asQueuer := true }, sent := s.sent.map fun p => (p.2.dp, p.2) }

theorem step_forget (s : Sys) (e : Ev) : step s.forget e = (step s e).map Sys.forget := by
  cases e <;> simp only [step] <;> (repeat' split) <;>
    first | rfl | (simp_all [Sys.forget, Sys.push]; done) | (simp_all [Sys.forget, Sys.push]; omega)

theorem run_forget : ∀ (es : List Ev) (s : Sys), s.forget.run es = (s.run es).map Sys.forget
  | [], _ => rfl
  | e :: es, s => by
    simp only [Sys.run, step_forget]
    cases step s e with
    | none => rfl
    | some s1 => exact run_forget es s1

/-- **Without 410a01e526cc only the attribution changes**: from a fresh device, the same
events with and without `asQueuer` reach the same states up to who sent each item. The
items sent, and their order, are the same. -/
theorem pr2_same_items (f : Flags) (n m : Nat) (dp : Nat → Nat) (es : List Ev) :
    ((mkSys f n m dp).run es).map Sys.forget = (mkSys { f with asQueuer := true } n m dp).run es ∧
    sentOf ((mkSys f n m dp).run es) = sentOf ((mkSys { f with asQueuer := true } n m dp).run es) := by
  have h : (mkSys { f with asQueuer := true } n m dp) = (mkSys f n m dp).forget := rfl
  refine ⟨by rw [h, run_forget], ?_⟩
  rw [h, run_forget]
  cases (mkSys f n m dp).run es with
  | none => rfl
  | some s => simp [sentOf, Sys.forget, Function.comp_def]

/-- Without 410a01e526cc the item of data processor 1 goes out as data processor 0's: the
trace of OutboundFindings, at PR 2's flags. (A device with two data processors does not
exist at PR 2.) -/
theorem pr2_wrong_dp :
    ((mkSys Flags.pr2 1 2 (fun i => i)).run evDp).map (fun s => s.sent) =
      some [(0, { kind := .data, ch := 0, v := 3, dp := 1 })] := by decide

/-- A device with one data processor: every stream is data processor 0, and so is every
thread which drains. -/
inductive Reach1 : Sys → Prop
  | init {s} : Init s → (∀ i, (s.streams i).dp = 0) → Reach1 s
  | step {s s' e} : Reach1 s → (∀ d, e = .drain d → d = 0) → step s e = some s' → Reach1 s'

theorem Reach1.reach {s : Sys} (h : Reach1 s) : Reach s := by
  induction h with
  | init hi _ => exact .init hi
  | step _ _ hs ih => exact .step ih hs

theorem upd_dp {g : Nat → St} {i : Nat} {x : St} (hx : x.dp = 0) (hg : ∀ j, (g j).dp = 0) :
    ∀ j, (upd g i x j).dp = 0 := by
  intro j; by_cases hj : j = i
  · subst hj; simp [upd, hx]
  · simp [upd, hj, hg j]

theorem reach1_dp {s : Sys} (h : Reach1 s) :
    (∀ i, (s.streams i).dp = 0) ∧ (∀ it ∈ s.queue, it.dp = 0) ∧ ∀ p ∈ s.sent, p.1 = 0 ∧ p.2.dp = 0 := by
  induction h with
  | init hi hd =>
    obtain ⟨_, _, _, _, hq, hs, _⟩ := hi
    exact ⟨hd, by simp [hq], by simp [hs]⟩
  | @step s s' e _ hd hs ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases e <;> simp only [step] at hs <;> (repeat' first | (split at hs) | (cases hs))
    all_goals refine ⟨?_, ?_, ?_⟩ <;> try dsimp only
    all_goals first
      | exact h1
      | exact h2
      | exact h3
      | exact upd_dp (by simp [h1]) h1
      | exact upd_dp (by simp [markSt, h1]) h1
      | (intro it hit
         simp only [Sys.push, List.mem_append, List.mem_singleton] at hit
         rcases hit with hit | rfl
         · exact h2 it hit
         · simp [h1])
      | (intro p hp
         simp only [Sys.push] at hp
         exact h3 p hp)
      | skip
    all_goals
      rename_i _ it0 _ hq _
      have h0 : it0.dp = 0 := h2 it0 (by rw [hq]; exact List.mem_cons_self ..)
      first
        | (intro x hx; exact h2 x (by rw [hq]; exact List.mem_cons_of_mem _ hx))
        | (intro p hp
           rcases List.mem_append.mp hp with hp | hp
           · exact h3 p hp
           · simp only [List.mem_singleton] at hp; subst hp
             simp [h0, hd _ rfl])

/-- **With one data processor per device the attribution is right whatever the flag**.
At PR 2 (`asQueuer` not set) every device runs one data processor, so every item goes out
with the services of the data processor which queued it. -/
theorem one_dp_drained_as_queuer {s : Sys} (h : Reach1 s) : ∀ p ∈ s.sent, p.1 = p.2.dp := by
  intro p hp
  obtain ⟨h1, h2⟩ := (reach1_dp h).2.2 p hp
  rw [h1, h2]

end DPL.Outbound
