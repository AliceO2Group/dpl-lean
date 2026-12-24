import DplLean.OutboundOrder

/-!
# Outbound queue: what breaks without each commit (traces checked by `decide`)

Each trace runs `step` from a fresh device. With the flags of the stack tip
(`Flags.current`) the same events either give an order which `no_overtake` /
`ann_monotone` allow, or are not possible.

* `t43` (without 02b4c4998837, `hold := false`): a stream has freed slot 5 and not
  yet queued its outputs; the oldest possible input moves to 9; an announcer reads
  no valid slot and announces 9; then the data of 5 is queued and goes out after
  it. Downstream drops it as too old. This is the race of the commit message.
* `tLate` (`markFirst := false`, i.e. `markAsDispatching` after `completeSlot` in
  `getInputSpan`): the same with the hold in place, in the window between freeing
  the slot and marking the dispatch. The comment "Before the slot is freed: the loop
  must never see it free and this unset" is load-bearing.
* `tCas` (without 683e8ebcb2df, `cas := false`): two announcers, one holding 7 and one
  9, both pass the unlocked check `oldestForChannel < v`; 9 goes out, then 7, and
  `oldestForChannel` ends at 7 (so 8 and 9 can be announced again later).
* `tDp` (without 410a01e526cc, `asQueuer := false`): the item queued by data
  processor 1 is sent with the services (proxy, DataSender) of data processor 0,
  which drains it.

Without 8237733a0738 (`keepPicked`) and without the F1 fix (`noRepick`): `tKeep_pr2`,
`tRepick_pr2` in OutboundPR2.lean, at the flags of PR 2.

**In O2 #16376** (MT PR 3, merged as 828b3dec855a..97ae25d428d9) the commits of ktf's stack cited here are:
8237733a0738 → 9e2b6ce72857. The patches are the same; the analysis above stays at the revisions
it names.
-/

namespace DPL.Outbound

/-- A fresh device with the given flags; stream `i` belongs to data processor `dp i`. -/
def mkSys (f : Flags) (nSlots nStreams : Nat) (dp : Nat → Nat := fun _ => 0) : Sys where
  f := f
  nSlots := nSlots
  nStreams := nStreams
  oldestIn := 0
  slots := fun _ => {}
  streams := fun i => { dp := dp i }
  anns := fun _ => .idle
  lastSent := fun _ => 0
  queue := []
  sent := []
  log := []

theorem mkSys_init (f : Flags) (n m : Nat) (dp : Nat → Nat) : Init (mkSys f n m dp) :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

def sentOf (o : Option Sys) : Option (List Item) := o.map fun s => s.sent.map Prod.snd

def ev43 : List Ev :=
  [.relay 0 5, .pick 0 0, .mark 0, .free 0, .upIn 9, .scan 0, .readD 0, .ann 0 0, .done 0,
   .out 0 0, .fin 0, .drain 0, .drain 0]

def t43 : Option Sys := (mkSys { hold := false } 1 1).run ev43

/-- Without the hold: the announcement of 9 goes out before the data of timeslice 5. -/
theorem t43_overtakes :
    sentOf t43 = some [{ kind := .oldest, ch := 0, v := 9 }, { kind := .data, ch := 0, v := 5 }] := by decide

/-- With it (the stack tip): the announcer is held at 5, the dispatch in flight. -/
theorem t43_current :
    sentOf ((mkSys Flags.current 1 1).run ev43) =
      some [{ kind := .oldest, ch := 0, v := 5 }, { kind := .data, ch := 0, v := 5 }] := by decide

def evLate : List Ev :=
  [.relay 0 5, .pick 0 0, .free 0, .upIn 9, .scan 0, .readD 0, .ann 0 0, .done 0,
   .mark 0, .out 0 0, .fin 0, .drain 0, .drain 0]

def tLate : Option Sys := (mkSys { markFirst := false } 1 1).run evLate

/-- Freeing the slot before marking the dispatch reopens the window. -/
theorem tLate_overtakes :
    sentOf tLate = some [{ kind := .oldest, ch := 0, v := 9 }, { kind := .data, ch := 0, v := 5 }] := by decide

/-- At the stack tip `completeSlot` cannot come before the mark. -/
theorem tLate_current : (mkSys Flags.current 1 1).run evLate = none := by decide

def evCas : List Ev :=
  [.upIn 7, .scan 0, .readD 0, .upIn 9, .scan 1, .readD 1,
   .check 0 0, .check 1 0, .pushA 1, .setA 1, .pushA 0, .setA 0, .drain 0, .drain 0]

def tCas : Option Sys := (mkSys { cas := false } 0 0).run evCas

/-- Without 683e8ebcb2df: 9 then 7 on channel 0, and the record ends at 7. -/
theorem tCas_backwards :
    sentOf tCas = some [{ kind := .oldest, ch := 0, v := 9 }, { kind := .oldest, ch := 0, v := 7 }] ∧
    tCas.map (fun s => s.lastSent 0) = some 7 := by decide

/-- With it, the holder of 7 finds 9 recorded and sends nothing. -/
theorem tCas_current :
    (mkSys Flags.current 0 0).run [.upIn 7, .scan 0, .readD 0, .upIn 9, .scan 1, .readD 1, .ann 1 0, .ann 0 0] = none ∧
    sentOf ((mkSys Flags.current 0 0).run [.upIn 7, .scan 0, .readD 0, .upIn 9, .scan 1, .readD 1, .ann 1 0,
      .done 0, .drain 0]) = some [{ kind := .oldest, ch := 0, v := 9 }] := by decide

def evDp : List Ev := [.relay 0 3, .pick 1 0, .mark 1, .free 1, .out 1 0, .drain 0]

/-- Without 410a01e526cc the item of data processor 1 goes out as data processor 0's. -/
theorem tDp_wrong_dp :
    ((mkSys { asQueuer := false } 1 2 (fun i => i)).run evDp).map (fun s => s.sent) =
      some [(0, { kind := .data, ch := 0, v := 3, dp := 1 })] ∧
    ((mkSys Flags.current 1 2 (fun i => i)).run evDp).map (fun s => s.sent) =
      some [(1, { kind := .data, ch := 0, v := 3, dp := 1 })] := by decide

/-! The theorems at the stack tip, for the record. -/

theorem current_no_overtake {s : Sys} (h : Reach s) (hf : s.f = Flags.current) :
    (s.sent.map Prod.snd).Pairwise OrdR :=
  no_overtake_sent h (by rw [hf]; rfl) (by rw [hf]; rfl) (by rw [hf]; rfl) (by rw [hf]; rfl)

theorem current_ann_monotone {s : Sys} (h : Reach s) (hf : s.f = Flags.current) :
    (s.sent.map Prod.snd).Pairwise MonoR := by
  have := ann_monotone h (by rw [hf]; rfl)
  rw [← fifo h] at this
  exact (List.pairwise_append.mp this).1

theorem current_drained_as_queuer {s : Sys} (h : Reach s) (hf : s.f = Flags.current) :
    ∀ p ∈ s.sent, p.1 = p.2.dp :=
  drained_as_queuer h (by rw [hf]; rfl)

end DPL.Outbound
