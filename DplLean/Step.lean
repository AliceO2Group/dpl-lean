import DplLean.Fold

/-!
# What a device step does to one data processor

`step_proc`: a device step changes at most one data processor, by one `PStep`.
This is the frame property the mux relies on: the members of a device share the
loop and the pool, but a step only ever touches the relayer, streams and
announcements of one of them (97dc04532b1e, ef3927d426bb, 227a3dc41bf2).
-/

namespace DPL

/-- The transitions of one data processor. -/
inductive PStep (p : Nat) : Proc → Proc → Prop where
  | relay {P : Proc} {r' : Relayer} {logs : List Log} {i t : Nat} :
      i < P.r.nIn → Device.dataOk P.r (P.r.chanOf i) t = true → P.r.relay p i t = some (r', logs) →
      PStep p P { P with r := r' }
  | oldest {P : Proc} {c t : Nat} :
      c < P.r.nCh → Device.oldestOk P.r c t = true → PStep p P { P with r := P.r.setOldest c t }
  | chanEos {P : Proc} {c : Nat} :
      PStep p P { P with r := { P.r with chanDone := upd P.r.chanDone c true } }
  | prune {P : Proc} : PStep p P { P with r := (P.r.prunePending p).1 }
  | redrop {P : Proc} : PStep p P { P with r := P.r.invalidateOld }
  | rescan {P : Proc} : PStep p P { P with r := P.r.rescan }
  | announce {P : Proc} {o : TS} {r' : Relayer} :
      o = P.r.oldestOut (P.streams.filterMap fun s => s.cur.map (·.ts)) → P.lastAnn < o →
      (r' = P.r ∨ r' = { P.r with nextTs := o }.rescan) →
      PStep p P { P with r := r', lastAnn := o }
  | pickNone {P : Proc} : P.r.getReady.2 = [] → PStep p P { P with r := P.r.getReady.1 }
  | pick {P : Proc} {s : Nat} :
      (P.reentrant = true ∨ P.streams = []) → (∀ st ∈ P.streams, st.id ≠ s) → P.r.getReady.2 ≠ [] →
      PStep p P { P with r := P.r.getReady.1, streams := P.streams ++ [⟨s, P.r.getReady.2, none⟩] }
  | complete {P : Proc} {s s' : Nat} {a : Action} {rest : List Action} {cur : Option Action} :
      P.streams.find? (·.id == s) = some ⟨s', a :: rest, cur⟩ →
      PStep p P { P with r := P.r.completeSlot a.slot a.op,
                         streams := P.streams.map fun st => if st.id = s then ⟨s, rest, some a⟩ else st }
  | finish {P : Proc} {s s' : Nat} {cur : Option Action} :
      P.streams.find? (·.id == s) = some ⟨s', [], cur⟩ →
      PStep p P { P with streams := P.streams.filter (·.id != s) }
  | skip {P : Proc} {o : TS} :
      P.r.nextTs < o → PStep p P { P with r := { P.r with nextTs := o }.rescan }
  | eos {P : Proc} :
      Device.allChanDone P.r = true → P.streams = [] → P.r.getReady.2 = [] →
      PStep p P { P with r := ((P.r.getReady.1.invalidateOld.prunePending p).1.clear p).1, eosDone := true }

namespace Device

@[simp] theorem setProc_procs (d : Device) (p : Nat) (P : Proc) : (d.setProc p P).procs = upd d.procs p P := rfl
@[simp] theorem setProc_nProcs (d : Device) (p : Nat) (P : Proc) : (d.setProc p P).nProcs = d.nProcs := rfl
@[simp] theorem emitOutput_procs (d : Device) (p : Nat) (a : Option Action) : (d.emitOutput p a).procs = d.procs := by
  unfold emitOutput; split
  · split <;> rfl
  · rfl
@[simp] theorem emitOutput_nProcs (d : Device) (p : Nat) (a : Option Action) : (d.emitOutput p a).nProcs = d.nProcs := by
  unfold emitOutput; split
  · split <;> rfl
  · rfl
@[simp] theorem setProc_serial (d : Device) (p : Nat) (P : Proc) : (d.setProc p P).serial = d.serial := rfl
@[simp] theorem emitOutput_serial (d : Device) (p : Nat) (a : Option Action) : (d.emitOutput p a).serial = d.serial := by
  unfold emitOutput; split
  · split <;> rfl
  · rfl
@[simp] theorem emit_serial (d : Device) (p : Nat) (it : Item) : (d.emit p it).serial = d.serial := rfl
@[simp] theorem emit_procs (d : Device) (p : Nat) (it : Item) : (d.emit p it).procs = d.procs := rfl
@[simp] theorem emit_nProcs (d : Device) (p : Nat) (it : Item) : (d.emit p it).nProcs = d.nProcs := rfl

/-- One processor changed by a `PStep`, or none. -/
def ProcChange (d d' : Device) : Prop :=
  d'.nProcs = d.nProcs ∧ d'.serial = d.serial ∧
  (d'.procs = d.procs ∨ ∃ q P', q < d.nProcs ∧ d'.procs = upd d.procs q P' ∧ PStep q (d.procs q) P' ∧
    -- a processor starts dispatching only by a pick, which in a serial device needs the others idle
    ((d.procs q).streams = [] → P'.streams ≠ [] → d.serial = true →
      ∀ q', q' < d.nProcs → q' ≠ q → (d.procs q').streams = []))

theorem doRelay_change {d d' : Device} {p i t : Nat} (h : d.doRelay p i t = some d') : ProcChange d d' := by
  simp only [doRelay] at h
  split at h
  · rename_i hc
    split at h
    · rename_i r' logs hr
      injection h with h; subst h
      exact ⟨rfl, rfl, Or.inr ⟨p, _, hc.1, rfl, PStep.relay hc.2.1 hc.2.2 hr, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem doOldest_change {d d' : Device} {p c t : Nat} (h : d.doOldest p c t = some d') : ProcChange d d' := by
  simp only [doOldest] at h
  split at h
  · rename_i hc; injection h with h; subst h
    exact ⟨rfl, rfl, Or.inr ⟨p, _, hc.1, rfl, PStep.oldest hc.2.1 hc.2.2, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
  · exact absurd h (by simp)

theorem doChanEos_change {d d' : Device} {p c : Nat} (h : d.doChanEos p c = some d') : ProcChange d d' := by
  simp only [doChanEos] at h
  split at h
  · rename_i hc; injection h with h; subst h
    exact ⟨rfl, rfl, Or.inr ⟨p, _, hc.1, rfl, PStep.chanEos, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
  · exact absurd h (by simp)

theorem step_change {d d' : Device} {e : Ev} (h : d.step e = some d') : ProcChange d d' := by
  cases e with
  | relay p i t => exact doRelay_change h
  | oldest p c t => exact doOldest_change h
  | chanEos p c => exact doChanEos_change h
  | prune p =>
    simp only [step] at h; split at h
    · rename_i hp; injection h with h; subst h
      exact ⟨rfl, rfl, Or.inr ⟨p, _, hp, rfl, PStep.prune, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
    · exact absurd h (by simp)
  | redrop p =>
    simp only [step] at h; split at h
    · rename_i hp; injection h with h; subst h
      exact ⟨rfl, rfl, Or.inr ⟨p, _, hp, rfl, PStep.redrop, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
    · exact absurd h (by simp)
  | rescan p =>
    simp only [step] at h; split at h
    · rename_i hp; injection h with h; subst h
      exact ⟨rfl, rfl, Or.inr ⟨p, _, hp, rfl, PStep.rescan, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
    · exact absurd h (by simp)
  | announce p =>
    simp only [step, doAnnounce] at h; split at h
    · rename_i hc; injection h with h; subst h
      refine ⟨rfl, rfl, Or.inr ⟨p, _, hc.1, rfl, PStep.announce rfl hc.2 ?_, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact absurd h (by simp)
  | pick p s =>
    simp only [step, doPick] at h; split at h
    · rename_i hc
      have hfree : ∀ st ∈ (d.procs p).streams, st.id ≠ s := by
        intro st hst hid
        have : d.busy s = true := by
          unfold busy; rw [List.any_eq_true]
          exact ⟨p, List.mem_range.mpr hc.1, List.any_eq_true.mpr ⟨st, hst, by simp [hid]⟩⟩
        rw [hc.2.2.1] at this; exact absurd this (by simp)
      split at h
      · injection h with h; subst h
        rename_i hnil
        exact ⟨rfl, rfl, Or.inr ⟨p, _, hc.1, rfl, PStep.pickNone hnil, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
      · rename_i hne
        injection h with h; subst h
        refine ⟨rfl, rfl, Or.inr ⟨p, _, hc.1, rfl, PStep.pick hc.2.2.2.1 hfree hne, ?_⟩⟩
        intro _ _ hser q' hq' hne'
        rcases hc.2.2.2.2 with h0 | h0
        · rw [hser] at h0; exact absurd h0 (by simp)
        · exact h0 q' hq' hne'
    · exact absurd h (by simp)
  | complete p s =>
    simp only [step, doComplete] at h
    split at h
    · rename_i s' a rest cur hf
      split at h
      · rename_i hp; injection h with h; subst h
        exact ⟨by simp, by simp, Or.inr ⟨p, _, hp, by simp, PStep.complete hf, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | finish p s =>
    simp only [step, doFinish] at h
    split at h
    · rename_i s' cur hf
      split at h
      · rename_i hp; injection h with h; subst h
        exact ⟨by simp, by simp, Or.inr ⟨p, _, hp, by simp, PStep.finish hf, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | skip p =>
    simp only [step, doSkip] at h
    split at h
    · split at h
      · rename_i hc; injection h with h; subst h
        exact ⟨rfl, rfl, Or.inr ⟨p, _, hc.1, rfl, PStep.skip hc.2.2.2, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | eos p =>
    simp only [step, doEos] at h
    split at h
    · rename_i hc; injection h with h; subst h
      exact ⟨by simp, by simp, Or.inr ⟨p, _, hc.1, by simp, PStep.eos hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2, (fun h1 h2 _ => absurd (by simp [h1]) h2)⟩⟩
    · exact absurd h (by simp)
  | deliver e =>
    simp only [step, doDeliver] at h
    split at h
    · split at h
      · rename_i E _ it rest _
        split at h
        · have h2 := doRelay_change h; exact h2
        · have h2 := doOldest_change h; exact h2
        · have h2 := doChanEos_change h; exact h2
      · exact absurd h (by simp)
    · exact absurd h (by simp)

/-- **No stealing between the members of a muxed device**: a step changes at most one
data processor, and only by one of its own transitions. -/
theorem step_proc {d d' : Device} {e : Ev} (h : d.step e = some d') (p : Nat) :
    d'.procs p = d.procs p ∨ PStep p (d.procs p) (d'.procs p) := by
  obtain ⟨_, _, hc | ⟨q, P', _, hq, hs, _⟩⟩ := step_change h
  · left; rw [hc]
  · by_cases hpq : p = q
    · subst hpq; right; rw [hq]; simpa using hs
    · left; rw [hq, upd_ne _ _ hpq]

theorem step_nProcs {d d' : Device} {e : Ev} (h : d.step e = some d') : d'.nProcs = d.nProcs :=
  (step_change h).1

end Device
end DPL
