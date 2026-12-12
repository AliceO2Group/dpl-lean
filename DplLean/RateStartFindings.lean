import DplLean.RateStart

/-!
# #16335: traces (kernel `decide`)

`deliver ss sc se sd` = the driver has these values for Σ timeslices-started, Σ
timeslice-offer-number-consumed, Σ timeslices-expired, timeslices-done (any values not
ahead of the truth) and runs `offerResources` (after #16324). Version `.after` throughout.
`fl cap` is `Flags.at6d11 true cap` (remote/dev 6d11296827de, before the G follow-up;
`fl cap (gfix := true)` is `Flags.current true cap`, remote/dev 0d267ec5d787); the
`.before` traces are historical (the C++ before #16335), the `.pr` ones use the current
driver.
-/

namespace DPL.RS
open DPL.RL

/-- #16334 applied, no G follow-up, eager reader blocked on shared memory at `cap`. -/
def fl (cap : Int) (gfix := false) : Flags := { q16334 := true, gfix := gfix, eager := true, cap := cap }

theorem fl_at6d11 (cap : Int) : fl cap = Flags.at6d11 true cap := rfl

theorem fl_current (cap : Int) : fl cap (gfix := true) = Flags.current true cap := rfl

def runR (w : Var) (L : Int) (f : Flags) (es : List REv) : Option RS :=
  (RS.init L).run .after w f L es

def obsR (s : RS) : Int × Int × List Int × Int := (s.inFlight, s.held, s.transit, s.expired)

/-! ## F2 over-offer → expiry, before the PR; the PR does not over-offer

`--timeframes-rate-limit 1`, shared memory for 1 timeframe in flight (`cap = 1`). The
driver sees the sink's done before the reader's started (stale `ss = 0`, F2). Before the
PR it offers twice more while a timeframe is in flight; the reader holds a timeslice it
cannot use, and it expires. -/
def f2x : List REv :=
  [.deliver 0 0 0 0, .recv, .read, .finish, .deliver 0 0 0 1, .recv, .read,
   .deliver 0 0 0 1, .recv]

theorem f2x_before : (runR .before 1 (fl 1) f2x).map obsR = some (1, 1, [], 0) := by decide
theorem f2x_before_expires :
    ((runR .before 1 (fl 1) (f2x ++ [.expire])).map obsR) = some (1, 0, [], 1) := by decide
/-- The PR on the same metrics: no second offer while the timeframe is in flight, so the
last `recv` has nothing to receive. -/
theorem f2x_pr : (runR .pr 1 (fl 1) f2x).isNone = true ∧
    (runR .pr 1 (fl 1) (f2x.take 8)).map obsR = some (1, 0, [], 0) := by decide

/-! ## F3: the free slot, fresh metrics, L = 2 -/

def f3r : List REv :=
  [.deliver 0 0 0 0, .deliver 0 0 0 0, .recv, .recv, .read, .read, .finish, .deliver 2 2 0 1]

theorem f3r_before : (runR .before 2 (fl 2) f3r).map obsR = some (1, 0, [], 0) := by decide
theorem f3r_pr : (runR .pr 2 (fl 2) f3r).map obsR = some (1, 0, [1], 0) := by decide
theorem f3r_fix : (runR .fixC 2 (fl 2) f3r).map obsR = some (1, 0, [1], 0) := by decide

/-! ## The model's `fix` (consumed-offer count) vs the PR -/

/-- G (#16334 residual): the reader reads with the consumer reporting 0. With fresh
metrics and nothing in flight, `fix` offers nothing for ever at L = 1 (its limit dropped
to L − 1); the PR offers. -/
def gTrace : List REv := [.deliver 0 0 0 0, .recv, .readG, .finish, .deliver 1 0 0 1]

theorem g_fix_stalls : (runR .fixC 1 (fl 2) gTrace).map (fun s => (obsR s, s.kF)) =
    some ((0, 0, [], 0), 1) := by decide
theorem g_pr_offers : (runR .pr 1 (fl 2) gTrace).map obsR = some (0, 0, [1], 0) := by decide
theorem g_gfix_blocks : (runR .fixC 1 (fl 2 (gfix := true)) gTrace).isNone = true := by decide

/-- `fix` is unsafe if the driver can see the reader's consumed count ahead of its
started count (here `sc = 1`, `ss = 0`). Not reachable with the real reader: started is
updated in the callback, consumed later in `run_completion`, both on the reader's one
websocket, so no flush carries a consumed value without the matching started. The PR
needs no such pairing (its budget has no started term). -/
def unpaired : List REv := [.deliver 0 0 0 0, .recv, .read, .deliver 0 1 0 0]

theorem unpaired_fix : (runR .fixC 1 (fl 2) unpaired).map obsR = some (1, 0, [1], 0) := by decide
theorem unpaired_pr : (runR .pr 1 (fl 2) unpaired).map obsR = some (1, 0, [], 0) := by decide

/-- The reader's last call consumes an offer without starting a timeframe: the PR counts
it outstanding for ever (`kS = 1`), but the reader has quit and gets no more offers. -/
def eosTrace : List REv := [.deliver 0 0 0 0, .recv, .eosCall, .deliver 0 1 0 0]

theorem eos_pr : (runR .pr 1 (fl 2) eosTrace).map (fun s => (s.kS, s.quit, s.transit)) =
    some (1, true, []) := by decide

end DPL.RS
