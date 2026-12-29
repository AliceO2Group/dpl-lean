# dpl-lean: a Lean 4 model of the O2 Data Processing Layer

A formal model, in [Lean 4](https://lean-lang.org), of how DPL (the O2 Data Processing
Layer, [AliceO2Group/AliceO2](https://github.com/AliceO2Group/AliceO2) `Framework/`)
relays, schedules and routes messages, with machine-checked proofs of its properties and
kernel-checked traces of the bugs it found.

It covers:

- **relaying and scheduling**: `DataRelayer` / `TimesliceIndex` slots, completion policies,
  `getReadyToProcess`, the oldest-possible-timeslice protocol, end of stream and its drain;
- **multithreading and muxing**: several streams per device, reentrant / per-stream
  processors, several data processors in one device (serial or not);
- **the SlotArena** that stores relayed messages, and its cost;
- **rate limiting** of the AOD reader: the driver's `offerResources`, the timeslice and
  shared-memory offers, the metrics it reads back;
- **quota**: `ComputingQuotaEvaluator` (`updateOffers`, `selectOffer`, consumers,
  `handleExpired`, `dispose`);
- **multipart layout**: how a FairMQ multipart is split into header/payload blocks, in the
  device, the views, forwarding and the proxies, and the header-stack walk;
- **the data model and routing**: `DataHeader`, `InputSpec`/`OutputSpec`,
  `DataDescriptorMatcher`, the query parser, routing to a relayer slot, topology building,
  lifetimes (timers, enumerations);
- **analysis index building and table slicing**: `IndexBuilder::materialize` and its
  Single/Slice/Array builders over chunked Arrow columns, the slicing cache (sorted and
  unsorted), `sliceBy`/`sliceByCached`, `GroupSlicer`, with costs; and two open pull
  requests that rework slicing (#16281, #15867), checked against dev's slicing spec.

The model is **written by hand** from the C++. It is not extracted from it, and nothing
forces it to follow O2. Every element carries a citation of the C++ it models
(`DataRelayer.cxx:540-567`, `ComputingQuotaEvaluator::dispose`, ...). The
[drift checker](#keeping-the-model-honest-the-drift-check) recomputes a fingerprint of each
cited piece of code every night and tells which modules must be re-read when O2 changes.

No Mathlib, and no `sorry`.

## Module map

Relaying and scheduling (multithreading, mux):

| module | content |
|---|---|
| `Basic` | list helpers (`upd`, `findIdx`, `optMin`) |
| `Model` | slots, relayer, processors, device; the 14 events and `Device.step` |
| `Fold` | one pass of `getReadyToProcess` |
| `Step` | a device step changes one processor by one `PStep` (no stealing in a mux) |
| `Invariants` | oldest-input monotonicity; picked actions match their slots |
| `Reach` | reachable states and the main safety theorems |
| `Complete` | consumeWhenAll: nothing complete is dropped at end of stream |
| `Drain` | the end-of-stream drain terminates |
| `Scenarios` | replays of the C++ unit tests (`#guard`) |
| `Findings` | F1: traces of the reentrant / per-stream double pick |
| `EventLoop` | liveness of `Run()`'s loop with a libuv pool, in libuv's phase order (clear, `uv__io_poll` completions, timers, inline dispatch): dev before #16376 loses every timer fire and never sleeps (`dev_starves`, `never_idle`); the guard (dbc84df08a89; in #16376 9f222b4cd67e) alone still loses them under steady data (`guard_loses`); the fix (b0c31e2d24a0; in #16376 c03d6903d7fb) sees every fire exactly once for any pool size, guard or not (`fix_live`, `fix_every_fire`, `fix_at_most_once`) and changes nothing at pool 0 (`pool0_same`); b30c2125d579's metrics flush timer is a wake-up, never a fire: all of it holds for any flush pattern (`iter_fired_src`, `iter_flush_same`, `iter_flush_wake`) |
| `Shutdown` | Stop, SIGTERM/SIGINT, quit and end of stream with pool work in flight, at O2 6d5fac0a9646 (`DPL_THREADPOOL_SIZE>0`, any number of streams): `Run` leaves only with no stream running, so no pool thread nor uv completion outlives the services (`exit_all_free`, `torn_no_pool`); once the transition expired every interleaving reaches the teardown, in at most `measure` steps (`progress`, `step_dec`, `run_bound`); at the teardown everything relayed was dispatched and sent, or dropped and reported by `DataRelayer::clear` (`stop_outputs`); finding F-Stop-EoS: a pool dispatch ending during the housekeeping's end-of-stream drain broadcasts the end of stream before the EndOfStream callbacks' outputs (`tEos_dev`, `dev_eos_not_last`); with the broadcast left to the housekeeping the end of stream goes last, once (`fix_eos_last`); with the computing quota (`QuotaClaim`'s offers, `trivialTask`, `QS`): a device without driver offers (all but the AOD reader) has one offer, offer 0, held by its stream until the completion, so one stream runs at a time and the housekeeping never overlaps a pool dispatch (`quota_one_stream`, `quota_hk_alone`), and F-Stop-EoS is unreachable at dev (`quota_eos_last`); with one more offer it is reached (`qtEos_drv`, `drv_eos_not_last`); every quota run is a `Sys` run, so the results above hold under the quota (`qreach_reach`, `q_stop_outputs`, `q_fix_eos_last`, `qprogress`, `q_dec`) |

ktf's multithreading stack (O2 b3a495d5ee98, 31 commits on remote/dev 73f2b83c8f62: ae4d36d2fb3d rebased; rebased again
since as f52f9a0cc06f on 57bee18751eb, same tree; the modules cite the b3a495d5ee98 hashes). Its root
#16342 (e0117406d359) and PR 1, #16359 (the `CompletedSlots` hand-off, 9ea9593f8437 and f70f73558d58), are merged, and
so is the `OutboundQueue` (796807fa3586, as 57bee18751eb). PR 2, O2 #16365 (head 91f193b9116c: the rest of
796807fa3586..6cda3f547ed0, i.e. the queue's users, `hold`, `markFirst`, `cas`), is merged unchanged too (remote/dev
ed96b9425bee); the rest of the stack (`asQueuer`,
picked slots, the `dispatchMutex`, reentrant streams with the F-EoS fix) is not on `dev`. `Outbound` says which part is
where, `OutboundPR2` which theorems hold at PR 2, i.e. on `dev`:

| module | content |
|---|---|
| `Outbound` | the outbound queue, its producers (streams, announcers, EoS) and drain, at lock granularity; FIFO, exactly once, drain terminates, drained as the queuer |
| `OutboundOrder` | `no_overtake` (an oldest possible announcement never overtakes data of an older timeslice on its channel; needs `hold`, `markFirst`, `keepPicked`, `noRepick`; safety only: it says that an announcement never comes too early, not that it comes, see `FrameLimit` and `FrameLimitProofs`), `announced_le_pending`, `ann_monotone` (needs `cas`) |
| `OutboundFindings` | what breaks without 02b4c4998837, the mark before `completeSlot`, 683e8ebcb2df, 410a01e526cc |
| `OutboundPR2` | the theorems at PR 2 (#16365, `Flags.pr2`: `hold`, `markFirst`, `cas`; not `asQueuer`, `keepPicked`, `noRepick`): `fifo`, `drain_terminates`, `ann_monotone` hold; `no_overtake` holds for runs which never drop nor re-pick a picked slot (`pr2_no_overtake_guarded`: e.g. without a pool) and fails with a pool (`tKeep_pr2`, `tRepick_pr2`, `pr2_overtakes`); `asQueuer` changes only the attribution (`pr2_same_items`), which is right with one data processor per device (`one_dp_drained_as_queuer`), the only case at PR 2 |
| `FrameLimit` | a source limited by `--timeframes-rate-limit` and the dummy sink, at O2 6d5fac0a9646 and with the two fixes of #16410: traces which stop on dev without a pool (`stall_dev`, L = 1), with only the first fix and a pool (`stall_fix1_pool`, `stall_fix1_pool2`, L = 1 and 2), and with both fixes without a pool when a second input channel of the sink ends first (`stall_two_inputs`, `stall_two_inputs2`; also without the hold, `stall_two_inputs_noHold`). The third change, `callbackAtEos`, is not in the PR |
| `FrameLimitProofs` | the same model for every number of timeframes, limit and interleaving: every run is finite (`terminates`) and ends only with everything sent and processed: one channel and both fixes, any L ≥ 1, pool or not (`live_one`, all reported too); two channels with a pool, or without one if the DomainInfoUpdated callback is also called when a channel completes (`live_two`; the last report may then be the other source's, `report_other`); never more than L in flight (`inflight_le`, `unfinished_le`), L reached with the first fix (`unfinished_reached`), at most L - 1 without it and without a pool once a timeframe was counted (`unfinished_hold`; false with a pool, `hold_pool_reaches`); no announcement overtakes data (`no_overtake`); `lastTimeslice` is never ahead of what the sink reported, one channel (`last_reported`); with a pool, dev and the first fix alone stop at L = 3 too (`stall_pool3`) |
| `EosReentrant` | the end-of-stream drain with a reentrant processor; traces F-EoS-a/b and the fix |
| `EosReentrantProofs` | the fix: nothing pending dropped, nothing after the EoS; consumeWhenAll drops only incomplete slots; the drain terminates |
| `Ordered` | ordered consumption (`consumeWhenAllOrdered`) with a pool, one input channel, `K` slots: before 107d99854bf1 (stack up to 4a999118bc03) `nextTimeslice` moves only when an announcement arrives, so a dispatch holding the oldest possible output while the announcements come in leaves it on a timeslice which never exists and the slots fill with `Retry` (`pre_hang`: K = 2, all slots full, none consumable, no step enabled, the end of stream held by backpressure, with an upstream announcing past every timeslice); with 107d99854bf1's end-of-iteration announce (in #16376: ff9dca5c9788) every run under `Progress` consumes exactly what upstream sent, in order (`fix_live`, `fix_every_slot`, `fix_no_deadlock`, `step_dec`), provided upstream announces past each timeslice after its data (`fix_needs_announcements`) |
| `OrderedRace` | 08df34fb24f5's release of ordered slots behind `nextTimeslice` (in #16376: 38ca3b1fb042, after the race fix f6936991a5b5) and the lane-gap reports (`skipTimeslices` / `consumeTimeslice`): the release never fires on a one-input ordered device, race or not (`no_discard`); sequentially consistent, every `data got dropped` report is a real gap (`sc_reports_sound`); the loop's unlocked `advanceNextTimeslice` racing the pool's `nextTimeslice++` reports a consumed timeslice as dropped with nothing lost (`race_false_report`), the signature of the ordered-consumer `CRITICAL`s at 08df34fb24f5 and the tip |
| `OrderedPR3` | MT PR 3, O2 #16376 (merged), at 38ca3b1fb042 (its 10th commit) with f6936991a5b5's `nextTimesliceMutex`: the policy's check-and-consume and the load/max/store/skip of `advanceNextTimeslice` (including the end-of-stream skip) are each atomic, the computation of `O` is not. Every run maps onto a `race = false` run of `OrderedRace` (`refine_race_free`), so the release never fires and every report is a real gap (`pr3_no_discard`, `pr3_reports_sound`), and onto `Ordered`'s `Ver.fix` (`pr3_live`, `pr3_no_deadlock`); `pr3_all` states them together. Assumes the device is not `isFirstInTopology` (`postForwarding`'s unlocked write). `race_next_back`: before the fix `nextTimeslice` moves back onto a consumed timeslice, which no `Ordered` step does (`ordered_next_mono`) |
| `OrderedLeadGap` | at #16376's 38ca3b1fb042 `orderedCompletionPolicyActive` gates `advanceNextTimeslice` (`OrderedPR3.Gate`): with a leading gap `g ≥ 1`, `K` slots and more than `K` data timeslices from the best upstream, the device reaches a dead state with every slot full, nothing consumed and the end of stream unread (`leadgap_hang`; found by code reading; 97ae25d428d9's message reports test_ConsumeWhenAllOrderedGapAtHeadPool hanging every time without it). Fix (a) advance before the policy ran, or (b) the flag set at init (#16376's 97ae25d428d9): `pr3_all` holds (`leadgap_fixed_always`, `leadgap_fixed_atInit`); (b) makes the flag constant (`atInit_flag_constant`) |
| `OrderedGap` | a6e1048abcd7's "never processed" warning of `DataRelayer::clear` (`NeverProcessed`) with incomplete slots and dirty flags: reachable without ff9dca5c9788's drop-and-announce on the folded AtTail test's shape (`pre_never_processed`), never at #16376's 38ca3b1fb042 for an upstream announcing past each data timeslice before the end of stream (`pr3_never_processed`, `pr3_gap_trace`) |

The rest of ktf's stack, grafted on remote/dev 6d5fac0a9646 (tip 8c3946c6e9a1, not on `dev`; cited at 8c3946c6e9a1):

| module | content |
|---|---|
| `CondCache` | the CCDB object cache with several streams: 3d4214a1d9a9's guard (every move one critical section of `cache.mutex`) and eeecd3a51338's retire / `use()` / `reuse` epochs. No use-after-free, no double free, no leak (`no_uaf`, `freed_nodup`, `no_leak`); each dispatch gets the object of its own timeslice when an address identifies a payload (`consistent`, `AddrOK`); every object announced once, to the processor which deserialised it (`announced`); retired objects `≤ epoch − oldest start`, none when idle (`retired_bound`, `retired_empty`), not bounded by the streams (`ce_unbounded`, `unbounded n`: 2 streams, any `n`). Traces: an address reused on a path (dev's behaviour, `ce_aba_path`) or, through `reuse`, across paths while a long dispatch keeps the record (`ce_aba_cross`, `aba_cross_needs_overlap`); a throw after `retire` destroys the entry's object twice or hands it out destroyed (`ce_throw_double_free`, `ce_throw_uaf`; also on dev); a member of a shared device gets an object its `finaliseCCDB` never saw (`ce_shared_member`: the cache is the device's, the callback the member's); the unguarded lookup deserialises twice and leaks (`ce_unguarded`) |
| `MuxNet` | several data processors per device (51eaeadccbbb, adf0fc9c0859, f877ec44e0e7, 9d4cb517c597) on `ReadPressNet`'s workflow: edges inside a device handed over through an inbox and parked, never waiting; a parked sender not run; the serial lock; one outbound queue per device whose blocked head freezes the device. With convex groups (`Conv`: no path between two members leaves the device) every dead state is the end and every progressing run finishes, for any `serial`, thread pool and inbox (`mux_dead_final`, `mux_live`); without, `P → A → B → C` with `A`, `C` in one device deadlocks (`ce_nonconvex`, `ce_nonconvex_dead`; `muxDevices` accepts the group). Memory: `≤ cap` between devices, `≤ icap + S + 1` on an edge inside one (`edge_bound`); `conv_AB`, `ab_final`, `ab_parked` |

SlotArena and cost:

| module | content |
|---|---|
| `Arena` | the SlotArena at message level and its invariant (no lookup of a held part throws); the d02b8fc3be05 layout (historical) |
| `ArenaFindings` | the `processDanglingInputs` assert reading a stale span (historical, fixed before the merge) |
| `ArenaNull` | a null first message in `processDanglingInputs` is unreachable |
| `Cost` | cost semantics (allocations, moves, copies) of the arena vs the vector cache (both historical) |
| `CostFindings` | cost of the picked-slot skip, `consumeExisting` (indexed, and since #16340 one walk: `ceWalk_linear`, `ceWalk_vs_fix`), `offerResources` |
| `CostFix1`, `CostFix2` | the two fixes: geometric growth and the capacity hint; per-cell slack. The quadratic terms go away |
| `CostResource` | 828b3dec855a, the bottom of MT PR 3 (#16376; first analysed as 4f5a3758460a): a `ChannelResource` per header and per `ContainerRefObject`: +1 malloc and +1 free of 16 B per header whatever the payload and the messages in flight (`header_overhead`), 0 before once the shared map is warm (`shared_steady`, at most `2k` in a whole run, `shared_total_from_empty`), `min v 2` per `ContainerRefObject` whose vector allocates `v` buffers (`cro_after`); per second at `R` messages of `P` parts: `R·P` (`perSecond`, `at50k`), time as a parameter (`overheadNs_eq`) |
| `CostRate` | what bounds the message rate of a producer → consumer workflow at #16376's 38ca3b1fb042 (measured on the drafts' a97fe427eff4), with the stage costs as parameters, filled from measurements in `Measured`: CPU bound `n·max sP sC` for any schedule (`throughput_cpu`), window bound (`finish_window`), both reached (`sw_closed`, `pE_le`), shared-lock bound (`lock_bound`); the candidate fixes (`fix_drain`, `fix_announce`, `fix_both`, `fix_preproc`, `decouple_gain`); rescost sanity: 15.8 kHz is not CPU-bound (`free_pipe_faster`), stop-and-wait fits (`sw_cores`, `parts_fit`) |
| `ArenaCurrent` | the merged SlotArena (#16330 with both fixes): invariant, lookups, dangling check, expiry assert, cost |
| `ViewWalk` | walking the parts of a message span once (`walk_parts`, #16340, merged) |
| `IndexFind` | the cursor search of the AOD index builders |

Analysis index building and slicing:

| module | content |
|---|---|
| `Chunked` | `ChunkedArrayIterator::valueAt` over chunks of any lengths; the fixed `prevChunk` reads the right row (`valueAt_fix`, `reads_fix`), the old one does not (`old_wrong_row`) |
| `IndexBuild` | `IndexBuilder::materialize` with several sources, Sparse/Exclusive, Single/Slice/Array builders, persistent across DFs; `materialize_spec` (fixed builder correct under `validateOrder` preconditions); `ArrayBuilder::reset` empties the builder (A1); `SliceBuilder` with a value in separate blocks (A2) and its fix `sliceFix` |
| `Slicing` | `validateOrder` (sound), the sorted and unsorted slicing caches, `sliceBy`/`sliceByCached` (plain, filtered), `GroupSlicer` and its `starts` cursor; `sorted_spec`, `unsorted_spec`, `groupSlicer_sorted_spec`; `groups[-1]` (B1), SmallGroups empty filter (B2) |
| `SlicingPR` | #16281 (head 9aec8575152d) and #15867 (head f6944f8dc25c) against `Slicing`: equivalences with their preconditions, and the first difference (P1) |
| `SlicingCost` | costs of the index-builder searches (linear, galloping: `gallop_eq` and where it is wrong), `SliceBuilder::fill`, `ArrayBuilder::find`, the slicing caches (dev's `Θ(N·K)` unsorted build vs #15867), per-call lookups (#16281), per-group work |

Rate limiting and quota:

| module | content |
|---|---|
| `RateLimit` | the driver's `offerResources` (before/after #16324) and the timeslice system `TS` |
| `RateFindings` | traces: stall, limit exceeded (F2), double counting (F3) |
| `Quota` | `ComputingQuotaEvaluator` at offer level (before/after #16334, and with the G fix) |
| `QuotaFindings` | timeslices lost in `dispose`, and what each loss does to the driver |
| `QuotaClaim` | #16394 (cb38f82c6641, merged as 10e621402a6d; dev's evaluator): the evaluator with several streams (pool), offers claimed only on `enough`: every user is a running stream (`pr16394_owned`), timeslices and bytes conserved on dev and with it (`claim_conserves`), any stream expires everything when none runs (`pr16394_drain`); B1/G/G2 gone with #16394 alone |
| `RateStart` | #16335 (offerConsumed = timeslices started) in a refined driver model `RS` |
| `RateStartFindings` | traces for #16335 |
| `RateShm` | the shared-memory limit as a system on dev (10e621402a6d, no pool): in use + held + in transit `Q < s·(L+1) + (E − aL)`, `E − aL` the bytes created beyond their charge that the driver had not seen at its last offer, any staleness (`shm_bound`, `shm_inUse_bound`; also with a pool's split send/charge); per DF, with #16394's claim of `R` = 100 MB, `R·Q < Dmax·(s·(L+1) + g)` (`shm_bound_D`; `Dmax ≤ R`: `shm_bound_small`): not "L plus one DF" but `L·Dmax/R` (`overshoot`, charged as `QuotaClaim` does: `agree_overshoot`) |
| `ReadPress` | the fix being written for the pool's relay-ahead (readermem: with `DPL_THREADPOOL_SIZE` `doPrepare` relays into up to `pipelineLength` = 64 slots, so FairMQ backpressure never reaches the AOD reader): stop reading while `K` slots wait, with channels as FIFO sockets of capacity `cap`, producers that block, fan-in, `S` streams. Every step decreases a measure, so liveness is the absence of dead states (`live_of_no_deadlock`). Stopping all channels (a) or all but heads that match an open slot (b), counting ready slots, deadlocks exactly when dev does (`stop_dead_dev`); channels in one order never deadlock, any variant (`mono_live`); per-channel stops deadlock with producers in different orders (`ce_perChan`, `ce_perChanMatch`); counting complete slots deadlocks `consumeWhenAllOrdered` (`ce_ordered`). (a) keeps at most `K` complete slots (`stopAll_complete_le`), `cap + K + S` DFs on a reader → consumer edge (`single_bound`); (b) does not (`mem_stopMatch`). Recommended: (a), counting ready slots |
| `ReadPressNet` | `ReadPress`'s gate (a) on every device of a workflow: a DAG of devices (topological order) connected by FIFO channels of capacity `cap`, sources emitting every timeslice in any order, producers blocking while any output channel is full (fan-out), an end-of-stream marker per channel behind the data and the end-of-stream drain. With `slots ≥ N` every reachable dead state is the end — every timeslice dispatched everywhere, every end of stream received and propagated — gated or not, end of stream gated or exempt, for chains, fan-out, fan-in and the diamond with branches in any order (`net_dead_final`: reverse topological induction, consumers drain so producers finish so their gates open, then forward); for the gated network the hypothesis is only that dev's relayer never waits (`net_dead_final_noWait`); every move decreases a measure (`net_live`). Where the relayer must wait dev deadlocks too (`ce_slots`). No control-message exemption needed for liveness. Memory: per device `\|ins\|·cap + K + incomplete + S` (`device_bound`), per single-input edge `cap + K + S` (`edge_bound`), a producer with `F` consumers `F·(cap + K + S)` (`fanout_bound`), above the reader quota from about 7 consumers |
| `MetricsGate` | O2 b30c2125d579 (local commit on dev 6d5fac0a9646, not on `dev`): one time gate for every write to the driver (`preLoop` + `flushPending` at most once per `DPL_METRICS_FLUSH_INTERVAL_MS`, busy or waiting, plus streaming changes; a one-shot timer wakes a waiting loop which skipped; a final flush after the loop), with ticks, the interval `I`, libuv's ms loop time (`M` ticks per ms) and bodies of at most `B` ticks. Rate: at most `(b − a)/I + 1` timed writes in any window, one per streaming change, one final, whatever the wake-ups (timers, sockets, offers, `uv_async` from `tell`), only notifyDeviceState and the handshake ungated (`rate_bound`). No lost values: a queued value is pending at no tick past `t + I + 1 ms + B` (`live_bound`), time always advances (`time_progress`); end of stream and Stop flush everything (`change_flushes`, `exit_flushes`). The timer can fire up to 1 ms before `last + I` and re-arms once (`early_fire`). Of the abstraction only: a value queued by another thread without a wake-up waits for the next wake-up (`silent_stuck`); no DPL path does that (the process-monitoring thread's metrics go through `tell`, which wakes the loop). The reader's quota sees idle consumers within `I + 1 ms + B` and is held back by at most that window's consumption (`quota_no_deadlock`, `quota_held_back`) |
| `Current` | **the code on O2 `dev` today**, see below |
| `CurrentComplete` | #16342: every slot completion goes through `DataRelayer::completeSlot`; no behaviour change |
| `CompletedSlots` | #16359, #16365: `getInputSpan`'s round trip through the processor's `CompletedSlots` (`SlotPool` free ring, spinning x9 calls); the queue is idle between calls, every call gets its own arena (`getInputSpanDev_eq`, `runDev_eq`); a full queue (unreachable) drops or swaps arenas (`tFull`, `tBehind`, `tZero`) |

Multipart layout:

| module | content |
|---|---|
| `Multipart` | messages, the layout spec, the generic block loop |
| `MultipartViews` | the `DataModelViews.h` copies of the block arithmetic |
| `MultipartDevice` | the device, forwarding and proxy copies |
| `MultipartAgree`, `MultipartAgreeDevice` | all copies agree on well-formed input |
| `MultipartFindings` | M1-M4: inputs on which a copy hangs, reads out of range or disagrees |
| `MultipartStack` | the header-stack walk `get<T>` (M5); since #16350 bounded by the buffer (`getTB`: `getTB_stack`, `zero_size_throws`, `big_size_bounded`, `getTB_total`) |
| `MultipartFix` | a validated ingress that rules out M1-M3 |

Data model and routing:

| module | content |
|---|---|
| `DataModel` | headers, specs, matcher trees, `DataDescriptorMatcher::match`, DataSpecUtils |
| `Matching` | matching laws: a concrete matcher is field equality, a type matcher ignores the subspec; `extractMatcherInfo` as revised by O2 #16343 (order independent, error iff unsatisfiable) |
| `QueryParse` | `DataDescriptorQueryBuilder::parse` and the `!` finding (Q1) |
| `ControlParse` | O2 #16399: `parseControl` with prefix checks gives the same match, command and argument as the four regexes for every input (`parse_eq`); the `table-bytes` metric name is unchanged (`metric_eq`) |
| `MatchFix` | the matcher fixes M1, M3, M4: no null dereference, type match and `includes` only lose wrong answers |
| `IncludesPR` | O2 #16360 (M3 on the walker of #16343; on dev since ed96b9425bee): `includes` before it is unsound with a negated left query, the PR's is sound for left trees without Not and right trees without wildcards (`pr_sound`); still unsound with a left `Not` or a right `ContextRef` field (U1, U2), needlessly incomplete for wildcards and negated queries (I1, I2) |
| `Routing` | from a header stack to a relayer slot; real headers only take model steps |
| `Topology` | `WorkflowHelpers::constructGraph`: every input is fed |
| `Lifetime` | expiration handlers; the oldest-possible contract of timers and enumerations |
| `LifetimeFix` | the L2/L3 fixes: timers keep the contract without `didReceiveData`, one slot per timeslice |
| `RoutingCost` | matcher calls per relay, and a faster lookup with the same answer |
| `Variables` | `VariableContext` in full and matchers with `ContextRef` variables: a failed match leaves nothing behind; `relay_var` (the relayer's choice per slot with shared variables); findings V1-V6 |
| `RouteOrder` | the unstable edge sort that orders a device's routes: which overlaps make routing depend on the tie order; the shadowed-input check and the hashed lookup under reordering; findings O1, O2; the fix (total key: `sortKD_perm`, `pick_fixed`, `pick_fixed_old`, `pick_fixed_decl`, `fixed_checked`, `tie_fixed`) |

## `Current`: the model of O2 `dev`

Most modules analysed a pull request with a *before* and an *after* version. Those
versions are kept (marked historical). `Current.lean` selects the versions that are on
O2 `dev` at **`10e621402a6d`** (#16394 merged), the revision pinned in `citations.json`:
`RL.Version.current` (#16324), `Quota.Version.current` (#16334 and #16338; `dispose` and
`handleExpired`), `QuotaClaim.Var.current` (#16394: `selectOffer` claims only on `enough`;
`Quota`'s `selLoop` is historical),
`RS.Var.current` (#16335), `RS.Flags.current` (#16334, #16338), `Arena.kCurrent` (#16333),
`Data.Query.parseFixed` (#16339) and the SlotArena of #16330 (`ArenaCurrent`:
`CostFix2.sappend` with the `CostFix1` capacity hint), and #16342, where every dispatch
completes its slot through `DataRelayer::completeSlot(slot, op)` (`CurrentComplete`).
Since e0117406d359 the fixes of seven findings are merged too, each as analysed:
`extractMatcherInfo` (#16343: `Data.extractFix`), the enumeration's L3 (#16346:
`Life.enumCallF`), the matcher's M4 (#16352: `Data.evalFix`), the hashed route lookup
(#16353: `RC.fastRoute`, = the scan by `fast_eq`), the multipart ingress (#16354:
`Multipart.getInputTypesFix`), the deterministic edge sort (#16351, O1: `RO.sortKD`), and
PR 1 of ktf's MT stack (#16359: the `CompletedSlots` round trip in `getInputSpan`,
`CompletedSlots`). Since 73f2b83c8f62 dev gained MT PR 2 (#16365: the `OutboundQueue` and its users;
`Outbound` with `Flags.pr2`, and the `SlotPool` behind `CompletedSlots`), #16360 (M1 and M3:
`Data.matchITFix`, `Data.Inc.includesV true`) and the shadowed-input check (ed96b9425bee:
`RO.Tie.shadowedPairs`). Since 19515049bf52: #16340 (`ViewWalk`), #16350 (`MultipartStack`)
and MT PR 3 (#16376, merged as 828b3dec855a..97ae25d428d9: `EventLoop`'s `fixCfg true`,
`OrderedPR3` with `Gate.atInit`, `CostResource`, `Model`'s picked slots; `EventLoop`'s
`Code.dev` and `Flags.pr2` are now historical). Since 10e621402a6d: #16394 (`QuotaClaim`),
#16395 (the split-part header lookups pass the part size: no model change, `MultipartStack.getTB`)
and #16396 (AOD writer, not modelled). `Current.lean` has
the table. It restates the main guarantees for
that code:

- **The rate limit holds**: timeframes in flight + offers held + offers in transit ≤ the
  limit L, whatever the order and staleness of the metrics the driver sees
  (`current_ts_safe`).
- **The budget is exact**: with fresh metrics, what the driver can offer is
  L − in flight − held − transit − k, where k counts timeslices lost on the way
  (`current_fresh_budget`, `current_offered_bound`).
- **Freed slots are re-offered**: a callback offers a timeslice whenever that budget is
  positive (`current_offers_freed`), and the reader never stalls for ever
  (`current_no_stall`): losses can lower the effective limit to 1, never to 0 while the
  reader runs (`current_kS_lt`).
- **No timeslice offer expires** while the reader runs, for a reader that reads as soon as
  it can and enough shared memory (`current_no_expiry`).
- **`dispose` keeps what the reader holds** (`current_dispose_keeps`), and consuming
  existing inputs keeps every payload (`current_consumeExisting_wf`).
- **No timeslice is lost** while the reader runs, now that #16338 (`handleExpired` forgets
  the user of an expired offer) is merged: k = 0 and every read takes exactly one
  timeslice (`current_no_loss`, `WithG.withG_started`, `current_g2_none`).
- **The SlotArena invariant** (every cell is whole header/payload groups, cells and their
  slack do not overlap) is kept by every relayer operation (`current_arena_inv`), so every
  lookup of a held part succeeds (`current_lookups_total`), `processDanglingInputs` never
  reads a null first message (`current_dangling_never_null`), and the expiry asserts pass
  (`current_expire_assert_ok`).
- **The arena's cost**: at most 17 moves per message relayed, in any arrival order
  (`current_moves_le`; 34·K·P for K×P interleaved, `current_interleaved_moves`), and in
  steady state no allocation while relaying (`current_steady_no_alloc`): a timeslice
  costs the 2 allocations of handing the previous one out, whatever K and P
  (`current_timeslice_allocs`). The bound of the per-cell slack holds for any starting
  capacity, and the capacity hint only chooses it: that is how the two fixes compose.
- **#16342 changes nothing**: `completeSlot` is the device's old choice, Consume and
  Discard consume all and every other op consumes the existing inputs (`completeSlot_eq`,
  `scompleteSlot_eq`), so `getInputSpan` hands out and leaves behind the same arenas as at
  0d267ec5d787 (`getInputSpan_eq`); the arena theorems hold for the operations of `dev`
  with completion through `completeSlot` (`current_arena_inv_D`, `current_lookups_total_D`,
  `current_dangling_never_null_D`). The merged `completeSlot` is the one of ktf's stack at
  296e1c06bedb that `Relayer.completeSlot` models (without the stack tip's timeslice check).
- **#16359's round trip changes nothing either**: on `dev` the arena goes through the
  processor's `CompletedSlots` (push, then pop at once, under `completedSlotsMutex`)
  before the action gets it. With the x9 inbox modelled as its ring and the free stack as
  in the C++, the queue is idle between calls, so the push never fails and the pop
  returns the arena just pushed: every call gets the arena it completed and the slot
  keeps the same, as at 0d267ec5d787 (`getInputSpanDev_eq`, `runDev_eq`, `runRT_fresh`:
  nothing lost, duplicated or handed to another call). With asserts off, a full or
  non-empty queue would drop the call's arena or hand over another's (`tFull`, `tBehind`,
  `tZero`); that is unreachable on `dev`.

The relaying theorems (`Reach`, `Complete`, `Drain`) are stated for the model of
`Model.lean`, and `Routing.hreach_reach` carries them to devices driven by real header
stacks:

- a device step changes one data processor only (`step_proc`), and serial mux members
  never dispatch at the same time (`serial_exclusive`);
- the oldest possible input never decreases (`oldestIn_monotone`);
- a non-reentrant processor completes exactly the slot it picked, with the timeslice it
  picked it with (`complete_matches`);
- nothing is dispatched after end of stream (`no_dispatch_after_eos`), and the announced
  oldest possible output never overtakes a pending dispatch (`announce_never_overtakes`);
- consumeWhenAll drops only incomplete slots at end of stream (`eos_drops_only_incomplete`),
  and the drain stops within nSlots+1 rounds (`drain_terminates`).

## Findings

Bugs the model found, each with a trace checked by the Lean kernel (`decide` / `#guard`).
Pull request states as of 2026-12-14 (`gh pr view`); #16340 and #16350 as of 2026-12-17, #16376 (merged) as of 2026-12-24, #16394 (merged) as of 2026-12-25.

| finding | module | O2 status |
|---|---|---|
| The offer loop starts from the budget of the previous metrics snapshot; the reader can stall | `RateLimit`, `RateFindings` | fixed, #16324 (merged) |
| F2: the limit is exceeded when the sink's "done" is seen before the reader's "started" | `RateFindings`, `RateStart` | fixed, #16335 (merged) |
| F3: timeframes in flight are counted twice, so the reader is under-offered | `RateFindings`, `RateStart` | fixed, #16335 (merged) |
| SHM: the memory limit charges a read what its select claimed (`R` = 100 MB), not the DF: with DFs larger than `R` the bytes in use reach `(Dmax/R)·(L + 1 MB)` plus the excess the driver had not seen, with every metric fresh (L = 200 MB, 350 MB DFs: 700 MB, `overshoot`); the tight bound is `shm_bound_D`. The refinement of the charge by `QuotaClaim` is open (module doc) | `RateShm` | not fixed on `dev` (by design: the claim is 100 MB whatever the DF) |
| B1/B2: `dispose` drops the timeslices left in an offer; L losses stop the reader for ever | `Quota`, `QuotaFindings` | fixed, #16334 (merged) |
| G/G2: an expired offer keeps its user; a consumer takes −1 from it, or two timeslices for one timeframe | `QuotaFindings`, `Current` | fixed, #16338 (merged) |
| S1: with `DPL_THREADPOOL_SIZE>0` a failed select leaves its offers owned by a stream that may never run again: no other stream can use them nor expire them (`dev_ghost_owner`, `dev_stranded`, `livelock_dev`); the AOD reader livelocked at one timeframe per 10 s expiry. No leak: they stay held (`claim_conserves`) | `QuotaClaim` | fixed, #16394 (merged as 10e621402a6d, 2026-12-25): claim on `enough` (`pr16394_owned`, `livelock_pr`, `livelock_pr_drain`) |
| `consumeExistingInputsForTimeslice` keeps only payload 0 of a multi-payload part | `ArenaNull`, `Arena` | fixed, #16333 (merged) |
| SlotArena in the relayer: an assert reads a span taken before the append ("Payload not found" with asserts on) | `ArenaFindings`, `ArenaCurrent` | fixed in #16330 before the merge (merged) |
| SlotArena: exact first-arrival reserve, K² moves per timeslice for K inputs; interleaved arrivals relocate | `Cost`, `CostFix1`, `CostFix2`, `ArenaCurrent` | fixed in #16330 before the merge (merged; both fixes folded in) |
| Q1: in a query, a `!` anywhere later in the string negates the current subspec | `QueryParse` | fixed, #16339 (merged) |
| F1: a reentrant / per-stream processor can pick a slot another stream has picked and not completed | `Findings` | the labels are not on `dev`; the `dispatchMutex` (61e9fff9e543, MT stack) is since #16376 (merged as c00fec70e13d), so on `dev` every processor is the harmless non-reentrant case; before it, with `DPL_THREADPOOL_SIZE>0` the pool streams dispatched one processor concurrently on `dev` and at PR 2 (#16365), the reentrant case (read in the C++, not traced on `dev`; 61e9fff9e543's probe saw no overlap in the Framework tests); the ordering consequence at PR 2 is `OutboundPR2.tRepick_pr2`; fixed on the stack (9e532ddd7915, 61e9fff9e543; the `dispatchMutex` is on `dev` as c00fec70e13d, the picked-slot skip of 9e532ddd7915 is not) |
| F-EoS: a reentrant processor's end-of-stream drain ends while another stream still has a Process in flight: the Consume which that slot then needs is dropped silently at `clear()` (a), and a pool dispatch queued earlier can send its output after the end of stream (b) | `EosReentrant` | never on `dev`: it was on ktf's old MT stack tip ae4d36d2fb3d; the fix, modelled and proved in `EosReentrantProofs` (O2 85d371b220bc), is folded into 9e532ddd7915 of the rebased stack (b3a495d5ee98, after PR 2), which brings the reentrant streams |
| M1: `splitPayloadParts = 2^31` hangs the receiver; M2: a truncated block passes the final check and `relay` reads past the parts; M3: out-of-range reads and null dereferences on malformed input | `MultipartFindings` | fixed, #16354 (merged as 22b846f5a206); `getInputTypes` as fixed is `MultipartFix`, the checks it adds to forwarding and the proxy are not modelled |
| M4: `getNofParts` counts payloads in one span and parts in another; `cleanupRecord` skips inputs | `MultipartFindings` | not fixed on `dev` |
| M5: a header with `headerSize = 0` and the next flag makes `get<T>` loop | `MultipartStack` | fixed, #16350 (merged): it throws instead (`zero_size_throws`); with the length passed (`handleData`) a `headerSize` past the buffer throws too (`big_size_bounded`) |
| R0/T1: overlapping inputs are accepted; the first route wins and the other input starves | `Routing`, `Topology` | not fixed on `dev` |
| L2: before any data, a timer firing twice in one microsecond announces a lower oldest possible timeslice; L3: an enumeration with `repetitions > 1` puts one timeslice into two slots | `Lifetime` | L3 fixed, #16346 (merged as 168289c32bf3, `LifetimeFix.enumCallF`); L2 not fixed on `dev`, a fix is modelled in `LifetimeFix` |
| V1: inputs sharing a `ContextRef` variable never meet in a slot (o2DummyPopulatorWorkflow's `TS1`/`TS2`: every description and subspec opens its own slot) | `Variables` | not fixed on `dev`; one test workflow |
| V2-V6: a match without a timeslice commits its bindings into an invalid slot for ever; a variable used at two types or at positions 12-15 constrains wrongly; 20 pending updates overflow `mUpdates[16]`; an exception leaves pending updates in the slot | `Variables` | not fixed on `dev`; latent (no builder makes such trees) |
| O1: two overlapping inputs fed by two outputs of one producer have the same sort key: `std::sort` decides which one wins (with the shadowed-input check (ed96b9425bee): whether the topology is rejected) | `RouteOrder` | fixed, #16351 (fb85e77a02c9, merged as 73f2b83c8f62) |
| O2: an input fed only by a forward from its own consumer passes the shadowed-input check (ed96b9425bee) and starves | `RouteOrder` | not fixed on `dev` |
| R1, R2, L1, L4, matcher M1-M5, T2: smaller data-model issues (see the module docs) | `Routing`, `Lifetime`, `Matching` | mostly latent; matcher M4 fixed, #16352 (merged as f28ca846483c), and `extractMatcherInfo` (c), #16343 (merged as 0c22ed2a901e); the rest not fixed on `dev`; fixes of M1, M3 modelled in `MatchFix` (both are #16360, open: `IncludesPR`) |
| #16360 (on dev): a left `Op::Not` is no error since #16343, so `includes(TST/A/Not(1), TST/A/1)` stays true (U1); a right `ContextRef` field compares as the default (NIL, INVALID_DESC, 0), so `includes(TST/A/0, TST/A/<ref>)` is true (U2, also on `dev`); `InputSpec{DataOrigin}` includes nothing with a description (I1, also on `dev`); a negated query includes nothing, itself included (I2, new) | `IncludesPR` | U1, U2 latent (no builder makes a Not; U2 with builders needs a NIL / INVALID_DESC literal); I2 duplicates a repeated negated `DataSampling` path |
| The index builders' cursor search misses a key 6 or more rows ahead | `IndexFind` | not fixed at the pinned revision; fixed by ktf's local aeaf24271700 (`IndexBuild.materialize_spec`) |
| `ChunkedArrayIterator::prevChunk` subtracts the length of the chunk it leaves: wrong rows with chunks of unequal length | `Chunked` | not fixed on `dev`; fixed by aeaf24271700 |
| A1: `ArrayBuilder::reset` clears `mValues`/`mIndices` right after `preFind` fills them: from the second DF, `*Multi` index tables (`MatchedBCCollisionsSparseMulti`/`ExclusiveMulti`) are empty | `IndexBuild` | not fixed on `dev` |
| A2: `SliceBuilder` offsets are wrong when a value (e.g. `-1`) occurs in two separate blocks of the source column | `IndexBuild` | not fixed; fix modelled (`sliceFix`) |
| B1: `SliceInfoUnsortedPtr::getSliceFor(-1)` reads `groups[-1]` | `Slicing` | not fixed on `dev`; fixed by #15867 (open) |
| B2: a `SmallGroups` argument whose filter selects no row in a DF hands every group all its rows, unfiltered | `Slicing` | not fixed on `dev` nor in #16281 |
| P1 (#15867, open): a table sliced sorted by one device and unsorted by another gets one slice-info table; one device reads it with the wrong layout | `SlicingPR` | open PR |
| Galloping would be `O(log d)` per jump but is wrong with `-1` rows between non-negative ones | `SlicingCost` | design note |
| `consumeExisting` walks headers O(parts²) (pre-existing, not a regression) | `CostFindings`, `ViewWalk` | fixed, #16340 (merged): one header read per part (`ceWalk_linear`, `walk_reads`) |
| TP: with `DPL_THREADPOOL_SIZE>0`, `firedTimers` is cleared at the top of every iteration and pool completions run in `uv__io_poll`, before the timers of the same `uv_run`: no expiration handler ever sees a timer fire (timer-driven producers never run), and each empty dispatch wakes the loop again (it never sleeps) | `EventLoop` | fixed, #16376 (merged; dev 97ae25d428d9 is `fixCfg true`): the guard (ktf's dbc84df08a89, MT stack; merged as 9f222b4cd67e) alone hides it only when nothing is dirty (`guard_loses`); the fix, merged as c03d6903d7fb (first as b0c31e2d24a0: `timer_fired` consumes the fire, cleared once at `Run()` start), does not stop the spin without the guard |
| F-Stop-EoS: with two or more pool streams, a dispatch which ends while the loop's `doHousekeeping` is in its end-of-stream drain sees EndOfStreaming and broadcasts the end of stream from the pool thread (`tryDispatchComputation`, DataProcessingDevice.cxx:2777-2785 at 6d5fac0a9646); the EndOfStream callbacks' outputs, and any timeslice the drain still dispatches, go out after it, then a second end of stream. Needs a dispatch made ready by the housekeeping's own first pick: `consumeWhenAllOrdered` (`Retry` until in order) | `Shutdown` | **unreachable at dev** for every device but the AOD reader: the computing quota gives it one offer, offer 0, held by the running stream until its completion (ComputingQuotaEvaluator.cxx:39-46, :150-154, :203-206; `quota_eos_last`), as eosfix's runs showed (no failure in 300+ runs); reachable with a second offer (`drv_eos_not_last`): only the reader gets driver offers, and it is a source; on ktf's stack (8c3946c6e9a1) only reentrant processors share offer 0 (3cccb061e95f), and they do not broadcast from the pool. Fix modelled (`Sys.fix`: `doRun` passes `drainingAtEndOfStream = true`, or the broadcast goes; `fix_eos_last`), not needed on `dev`; found by code reading |

Checked and found safe on ktf's MT stack: through the outbound queue, with any number of
streams and announcing threads, an oldest possible announcement never goes out before
data of an older timeslice on its channel (`no_overtake`), and the values announced on a
channel strictly increase (`ann_monotone`); each needs its commit (`OutboundFindings`).
At PR 2 (#16365, on dev from ed96b9425bee to 19515049bf52) alone, `ann_monotone` and the FIFO hold, and `no_overtake` holds without a
thread pool. With `DPL_THREADPOOL_SIZE>0` it does not: PR 2 has neither 8237733a0738 (a
picked slot is not dropped; #16376's 9e2b6ce72857) nor the F1 fix and `dispatchMutex` (no
second stream gets a picked slot; the `dispatchMutex` is #16376's c00fec70e13d), and
either window lets an announcement pass a dispatch in flight
(`tKeep_pr2`, `tRepick_pr2`). Without 410a01e526cc (`asQueuer`) an item is drained with
the drainer's services; that changes nothing while a device runs one data processor, which
is all PR 2 has (several per device come with 35f512436e7d, after it). Since #16376 (97ae25d428d9) `dev`
has 8237733a0738 (as 9e2b6ce72857) and the `dispatchMutex` (as c00fec70e13d), not the F1
skip nor 410a01e526cc; no theorem here states the flags of that `dev`.

Checked and found safe: a null first message in `processDanglingInputs` is unreachable
(`dangling_never_null`), with the arena and with the vector cache, and on the merged
arena (`current_dangling_never_null`).

## Assumptions and what is not modelled

- Concurrency is an interleaving of steps, one per relayer critical section.
- One pipelining lane; the outbound queue is reduced to in-order in-process edges.
- Not modelled: payload contents, FairMQ itself, timers as a clock (expiry is
  non-deterministic), conditions and sporadic inputs, backpressure policies other than
  `Wait`, the `CompletionOrder` re-sort, several AOD readers, cpu/memory offers.
- The upstream contract (per channel, the oldest possible timeslice does not decrease and
  no data arrives older than it) is a precondition of each step; the C++ only logs it.
- The driver model takes any stale metric values the devices may have published, in any
  order; expiry is over-approximated ("only while the reader is blocked").
- Routing: `relay_std` (Routing) covers the matchers without variables, `relay_var`
  (Variables) every chain with `ContextRef` variables 1-11 used at one type (all the
  builders make, and the relayer's `fromConcreteMatcher`); other trees are covered by the
  stateful `relayC`, not by a closed form.
  Route order: any order the unstable edge sort may produce (`RouteOrder`); the
  standard library's actual tie order is not modelled.
- Open obligations are listed in the module docs, e.g. a simulation of the quota evaluator
  `Quota.Q` into the driver model `RS`.

### Lesson: prove the abstraction

`RateLimit` first modelled what the reader holds as one integer, and a read as "held − 1".
That silently assumed that a computation removes exactly the timeslice it reports. It was
written down under "not modelled" ("coalescing preserves the sums"), and that statement is
even true (`updateOffers_spec`), but it was used as if it were the lemma that mattered,
and the bug (#16334) lived exactly in the gap: `dispose` decided on shared memory only,
validity is per offer, and a `user` mark outlives the select that set it. The rule since:
when a component is replaced by an abstraction α, state α(step c) = abstract_step(α c) as a
theorem and prove it against a concrete model of the component, or carry the gap as an
explicit hypothesis on every theorem that depends on it (as `lost_inv` does with the
number of losses k). A "not modelled" bullet must say which theorem breaks if it fails.

## Building

```sh
# elan installs the toolchain pinned in lean-toolchain (leanprover/lean4:v4.36.0)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
lake build
```

`.github/workflows/build.yml` runs `lake build` on every push and fails if a declaration
uses `sorry`.

## Keeping the model honest: the drift check

`citations.json` lists every C++ citation of the doc comments (821 entries in 98 O2
files, pinned at 10e621402a6d; 606 checked, 215 not: 46 of ktf's stack, 38 of the grafted rest of it
(8c3946c6e9a1), 38 of open pull requests and local commits (#16281, #15867, aeaf24271700, b30c2125d579),
93 historical or from other revisions): the O2 path, an anchor (a function, type or member name; for line ranges the range
and its enclosing function), the Lean modules and declarations that cite it, and a
fingerprint of the cited code at the pinned O2 revision (a hash of its C++ tokens, so
whitespace and comment changes do not count). Line numbers that an older module cited at
an older revision were mapped to the pinned revision; `note` says so where it applies.

`scripts/check_drift.py` (Python ≥ 3.9, standard library only) recomputes the fingerprints
at a target revision and reports, by Lean module and declaration, each citation as
unchanged, moved (same code at other lines or in another file), changed (with a diff) or
missing. It exits 1 on changed or missing. The O2 checkout can be git, Sapling or a plain
directory:

```sh
scripts/check_drift.py --o2 path/to/O2                          # pinned revision vs dev
scripts/check_drift.py --o2 path/to/O2 --target <rev> --all      # any revision, list everything
scripts/check_drift.py --o2 some/dir --kind dir --pinned-dir other/dir
```

`.github/workflows/drift.yml` runs it every night (and on demand, with any O2 ref) on a
shallow, sparse checkout of only the cited files of O2 `dev`, and fails with the report in
the job summary when cited code changed.

**After O2 changes**: for each module the report marks "re-check", read the diff, update the
Lean model (and the line numbers in its comments) if the behaviour changed, keep
`lake build` green, then pin the new revision:

```sh
scripts/check_drift.py --o2 path/to/O2 --target <rev> --update   # rewrites fingerprints, lines, pin
```

Citations that are not on the pinned revision (code of open pull requests or of ktf's
stack) and citations of code that is gone (`note` says "historical", e.g. the vector cache
and the d02b8fc3be05 arena) are listed as `unpinned` and not checked. `scripts/gen_citations.py` built the first manifest from the
comments; after that, edit `citations.json` by hand when you add a citation.
