# C bugs found during the RTS port

Keep the trigger and the old result for each correction. These notes support future upstream reports; they do not establish whether an upstream issue already exists. Check that before filing.

## Statistics snapshot mixes two GC states

In [`getRTSStats`](../../rts/Stats.c), C copied `stats` under `stats_mutex`, released the lock, and later read three GC-time fields from the global record. A concurrent GC between the copy and those reads could make the returned mutator times disagree with the returned GC times. To reproduce the interleaving, pause after the lock release, complete a GC on another capability, and resume before the three global reads. The [`rtsStatsSnapshot`](../../testsuite/tests/rts/rtsStatsSnapshot.hs) test checks the returned equations during concurrent GC, but it does not force the old interleaving. The C fix is `53e773f47e`; the Rust calculation is `8fb62be003`.

## Compact interior keys and stable names

An interior pointer into a compact region kept its address but could lose a live weak key or get a new stable name after collection. [`compact_weak_liveness`](../../testsuite/tests/rts/compact_weak_liveness.hs) creates a key inside a compact region, retains either the region or only the interior key, runs major GC, and checks weak and stable-name results. Stock GHC 9.14.1 cleared a strongly reachable interior weak key under copying and nonmoving GC. The C fix `c3bc290292` resolves the owner before the liveness check; `015c081f4e` also makes the nonmoving weak and debug paths use the owner.

An extended interior-root case still aborted in five of five threaded-debug nonmoving runs. The mark path read sweep and mark flags from the interior descriptor, and the stable-name sweep could inspect a compact block after it was freed. GDB found a stable-name pointee in a freed, poisoned compact block after the marking fix alone. The C fixes are `38ceb64c80` for owner flags and `cdb48939a5` for stable-name classification and sweep order. The extended [`compact_weak_liveness`](../../testsuite/tests/rts/compact_weak_liveness.hs) passed five of five runs after both changes.

## Poll timeout rounding overflows

[`timeoutAsPollTimeout`](../../rts/posix/Timeout.c) added `999999` nanoseconds before it clamped a positive wait. A wait of `INT64_MAX - 999998` nanoseconds overflowed signed `Time` under UBSan. Call this entry with that value and compare it with a division-and-remainder oracle. The C fix `27352bc3e2` clamps before the addition. Corrected C passed 1,000,012 boundary and generated cases under UBSan.

## Memory-map EOF reports a false error

[`reportMemoryMap`](../../rts/ReportMemoryMap.c) read 255-byte chunks. At a normal EOF after exactly 255 bytes, the next `fread` returned zero and C printed `Error: Success`. Supply a 255-byte map stream to reproduce it; 254, 256, and 510 bytes cover nearby boundaries. The C fix `16529738cf` checks `ferror` and still reports an injected partial-read failure. Rust follows that corrected loop at `6a35fd9c5f`.

## Proddable interval coalescing loses a tail

[`addProddableBlock`](../../rts/linker/ProddableBlocks.c) replaced a new interval end with the end of an overlapping right interval. Adding an interval from 110 to 140 when the right interval ends at 130 lost the tail from 130 to 140. The old range checks also wrapped at `UINTPTR_MAX`. Build that interval set and query its tail, then test a range at the top address and a wrapping range. The C fix `18a69516ce` preserves the larger end and checks arithmetic bounds; a 256-point model passed one million deterministic queries. Rust owns the corrected set at `f16e508626`.

## Timeout heap leaves children out of order

[`leftify_up_shortcut`](../../rts/TimeoutQueue.c) stopped when the parent rank stayed the same, before it swapped children whose order had changed. With 64 increasing deadlines, the right spine reached 64 nodes instead of six. The [`TimeoutQueue`](../../testsuite/tests/rts/TimeoutQueue.c) regression checks child ranks. The C fix `5491a1b9e5` restores child order before the rank shortcut; Rust insertion follows it at `0c0603d4f3`.

## Nonmoving census uses the wrong block size

[`print_alloc_census`](../../rts/sm/NonMovingCensus.c) derived block sizes from allocator indices. The reported occupancy could be 3.1% for a full 16-byte allocator. Run the [`census_block_sizes`](../../testsuite/tests/rts/census_block_sizes.hs) debug test with nonmoving GC and inspect its allocator lines. The C fix `8357ecd004` reads the configured allocator block sizes.

## CPU clock support caches race during concurrent calls

[`getCurrentThreadCPUTime` and `getProcessCPUTime`](../../rts/posix/GetTime.c) cached the results of their support checks in static variables. Concurrent first calls read and wrote those variables without synchronization. Build `GetTime.c` at `906f444698` and [`getProcessCPUTimeRace`](../../testsuite/tests/rts/getProcessCPUTimeRace.c) with `-fsanitize=thread`, link the test with the in-tree RTS, and run it on Linux. ThreadSanitizer reports races on `have_checked_usability` and `checked_sysconf`. The C fix `9bdac28af1` uses relaxed atomic loads and stores; the same direct test then passed without a race report. The test synchronizes two callers at a barrier; an ordinary build can pass even with the races.

## Concurrent allocation-limit toggles race (open)

[`rts_enableThreadAllocationLimit` and `rts_disableThreadAllocationLimit`](../../rts/Threads.c) use plain read-modify-write operations on `tso->flags`. The Haskell `enableAllocationLimitFor` and `disableAllocationLimitFor` functions accept another thread's ID. For a direct reproduction, create one zeroed `StgTSO`, release two pthreads from a barrier, and have each call both C entries 10,000 times on that TSO. Compile the actual `Threads.c` and the driver with `-fsanitize=thread -ffunction-sections`, then link with `-Wl,--gc-sections -no-pie -pthread`. On this host, run the result with `setarch x86_64 -R` so ThreadSanitizer starts without an unexpected-memory-mapping error. ThreadSanitizer reports write/write races at both C entries.

A live Haskell reproduction pins two workers to separate capabilities. Both call the public allocation-limit functions on a third blocked thread 10,000 times. Link it with a ThreadSanitizer-instrumented `Threads.c` object and run with `+RTS -N2` and `setarch x86_64 -R`. ThreadSanitizer reports the same C races from the Haskell call paths. Routing the writes through `setThreadFlag` removed those reports in a direct trial, but the capability inbox processes its linked list in reverse send order. A trial then left the limit enabled after the callers' final disable and raised an allocation-limit exception. That candidate was discarded. Review ordering and all scheduler and Cmm flag accesses before a C correction or Rust port.
