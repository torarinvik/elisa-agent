"""
Many points of a working memory's paged channels read in one call, from one snapshot and with a cache of the call's own
(THEORY §64.10). Neither the memory's pages nor its counts change.
"""
include "./working.elisa.inc"

# Where a batch of reads puts what it finds, and the pages it may hold on the way.
struct BatchTarget:
    channels: darray[ChannelState]
    names: darray[sview]
    resident: ResidentBudget

extend IndexedPages:
    public:
        # The visible pages at POINTS, as `read_working_into` gives them, for a store whose clock stands at CLOCK.
        def session_points(session: mutable StoreSession&, clock: i64, target: BatchTarget&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8]) -> CachedPageReadResult error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            can SnapshotReads with ReadOnly():
                return try points_of(session, clock, target, points, rows, payload) can Global{Read,Write}

        # The same, and how many of the pages a cold cache of each of the BUDGETS would have missed.
        def session_points_replayed(session: mutable StoreSession&, clock: i64, target: BatchTarget&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8], budgets: view[i64], misses: mutable view[i64]) -> CachedPageReadResult error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            can SnapshotReads with Replay(budgets, misses, target.resident.entries):
                return try points_of(session, clock, target, points, rows, payload) can Global{Read,Write}

    private:
        def points_of(session: mutable StoreSession&, clock: i64, target: BatchTarget&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8]) -> CachedPageReadResult error[RootError] can[SnapshotReads, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            stream: mutable heap void& = get fopen((&session.path[0]).cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            try current(session, stream, clock.u64())
            directory: PageDirectory = lent(session)
            try copied_points(stream, &directory, clock, &target.channels, &target.names, points, rows, payload, target.resident, session.budget) can Global{Read,Write}

module MemoryBatches:
    public:
        # Read the pages at POINTS, pairs of a paged channel's place among them and a step. Each page that is there adds
        # the place of its point, its step and where its bytes end to ROWS, and its bytes to PAYLOAD. At most ENTRIES
        # pages are held on the way, in what the memory's own budget leaves.
        def read_into(state: mutable WorkingState&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8], entries: i64) -> CachedPageReadResult error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            region scratch(4096):
                target: BatchTarget = target_of(state, payload.len.i64(), entries)
                return try IndexedPages::session_points(&state.session, state.step, &target, points, rows, payload) can Global{Read,Write}

        # The same, and how many of the pages read a cold cache of each of the BUDGETS would have missed.
        def replayed_into(state: mutable WorkingState&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8], entries: i64, budgets: view[i64], misses: mutable view[i64]) -> CachedPageReadResult error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            region scratch(4096):
                target: BatchTarget = target_of(state, payload.len.i64(), entries)
                return try IndexedPages::session_points_replayed(&state.session, state.step, &target, points, rows, payload, budgets, misses) can Global{Read,Write}

    private:
        # What a limit leaves of what is asked for, once USED of it is taken.
        def left(limit: i64, used: i64, asked: i64) -> i64:
            return asked if limit < 0
            free: i64 = limit - used if limit > used else 0
            free if free < asked else asked

        def target_of(state: WorkingState&, bytes: i64, entries: i64) -> BatchTarget can[Memory.Allocate, Abort.Panic]:
            BatchTarget{channels: [WorkingMemories::batch_channel(state, channel) for channel in WorkingMemories::paged_channels(state)], names: [WorkingMemories::name_of(state, channel).sview() for channel in WorkingMemories::paged_channels(state)], resident: ResidentBudget{bytes: left(state.limits.bytes, state.cache.ledger.bytes, bytes), entries: left(state.limits.entries, state.cache.ledger.held.count, entries)}}
