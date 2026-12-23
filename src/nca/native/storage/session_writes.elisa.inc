"""
Writing through a session. The snapshot a write makes is held at once, so the next call reads no directory. Each call
is one transaction, on disk when it returns: a writer killed inside it leaves the snapshot before it.
"""
include "./session.elisa.inc"

# Random bytes from the system, at most 256 of them. Answers nought unless it fails.
extern getentropy(buffer: mutable void&, length: usize) -> i32

module Transactions:
    public:
        # A new transaction's number: not nought, and not the last one's.
        def drawn(last: u64) -> u64 error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            for _ in 0..<16:
                word: mutable u64[1] = []
                raise RootError.Storage if getentropy((&word[0]).cast[mutable void&], 8) != 0
                return word[0] if word[0] != 0 and word[0] != last
            raise RootError.Storage

extend IndexedPages:
    public:
        # Write the steps as one transaction and hold the snapshot it makes. A step may move the clock, let go of old
        # pages, add pages and pin one. Where a shared session finds that another writer has published meanwhile, the
        # steps are tried again on what it published for as long as the store's clock stands at CLOCK.
        def session_written(session: mutable StoreSession&, clock: u64, steps: darray[ChannelStep]&, staging: usize) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            while true |session|:
                before: StoreRoot = session.root
                return if not (try overtaken(session, clock, steps, staging))
                try refreshed(session)
                raise RootError.Conflict if session.clock != clock or StoreRecovery::same_root(before, session.root)

        # Add pages to channels, let go of old ones and set the store's clock. Where a batch names a channel of records,
        # or an address that has a page, a shared session raises `Refused`.
        def session_pages(session: mutable StoreSession&, clock: u64, following: u64, batches: darray[ChannelBatch]&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(4096):
                steps: darray[ChannelStep] = [ChannelStep{clock: following, batches: [batch for batch in batches]}]
                _ = |session|
                    catch session_written(session, clock, &steps, Unlimited):
                        _:
                            true
                        error failure:
                            raise RootError.Refused if failure == RootError.Conflict and not session.exact and session.clock == clock and refused(session, batches)
                            raise failure

        # Pin the page at ADDRESS or let go of its pin, then let go of the unpinned pages before BEFORE.
        def session_pin(session: mutable StoreSession&, clock: u64, name: view[u8], address: u64, pinned: bool, before: i64) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try retained(session, clock, ChannelBatch{name: name, writes: [], before: before, change_pin: true, address: address, pinned: pinned})

        # Let go of a channel's unpinned pages before BEFORE, if it is a channel of pages.
        def session_forget(session: mutable StoreSession&, clock: u64, name: view[u8], before: i64) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try refreshed(session)
            return if StoreSessions::channel(session, name).kind != ChannelKind.Pages
            try retained(session, clock, ChannelBatch{name: name, writes: [], before: before})

    private:
        const Unlimited: usize = 0x7fffffffffffffff

        # Whether a channel of records, or a page already at one of the addresses, is why the batches were refused.
        def refused(session: StoreSession&, batches: darray[ChannelBatch]&) -> bool can[Abort.Panic]:
            for batch in batches |found: bool = false| -> found:
                kept: NamedChannel = StoreSessions::channel(session, batch.name)
                found <- found or kept.kind == ChannelKind.Records or (kept.number != 0 and any row in batch.writes where occupied(session, kept.number, row.address))

        def occupied(session: StoreSession&, number: u64, address: u64) -> bool can[Abort.Panic]:
            item: PageExtent =
                directory: PageDirectory = lent(session)
                get latest(&directory, 2 * number - 1, address) else return false
            item.address == address

        def retained(session: mutable StoreSession&, clock: u64, batch: ChannelBatch) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(4096):
                steps: darray[ChannelStep] = [ChannelStep{clock: clock, batches: [batch]}]
                try session_written(session, clock, &steps, Unlimited)

        # Whether another writer of a shared store was first, so that the steps are not written yet.
        def overtaken(session: mutable StoreSession&, clock: u64, steps: darray[ChannelStep]&, staging: usize) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            catch attempted(session, clock, steps, staging):
                _:
                    false
                error failure:
                    raise failure if failure != RootError.Conflict or session.exact
                    true

        # One try at writing the steps on the newest snapshot.
        def attempted(session: mutable StoreSession&, clock: u64, steps: darray[ChannelStep]&, staging: usize) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(4096):
                published: mutable SnapshotRoom = StoreSessions::room()
                try locked_write(session, clock, steps, staging, &published)
                return if published.entries.count == 0
                try held(session, StoreSessions::snapshot(&published))

        # Bring the session up to date and write the steps after it. The file is closed before they are published, which
        # takes the other lock.
        def locked_write(session: mutable StoreSession&, clock: u64, steps: darray[ChannelStep]&, staging: usize, published: mutable SnapshotRoom&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen((&session.path[0]).cast[u8&], "rb") else raise RootError.Storage
            catch current(session, stream, clock):
                _:
                    try next_snapshot(stream, session, steps, staging, published)
                error failure:
                    _ = fclose(stream)
                    raise failure

        # Write the steps after the snapshot the session holds and give the one they make, which stays
        # empty where they change nothing.
        # This only reads the session and has a region of its own for what is staged: a function that may change the
        # session would leave all of it in the session's memory.
        def next_snapshot(stream: mutable heap void&, session: StoreSession&, steps: darray[ChannelStep]&, staging: usize, published: mutable SnapshotRoom&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region staged(65536):
                made: PageDirectory = |stream|
                    draft: ChannelTransaction = try drafted(stream, copied(session), steps, session.budget, staging)
                    return if draft.data.count == 0
                    request: Publication = Publication{store: session.root.store, previous: session.root.generation, transaction: try Transactions::drawn(session.root.transaction)}
                    try publish((&session.path[0]).cast[cstr], request, draft.clock, draft.original.end_offset, draft.original.entries, draft.original.blocks, draft.entries, draft.data[0:draft.data.count])
                StoreSessions::filled(published, &made)

        # What the steps change in a snapshot. Closes the file.
        def drafted(stream: mutable heap void&, original: PageDirectory, steps: darray[ChannelStep]&, budget: usize, staging: usize) -> ChannelTransaction error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            defer block:
                _ = fclose(stream)
            try staged_steps(stream, original, steps, budget, staging)

        # Hold what was just published. It is on disk, so a failure to read its channels back leaves the outcome open.
        def held(session: mutable StoreSession&, published: PageDirectory) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen((&session.path[0]).cast[u8&], "rb") else raise RootError.Uncertain
            defer block:
                _ = fclose(stream)
            _ = |session, stream|
                catch settled(session, stream, published):
                    _:
                        true
                    error failure:
                        raise RootError.Uncertain
