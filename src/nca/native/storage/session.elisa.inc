"""
A store kept in memory between calls. A session holds the newest snapshot it read: every extent, in order, and what
each named channel holds. A call locks the file and reads the two root slots again. While they name the same snapshot
nothing else of the directory is read, so a page costs one search and one read however large the store is. Once another
writer has published, the whole directory is read and checked again, as every call without a session does.

A session holds no lock and no open file between calls, and 40 bytes for each extent, of which a page has two.
"""
include "./directory.elisa.inc"
include "./channel_writes.elisa.inc"

struct StoreSession:
    # Ends with a zero byte. An empty path names no file, so a closed session finds nothing to open.
    path: mutable darray[u8]
    # Whether the session keeps to the snapshots it made itself: once another writer publishes, every call is refused.
    # A shared session goes on from whatever was published last.
    exact: bool
    # The most bytes a directory may take.
    budget: usize
    root: mutable StoreRoot
    # Where the next extent goes, past any bytes a killed writer left.
    end_offset: mutable u64
    clock: mutable u64
    catalog: mutable ChannelCatalog
    entries: mutable darray[PageExtent]
    blocks: mutable darray[IndexBlock]
    channels: mutable darray[NamedChannel]
    names: mutable darray[u8]
    name_ends: mutable darray[usize]

extend StoreRecovery:
    public:
        # The newest root and where the file ends, without checking the manifest: for a reader that holds the snapshot
        # the root names and checked it when it read it.
        def newest(stream: mutable void&) -> CheckpointBase error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            try descriptor(stream)

        def same_root(left: StoreRoot, right: StoreRoot) -> bool:
            identical(left, right)

module StoreSessions:
    public:
        # A session that has read nothing yet: `IndexedPages::refreshed` reads the store.
        def unread(path: cstr, exact: bool, budget: usize) -> StoreSession can[Memory.Allocate, Abort.Panic]:
            spelling: mutable darray[u8] = darray[u8](path[:])
            spelling <- spelling.push(0)
            StoreSession{path: spelling, exact: exact, budget: budget, root: StoreRoot{store: 0, generation: 0, transaction: 0, offset: 0, length: 0, checksum: 0}, end_offset: 0, clock: 0, catalog: ChannelCatalog{capacity: 0, used: 0, channels: 0, fingerprint: []}, entries: [], blocks: [], channels: [], names: [], name_ends: []}

        # Every later call raises `Storage`.
        def close(session: mutable StoreSession&) -> void can[Abort.Panic]:
            session.path[0] <- 0

        def receipt(session: StoreSession&) -> PageReceipt:
            PageReceipt{store: session.root.store, generation: session.root.generation, transaction: session.root.transaction, clock: session.clock, entries: session.entries.count}

        # The channel called NAME, or one numbered 0 where the store has none.
        def channel(session: StoreSession&, name: view[u8]) -> NamedChannel can[Abort.Panic]:
            for place in 0..<session.channels.count |found: NamedChannel = NamedChannel{number: 0, kind: ChannelKind.Unclaimed, position: 0, used: 0, entries: 0}| -> found:
                start: usize = session.name_ends[place - 1] if place > 0 else 0
                if IndexedPages::same_text(session.names[start:session.name_ends[place]], name):
                    found <- session.channels[place]
                    break

extend IndexedPages:
    public:
        def same_text(left: view[u8], right: view[u8]) -> bool can[Abort.Panic]:
            same_bytes(left, right)

        # Read what another writer has published since, if anything.
        def refreshed(session: mutable StoreSession&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen((&session.path[0]).cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            try current(session, stream, null)

        # The pages of a channel from FIRST to LAST, oldest first, in at most ROOM bytes. Where CLOCK is given the
        # store's must be the same.
        def session_range(session: mutable StoreSession&, clock: u64?, name: view[u8], first: u64, last: u64, room: usize) -> darray[ChannelRow] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen((&session.path[0]).cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            try current(session, stream, clock)
            kept: NamedChannel = StoreSessions::channel(session, name)
            return [] if kept.kind != ChannelKind.Pages or first > last
            directory: PageDirectory = lent(session)
            try channel_rows(stream, &directory, kept.number, ChannelQuery{name: name, first: first, last: last, keyed: false, key: name[0:0], payload: true}, session.budget, room)

        # The pages of a channel at ADDRESSES, in that order, where there are any. Each may take ROOM bytes.
        def session_selection(session: mutable StoreSession&, clock: u64?, name: view[u8], addresses: view[u64], room: usize) -> darray[ChannelRow] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen((&session.path[0]).cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            try current(session, stream, clock)
            kept: NamedChannel = StoreSessions::channel(session, name)
            return [] if kept.kind != ChannelKind.Pages
            directory: PageDirectory = lent(session)
            for address in addresses |stream, rows: darray[ChannelRow] = []| -> rows:
                for row in (try channel_rows(stream, &directory, kept.number, ChannelQuery{name: name, first: address, last: address, keyed: false, key: name[0:0], payload: true}, session.budget, room)) |rows|:
                    rows.push(row)

        # The address of a channel's newest page written under KEY. The directory holds a checksum of each page's flags
        # and key, which says which few are worth reading.
        def session_newest(session: mutable StoreSession&, clock: u64?, name: view[u8], key: view[u8]) -> u64? error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen((&session.path[0]).cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            try current(session, stream, clock)
            first, stop =
                kept: NamedChannel = StoreSessions::channel(session, name)
                return null if kept.kind != ChannelKind.Pages
                flags_of(session, kept)
            loose, pinned = (checksum_under(2, key), checksum_under(3, key))
            for back in 0..<(stop - first) |stream|:
                item: PageExtent = session.entries[stop - 1 - back]
                if item.length == key.len.u64() + 1 and (item.checksum == loose or item.checksum == pinned):
                    flags: darray[u8] = try loaded_extent(stream, item, session.budget)
                    return item.address if flags[0] >= 2 and same_bytes(flags[1:flags.count], key)
            null

        # Whether the page at ADDRESS is pinned, or null where the channel has none there.
        def session_pinned(session: mutable StoreSession&, clock: u64?, name: view[u8], address: u64) -> bool? error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen((&session.path[0]).cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            try current(session, stream, clock)
            flags: darray[u8] = |stream|
                item: PageExtent =
                    kept: NamedChannel = StoreSessions::channel(session, name)
                    return null if kept.kind != ChannelKind.Pages
                    directory: PageDirectory = lent(session)
                    get latest(&directory, 2 * kept.number, address) else return null
                return null if item.address != address
                try loaded_extent(stream, item, session.budget)
            raise RootError.Corrupt if flags.count == 0 or flags[0] > 3
            (flags[0] & 1) != 0

    private:
        # The snapshot as the engine's own functions take it, in the session's memory.
        def lent[@session](session: StoreSession& @session) -> PageDirectory @session:
            PageDirectory{root: session.root, end_offset: session.end_offset, clock: session.clock, entries: session.entries, blocks: session.blocks}

        # Where the flags of a channel's pages start and stop among the extents.
        def flags_of(session: StoreSession&, kept: NamedChannel) -> (first: usize, stop: usize) can[Abort.Panic]:
            requires kept.number > 0
            (upper_bound(&session.entries, 2 * kept.number - 1, 0xffffffffffffffff), upper_bound(&session.entries, 2 * kept.number, 0xffffffffffffffff))

        def checksum_under(flags: u8, key: view[u8]) -> u64 can[Abort.Panic]:
            first: u8[1] = [flags]
            StoreRoots::checksum(key, StoreRoots::checksum(first[:]))

        # Take the shared lock, which lasts as long as the stream, and bring the session up to the newest snapshot. An
        # exact session that has read one refuses any other. Nothing of the session changes where this fails.
        def current(session: mutable StoreSession&, stream: mutable void&, clock: u64?) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if not PosixFile::lock_shared(stream)
            session.end_offset <- |session, stream|
                base: CheckpointBase = try StoreRecovery::newest(stream)
                if not StoreRecovery::same_root(base.root, session.root):
                    raise RootError.Conflict if session.root.store != 0 and (session.exact or base.root.store != session.root.store)
                    try reread(session, stream)
                base.append_offset
            if clock is stated:
                raise RootError.Conflict if session.clock != stated

        def reread(session: mutable StoreSession&, stream: mutable void&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(65536):
                directory: PageDirectory = |stream|
                    scan: DirectoryScan = |stream|
                        empty: LookupIndex = LookupIndex{heads: {}, links: []}
                        try read_directory(stream, session.budget, DirectoryMode.Full, &empty)
                    scan.directory
                try settled(session, stream, &directory)

        # The session's own copy of a snapshot, in the arrays it already has. The channels are read and checked before
        # the first of them is changed.
        def settled(session: mutable StoreSession&, stream: mutable void&, directory: PageDirectory&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            catalog: ChannelCatalog = try channel_catalog(stream, directory)
            channels, names, name_ends =
                for index, item in directory.entries[1:catalog.channels + 1].enumerate() |stream, channels: darray[NamedChannel] = [], names: darray[u8] = [], name_ends: darray[usize] = []| -> (channels, names, name_ends):
                    raise RootError.Corrupt if item.address != index.u64() + 1 or item.length < 25
                    name_ends.push(names.count + item.length.usize() - 25)
                    named: darray[u8] = try loaded_extent(stream, item, session.budget)
                    raise RootError.Corrupt if ChannelKind.from_value(named[0]) == null
                    for place in 0..<index:
                        raise RootError.Corrupt if same_bytes(names[(name_ends[place - 1] if place > 0 else 0):name_ends[place]], named[25:named.count])
                    channels.push(try validated_channel(directory, item.address, named[:]))
                    names.extend(named[25:named.count])
            session.channels.clear()
            session.channels.extend(channels[:])
            session.names.clear()
            session.names.extend(names[:])
            session.name_ends.clear()
            session.name_ends.extend(name_ends[:])
            session.entries.clear()
            session.entries.extend(directory.entries[:])
            session.blocks.clear()
            session.blocks.extend(directory.blocks[:])
            session.root <- directory.root
            session.end_offset <- directory.end_offset
            session.clock <- directory.clock
            session.catalog <- catalog
