"""
A store kept in memory between calls. A session holds the newest snapshot it read: every extent, in order, and what
each named channel holds. A call locks the file and reads the two root slots again. While they name the same snapshot
nothing else of the directory is read, so a page costs one search and one read however large the store is. Once another
writer has published, the whole directory is read and checked again, as every call without a session does.

A session holds no lock and no open file between calls, and 40 bytes for each extent, of which a page has two.

Its arrays keep their room and are filled again, since its memory gives nothing back before it ends. For the same reason
whatever a call makes on the way lives in a region of the call: a function that may change a session takes the room for
new arrays from the session's memory, and one that only reads it from its caller's.
"""
include "std:elisacore_runtime_clock.elisa"
include "./directory.elisa.inc"
include "./channel_writes.elisa.inc"

# What the session has written since it was made: how many transactions, the bytes they put in the file with its directory
# and root, and how long their callers waited for them to be on disk.
struct SessionWrites:
    count: mutable i64
    bytes: mutable u64
    microseconds: mutable u64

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
    writes: mutable SessionWrites

# Room for a snapshot and for its channels, which whoever reads or writes them lends to a function that has a region of
# its own for everything else.
struct SnapshotRoom:
    root: mutable StoreRoot
    end_offset: mutable u64
    clock: mutable u64
    entries: mutable darray[PageExtent]
    blocks: mutable darray[IndexBlock]

# Room for pages: their addresses, and their bytes one after another with where each ends.
struct PageRoom:
    addresses: mutable darray[u64]
    ends: mutable darray[usize]
    bytes: mutable darray[u8]

struct ChannelRoom:
    channels: mutable darray[NamedChannel]
    # The channels' names one after another, and where each ends.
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
            StoreSession{path: spelling, exact: exact, budget: budget, root: StoreRoot{store: 0, generation: 0, transaction: 0, offset: 0, length: 0, checksum: 0}, end_offset: 0, clock: 0, catalog: ChannelCatalog{capacity: 0, used: 0, channels: 0, fingerprint: []}, entries: [], blocks: [], channels: [], names: [], name_ends: [], writes: SessionWrites{count: 0, bytes: 0, microseconds: 0}}

        def room() -> SnapshotRoom can[Memory.Allocate]:
            SnapshotRoom{root: StoreRoot{store: 0, generation: 0, transaction: 0, offset: 0, length: 0, checksum: 0}, end_offset: 0, clock: 0, entries: [], blocks: []}

        def filled(room: mutable SnapshotRoom&, directory: PageDirectory&) -> void can[Memory.Allocate, Abort.Panic]:
            room.root <- directory.root
            room.end_offset <- directory.end_offset
            room.clock <- directory.clock
            room.entries.extend(directory.entries[:])
            room.blocks.extend(directory.blocks[:])

        def snapshot[@room](room: SnapshotRoom& @room) -> PageDirectory @room:
            PageDirectory{root: room.root, end_offset: room.end_offset, clock: room.clock, entries: room.entries, blocks: room.blocks}

        def page_room() -> PageRoom can[Memory.Allocate]:
            PageRoom{addresses: [], ends: [], bytes: []}

        def page_bytes[@r](pages: PageRoom& @r, place: usize) -> view[u8] @r can[Abort.Panic]:
            pages.bytes[(pages.ends[place - 1] if place > 0 else 0):pages.ends[place]]

        def added_page(pages: mutable PageRoom&, address: u64, bytes: view[u8]) -> void can[Memory.Allocate, Abort.Panic]:
            pages.addresses.push(address)
            pages.bytes.extend(bytes)
            pages.ends.push(pages.bytes.count)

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

        # Take the shared lock, which lasts as long as the stream, and bring the session up to the newest snapshot. An
        # exact session that has read one refuses any other. Where CLOCK is given the store's must be the same. Nothing
        # of the session changes where this fails.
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

        # The pages of a channel from FIRST to LAST, oldest first, in at most ROOM bytes. The session is `current`.
        def range_of(stream: mutable void&, session: StoreSession&, name: view[u8], first: u64, last: u64, room: usize) -> darray[ChannelRow] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            kept: NamedChannel = StoreSessions::channel(session, name)
            return [] if kept.kind != ChannelKind.Pages or first > last
            directory: PageDirectory = lent(session)
            try channel_rows(stream, &directory, kept.number, ChannelQuery{name: name, first: first, last: last, keyed: false, key: name[0:0], payload: true}, session.budget, room)

        # The pages of a channel at ADDRESSES, in that order, where there are any. Each may take ROOM bytes.
        def selection_of(stream: mutable void&, session: StoreSession&, name: view[u8], addresses: view[u64], room: usize) -> darray[ChannelRow] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            kept: NamedChannel = StoreSessions::channel(session, name)
            return [] if kept.kind != ChannelKind.Pages
            directory: PageDirectory = lent(session)
            for address in addresses |stream, rows: darray[ChannelRow] = []| -> rows:
                rows.extend((try channel_rows(stream, &directory, kept.number, ChannelQuery{name: name, first: address, last: address, keyed: false, key: name[0:0], payload: true}, session.budget, room)))

        # The same two for a caller that may change the session: it lends the room for the pages.
        def range_into(stream: mutable void&, session: StoreSession&, name: view[u8], first: u64, last: u64, room: usize, pages: mutable PageRoom&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region rows(65536):
                for row in (try range_of(stream, session, name, first, last, room)) |pages|:
                    StoreSessions::added_page(pages, row.address, row.bytes[:])

        def selection_into(stream: mutable void&, session: StoreSession&, name: view[u8], addresses: view[u64], room: usize, pages: mutable PageRoom&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region rows(65536):
                for row in (try selection_of(stream, session, name, addresses, room)) |pages|:
                    StoreSessions::added_page(pages, row.address, row.bytes[:])

        # The address of a channel's newest page written under KEY. The directory holds a checksum of each page's flags
        # and key, which says which few are worth reading.
        def session_newest(session: mutable StoreSession&, clock: u64?, name: view[u8], key: view[u8]) -> u64? error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(4096):
                stream: mutable heap void& = get fopen((&session.path[0]).cast[u8&], "rb") else raise RootError.Storage
                defer block:
                    _ = fclose(stream)
                try current(session, stream, clock)
                return try newest_of(stream, session, name, key)

        # Whether the page at ADDRESS is pinned, or null where the channel has none there.
        def session_pinned(session: mutable StoreSession&, clock: u64?, name: view[u8], address: u64) -> bool? error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(4096):
                stream: mutable heap void& = get fopen((&session.path[0]).cast[u8&], "rb") else raise RootError.Storage
                defer block:
                    _ = fclose(stream)
                try current(session, stream, clock)
                return try pinned_of(stream, session, name, address)

    private:
        def newest_of(stream: mutable void&, session: StoreSession&, name: view[u8], key: view[u8]) -> u64? error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region flags_read(4096):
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
                return null

        def pinned_of(stream: mutable void&, session: StoreSession&, name: view[u8], address: u64) -> bool? error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region flags_read(4096):
                flags: darray[u8] = |stream|
                    item: PageExtent =
                        kept: NamedChannel = StoreSessions::channel(session, name)
                        return null if kept.kind != ChannelKind.Pages
                        directory: PageDirectory = lent(session)
                        get latest(&directory, 2 * kept.number, address) else return null
                    return null if item.address != address
                    try loaded_extent(stream, item, session.budget)
                raise RootError.Corrupt if flags.count == 0 or flags[0] > 3
                return (flags[0] & 1) != 0

        # The snapshot as the engine's own functions take it, in the session's memory.
        def lent[@session](session: StoreSession& @session) -> PageDirectory @session:
            PageDirectory{root: session.root, end_offset: session.end_offset, clock: session.clock, entries: session.entries, blocks: session.blocks}

        # The same in the caller's memory, for what goes on to allocate beside it.
        def copied(session: StoreSession&) -> PageDirectory can[Memory.Allocate, Abort.Panic]:
            PageDirectory{root: session.root, end_offset: session.end_offset, clock: session.clock, entries: session.entries.clone(), blocks: session.blocks.clone()}

        # Where the flags of a channel's pages start and stop among the extents.
        def flags_of(session: StoreSession&, kept: NamedChannel) -> (first: usize, stop: usize) can[Abort.Panic]:
            requires kept.number > 0
            (upper_bound(&session.entries, 2 * kept.number - 1, 0xffffffffffffffff), upper_bound(&session.entries, 2 * kept.number, 0xffffffffffffffff))

        def checksum_under(flags: u8, key: view[u8]) -> u64 can[Abort.Panic]:
            first: u8[1] = [flags]
            StoreRoots::checksum(key, StoreRoots::checksum(first[:]))

        def reread(session: mutable StoreSession&, stream: mutable void&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(4096):
                found: mutable SnapshotRoom = StoreSessions::room()
                try read_snapshot(stream, session.budget, &found)
                try settled(session, stream, StoreSessions::snapshot(&found))

        # Read and check a whole directory.
        def read_snapshot(stream: mutable void&, budget: usize, found: mutable SnapshotRoom&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scanned(65536):
                scan: DirectoryScan = |stream|
                    empty: LookupIndex = LookupIndex{heads: {}, links: []}
                    try read_directory(stream, budget, DirectoryMode.Full, &empty)
                StoreSessions::filled(found, &scan.directory)

        # The session's own copy of a snapshot. The channels are read and checked before anything of it is changed.
        def settled(session: mutable StoreSession&, stream: mutable void&, directory: PageDirectory) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(4096):
                catalog: ChannelCatalog = try channel_catalog(stream, &directory)
                named: mutable ChannelRoom = ChannelRoom{channels: [], names: [], name_ends: []}
                for index in 0..<catalog.channels |stream, named|:
                    try read_channel(stream, &directory, index, session.budget, &named)
                retaken(session, catalog, &directory, &named)

        # Read and check one channel of a snapshot, after those before it.
        def read_channel(stream: mutable void&, directory: PageDirectory&, index: usize, budget: usize, named: mutable ChannelRoom&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region extent(4096):
                item: PageExtent = directory.entries[index + 1]
                raise RootError.Corrupt if item.address != index.u64() + 1 or item.length < 25
                stored: darray[u8] = try loaded_extent(stream, item, budget)
                raise RootError.Corrupt if ChannelKind.from_value(stored[0]) == null
                for place in 0..<index:
                    raise RootError.Corrupt if same_bytes(named.names[(named.name_ends[place - 1] if place > 0 else 0):named.name_ends[place]], stored[25:stored.count])
                added(named, try validated_channel(directory, item.address, stored[:]), stored[25:stored.count])

        def added(named: mutable ChannelRoom&, channel: NamedChannel, name: view[u8]) -> void can[Memory.Allocate, Abort.Panic]:
            named.channels.push(channel)
            named.names.extend(name)
            named.name_ends.push(named.names.count)

        # Fill the session's arrays with a snapshot, in the room they have.
        def retaken(session: mutable StoreSession&, catalog: ChannelCatalog, directory: PageDirectory&, named: ChannelRoom&) -> void can[Memory.Allocate, Abort.Panic]:
            session.catalog <- catalog
            session.channels.clear()
            session.channels.extend(named.channels[:])
            session.names.clear()
            session.names.extend(named.names[:])
            session.name_ends.clear()
            session.name_ends.extend(named.name_ends[:])
            session.entries.clear()
            session.entries.extend(directory.entries[:])
            session.blocks.clear()
            session.blocks.extend(directory.blocks[:])
            session.root <- directory.root
            session.end_offset <- directory.end_offset
            session.clock <- directory.clock
