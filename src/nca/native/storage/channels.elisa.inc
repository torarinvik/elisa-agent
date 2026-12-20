# Named page channels share a directory with records. The catalog assigns
# consecutive pairs of physical channels for payloads and retention metadata.
struct ChannelQuery:
    name: view[u8]
    first: u64
    last: u64
    keyed: bool
    key: view[u8]
    payload: bool

struct ChannelRow:
    address: u64
    pinned: bool
    bytes: darray[u8]

struct ChannelRead:
    receipt: PageReceipt
    capacity: u64
    used: u64
    rows: darray[ChannelRow]

struct ChannelCatalog:
    capacity: u64
    used: u64
    channels: usize
    fingerprint: u64[4]

# What a named channel holds. The catalog stores the kind as its first byte.
const enum ChannelKind of u8:
    # Claimed by no write yet.
    Unclaimed = 0
    # Pages addressed by position.
    Pages = 1
    # Records addressed by key.
    Records = 2

struct NamedChannel:
    number: u64
    kind: ChannelKind
    position: u64
    used: u64
    entries: u64

extend IndexedPages:
    public:
        def read_channel(path: cstr, query: ChannelQuery, budget: usize, payload_bytes: usize) -> ChannelRead error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            addresses: darray[u64] = []
            try read_pages(path, query, addresses[:], budget, payload_bytes)

        # A sparse selection keeps the same per-page limit as individual reads.
        def read_selection(path: cstr, name: view[u8], addresses: view[u64], budget: usize, payload_bytes: usize) -> ChannelRead error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            query = ChannelQuery{name: name, first: 0, last: 0, keyed: false, key: name[0:0], payload: true}
            raise RootError.Conflict if addresses.len == 0
            try read_pages(path, query, addresses, budget, payload_bytes)

    private:
        def read_pages(path: cstr, query: ChannelQuery, addresses: view[u64], budget: usize, payload_bytes: usize) -> ChannelRead error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            directory: PageDirectory = |stream|
                empty: LookupIndex = LookupIndex{heads: {}, links: []}
                scan: DirectoryScan = try read_directory(stream, budget, DirectoryMode.Full, &empty)
                scan.directory
            catalog: ChannelCatalog = try channel_catalog(stream, &directory)
            rows: darray[ChannelRow] = |stream|
                channel: NamedChannel = try named_channel(stream, &directory, catalog.channels, query.name, budget, query.name[0:0])
                if channel.kind != ChannelKind.Pages:
                    []
                elif query.first > query.last:
                    []
                else:
                    raise RootError.Corrupt if not (channel.number > 0 and channel.number <= 0x7fffffffffffffff)
                    if addresses.len == 0:
                        try channel_rows(stream, &directory, channel.number, query, budget, payload_bytes)
                    else:
                        for address in addresses |stream, selected: mutable darray[ChannelRow] = []| -> selected:
                            point = ChannelQuery{name: query.name, first: address, last: address, keyed: false, key: query.key, payload: true}
                            found = try channel_rows(stream, &directory, channel.number, point, budget, payload_bytes)
                            selected.extend(found[:])
            ChannelRead{receipt: PageReceipts::of(&directory), capacity: catalog.capacity, used: catalog.used, rows: rows}

        def channel_catalog(stream: mutable void&, directory: PageDirectory&) -> ChannelCatalog error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Unsupported if directory.entries.count == 0
            capacity, used, channels, fingerprint = |stream|
                header: mutable u8[72] = []
                _ = |stream, header|
                    item: PageExtent = directory.entries[0]
                    raise RootError.Unsupported if item.channel != 0 or item.address != 0 or item.length != 72
                    try fill_at(stream, item, header[0:72], 0)
                raise RootError.Unsupported if StoreRoots::read_word(header[0:72], 0) != 0x3130504d4941434e
                raise RootError.Corrupt if StoreRoots::read_word(header[0:72], 24) != directory.clock
                (StoreRoots::read_word(header[0:72], 8), StoreRoots::read_word(header[0:72], 16), StoreRoots::read_word(header[0:72], 32).usize(), [StoreRoots::read_word(header[0:72], 40), StoreRoots::read_word(header[0:72], 48), StoreRoots::read_word(header[0:72], 56), StoreRoots::read_word(header[0:72], 64)])
            raise RootError.Corrupt if used > capacity or channels >= directory.entries.count or upper_bound(&directory.entries, 0, 0xffffffffffffffff) != channels + 1
            # Charge payloads, keys and references. Each even channel carries
            # one uncharged flag byte per address, including empty keys.
            remaining: u64 =
                for item in directory.entries[channels + 1:directory.entries.count] |remaining: mutable u64 = used| -> remaining:
                    raise RootError.Corrupt if item.channel > 2 * channels.u64()
                    flags: u64 = 1 if item.channel % 2 == 0 else 0
                    raise RootError.Corrupt if item.length < flags or item.length - flags > remaining
                    remaining <- remaining - (item.length - flags)
            ChannelCatalog{capacity: capacity, used: used, channels: channels, fingerprint: fingerprint} if remaining == 0 else raise RootError.Corrupt

        def same_bytes(left: view[u8], right: view[u8]) -> bool can[Abort.Panic]:
            left.len == right.len and (equal and left[place] == byte for place, byte in right.enumerate() with equal: bool = true)

        # Uncommitted extents are addressed immediately after the physical
        # end of the locked snapshot. They never reach the file reader.
        def staged_read(stream: mutable void&, base: u64, pending: view[u8], item: PageExtent, output: mutable view[u8]) -> void error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            if item.offset < base:
                raise RootError.Corrupt if item.length > base - item.offset
                try fill_at(stream, item, output, 0)
            else:
                raise RootError.Corrupt if item.offset - base > pending.len.u64()
                start: usize = (item.offset - base).usize()
                raise RootError.Corrupt if item.length > output.len.u64() or item.length > (pending.len - start).u64()
                for index, byte in pending[start:start + item.length.usize()].enumerate() |output|:
                    output[index] <- byte

        def named_channel(stream: mutable void&, directory: PageDirectory&, channels: usize, name: view[u8], budget: usize, pending: view[u8]) -> NamedChannel error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Corrupt if channels >= directory.entries.count
            for index, item in directory.entries[1:channels + 1].enumerate() |stream, found: mutable NamedChannel = NamedChannel{number: 0, kind: ChannelKind.Unclaimed, position: 0, used: 0, entries: 0}| -> found:
                raise RootError.Corrupt if item.address != index.u64() + 1 or item.length < 25
                if item.length - 25 == name.len.u64():
                    raise RootError.Exhausted if item.length > budget.u64()
                    bytes: mutable darray[u8] = [0 for _ in 0..<item.length.usize()]
                    try staged_read(stream, directory.end_offset, pending, item, bytes[0:bytes.count])
                    catalog: view[u8] = bytes[0:bytes.count]
                    raise RootError.Corrupt if:
                        catalog.len < 25
                        ChannelKind.from_value(catalog[0]) == null
                    if same_bytes(catalog[25:catalog.len], name):
                        raise RootError.Corrupt if:
                            found.number != 0
                            item.address == 0
                            item.address > 0x7fffffffffffffff
                        found <- try validated_channel(directory, item.address, catalog)

        def validated_channel(directory: PageDirectory&, number: u64, catalog: view[u8]) -> NamedChannel error[RootError] can[Abort.Panic]:
            requires catalog.len >= 25 and number > 0 and number <= 0x7fffffffffffffff
            channel: NamedChannel =
                kind: ChannelKind = get ChannelKind.from_value(catalog[0]) else raise RootError.Corrupt
                NamedChannel{number: number, kind: kind, position: StoreRoots::read_word(catalog, 1), used: StoreRoots::read_word(catalog, 9), entries: StoreRoots::read_word(catalog, 17)}
            remaining: u64 =
                start, middle =
                    metadata: u64 = 2 * number
                    (upper_bound(&directory.entries, metadata - 2, 0xffffffffffffffff), upper_bound(&directory.entries, metadata - 1, 0xffffffffffffffff))
                raise RootError.Corrupt if:
                    (middle - start).u64() != channel.entries
                    upper_bound(&directory.entries, 2 * number, 0xffffffffffffffff) - middle != middle - start
                for index, item in directory.entries[start:middle].enumerate() |remaining: mutable u64 = channel.used| -> remaining:
                    raise RootError.Corrupt if item.address > channel.position or item.length > remaining
                    remaining <- remaining - item.length
                    flags: PageExtent = directory.entries[middle + index]
                    raise RootError.Corrupt if flags.address != item.address or flags.length == 0 or flags.length - 1 > remaining
                    remaining <- remaining - (flags.length - 1)
            channel if remaining == 0 else raise RootError.Corrupt

        def channel_rows(stream: mutable void&, directory: PageDirectory&, number: u64, query: ChannelQuery, budget: usize, payload_bytes: usize) -> darray[ChannelRow] error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires number > 0 and number <= 0x7fffffffffffffff and query.first <= query.last
            metadata: u64 = 2 * number
            matches: darray[ChannelRow] = |stream|
                start: usize = upper_bound(&directory.entries, metadata - 1, 0xffffffffffffffff) if query.first == 0 else upper_bound(&directory.entries, metadata, query.first - 1)
                end: usize = upper_bound(&directory.entries, metadata, query.last)
                scratch: mutable darray[u8] =
                    largest: u64 = (item.length if item.length > size else size for item in directory.entries[start:end] with size: u64 = 0)
                    raise RootError.Exhausted if largest > budget.u64()
                    [0 for _ in 0..<largest.usize()]
                for item in directory.entries[start:end] |stream, scratch, rows: mutable darray[ChannelRow] = []| -> rows:
                    raise RootError.Corrupt if item.length == 0
                    try fill_at(stream, item, scratch[0:scratch.count], 0)
                    raise RootError.Corrupt if scratch[0] > 3 or (scratch[0] < 2 and item.length != 1)
                    if not query.keyed or (scratch[0] >= 2 and same_bytes(scratch[1:item.length.usize()], query.key)):
                        match_row: ChannelRow = ChannelRow{address: item.address, pinned: (scratch[0] & 1) != 0, bytes: []}
                        if query.keyed and rows.count > 0:
                            rows[0] <- match_row
                        else:
                            rows.push(match_row)
            for row in matches |stream, remaining: mutable usize = payload_bytes, results: mutable darray[ChannelRow] = []| -> results:
                data: darray[u8] = |stream, remaining|
                    item: PageExtent = get latest(directory, metadata - 1, row.address) else raise RootError.Corrupt
                    raise RootError.Corrupt if item.address != row.address
                    if query.payload:
                        bytes: darray[u8] = try loaded_extent(stream, item, remaining)
                        remaining <- remaining - bytes.count
                        bytes
                    else:
                        []
                results.push(ChannelRow{address: row.address, pinned: row.pinned, bytes: data})
