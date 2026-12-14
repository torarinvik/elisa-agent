include "./publication.elisa.inc"

struct PageExtent:
    channel: u64
    address: u64
    offset: u64
    length: u64
    checksum: u64

struct PageDirectory:
    root: StoreRoot
    end_offset: u64
    clock: u64
    entries: darray[PageExtent]

struct PageChange:
    channel: u64
    address: u64
    bytes: view[u8]
    expire_before: bool = false

struct PageLookup:
    channel: u64
    address: u64

module IndexedPages:
    public:
        # Read and validate metadata once per snapshot. No page bodies are fetched.
        def opened(path: cstr, budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            try read_directory(stream, budget)

        # Greatest address no higher than the requested bound in a single channel.
        def latest(directory: PageDirectory&, channel: u64, bound: u64) -> PageExtent? can[Abort.Panic]:
            limit: usize =
                while low < high |low: mutable usize = 0, high: mutable usize = directory.entries.count| -> low:
                    middle: usize = low + (high - low) / 2
                    item: PageExtent = directory.entries[middle]
                    if item.channel < channel or (item.channel == channel and item.address <= bound):
                        low <- middle + 1
                    else:
                        high <- middle
            return null if limit == 0 or directory.entries[limit - 1].channel != channel
            directory.entries[limit - 1]

        # Published extents are immutable. The file must remain in place throughout
        # the snapshot's lifetime. Never return unverified bytes to a caller.
        def fetched(path: cstr, item: PageExtent, budget: usize) -> darray[u8] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Exhausted if item.length > budget.u64()
            bytes: mutable darray[u8] = [0 for _ in 0..<item.length.usize()]
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            try fill(stream, item, bytes[0:bytes.count])
            bytes

        def read_into(path: cstr, points: darray[PageLookup]&, ends: mutable view[i64], output: mutable view[u8], budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Exhausted if points.count > ends.len
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            directory: PageDirectory = try read_directory(stream, budget)
            positions, total =
                for point in points |positions: mutable darray[i64] = [], total: mutable usize = 0| -> (positions, total):
                    if IndexedPages::latest(&directory, point.channel, point.address) is item and item.address == point.address:
                        raise RootError.Exhausted if item.length > (output.len - total).u64()
                        total <- total + item.length.usize()
                        positions.push(total.i64())
                    else:
                        positions.push(-1)
            payload: darray[u8] =
                for point in points |data: mutable darray[u8] = [0 for _ in 0..<total], offset: mutable usize = 0, stream| -> data:
                    if IndexedPages::latest(&directory, point.channel, point.address) is item and item.address == point.address:
                        try fill(stream, item, data[offset:offset + item.length.usize()])
                        offset <- offset + item.length.usize()
            for index, position in positions.enumerate() |ends|:
                ends[index] <- position
            for index, byte in payload.enumerate() |output|:
                output[index] <- byte
            directory

    private:
        def read_directory(stream: mutable void&, budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if not PosixFile::lock_shared(stream)
            root: StoreRoot = try StoreRecovery::read_root(stream)
            raise RootError.Storage if fseek(stream, 0, FILEIO_SEEK_END) != 0
            end_offset: isize = ftell(stream)
            raise RootError.Storage if end_offset < 0
            raise RootError.Corrupt if root.length < 16 or (root.length - 16) % 40 != 0
            raise RootError.Exhausted if root.length > budget.u64()
            header: mutable u8[16] = []
            raise RootError.Storage if fseek(stream, root.offset.isize(), FILEIO_SEEK_SET) != 0 or fread((&header[0]).cast[mutable void&], 1, 16, stream) != 16
            raise RootError.Unsupported if StoreRoots::read_word(header[0:16], 0) != Magic
            entries: darray[PageExtent] =
                for _ in 0..<((root.length - 16) / 40).usize() |entries: mutable darray[PageExtent] = [], stream| -> entries:
                    item: PageExtent = try next_extent(stream, root.offset)
                    raise RootError.Corrupt if entries.count > 0 and not before(entries[entries.count - 1], item.channel, item.address)
                    entries.push(item)
            PageDirectory{root: root, end_offset: end_offset.u64(), clock: StoreRoots::read_word(header[0:16], 8), entries: entries}

        # Only fill private staging storage. A short read or bad checksum
        # must leave the caller's output untouched.
        def fill(stream: mutable void&, item: PageExtent, target: mutable view[u8]) -> void error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires item.length == target.len.u64()
            raise RootError.Corrupt if item.offset < StoreRoots::DataStart or item.offset > 0x7fffffffffffffff or item.length > 0x7fffffffffffffff - item.offset
            if target.len > 0:
                raise RootError.Storage if fseek(stream, item.offset.isize(), FILEIO_SEEK_SET) != 0 or fread((&target[0]).cast[mutable void&], 1, target.len, stream) != target.len
            raise RootError.Corrupt if StoreRoots::checksum(target[0:target.len]) != item.checksum

        # NCAPAGE and a one-byte version, then clock and sorted five-word entries.
        const Magic: u64 = 0x014547415041434e

        def before(item: PageExtent, channel: u64, address: u64) -> bool:
            item.channel < channel or (item.channel == channel and item.address < address)

        def next_extent(stream: mutable void&, limit: u64) -> PageExtent error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            item: PageExtent =
                bytes: mutable u8[40] = []
                raise RootError.Storage if fread((&bytes[0]).cast[mutable void&], 1, 40, stream) != 40
                PageExtent{channel: StoreRoots::read_word(bytes[0:40], 0), address: StoreRoots::read_word(bytes[0:40], 8), offset: StoreRoots::read_word(bytes[0:40], 16), length: StoreRoots::read_word(bytes[0:40], 24), checksum: StoreRoots::read_word(bytes[0:40], 32)}
            raise RootError.Corrupt if item.offset < StoreRoots::DataStart or item.offset > limit or item.length > limit - item.offset
            item

    public:
        def create(path: cstr, identity: u64, transaction: u64, clock: u64, changes: darray[PageChange]&, budget: usize = 0x7fffffffffffffff) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            request: Publication = Publication{store: identity, previous: null, transaction: transaction}
            try write(path, request, clock, StoreRoots::DataStart, [], changes, budget)

        def update(path: cstr, directory: PageDirectory&, transaction: u64, clock: u64, changes: darray[PageChange]&, budget: usize = 0x7fffffffffffffff) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if clock < directory.clock
            request: Publication = Publication{store: directory.root.store, previous: directory.root.generation, transaction: transaction}
            try write(path, request, clock, directory.end_offset, directory.entries, changes, budget)

        # Each unsigned row is (channel, address, cumulative payload end,
        # expire-before flag). The publisher can borrow the entire payload.
        def update_encoded(path: cstr, directory: PageDirectory&, transaction: u64, clock: u64, rows: view[u64], payload: view[u8], budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if clock < directory.clock or rows.len % 4 != 0
            raise RootError.Exhausted if budget < 16 or rows.len / 4 > (budget - 16) / 40
            entries: darray[PageExtent] =
                changes, consumed =
                    for index in 0..<(rows.len / 4) |changes: mutable darray[PageChange] = [], start: mutable usize = 0| -> (changes, start):
                        row: view[u64] = rows[4 * index:4 * index + 4]
                        raise RootError.Conflict if row[2] < start.u64() or row[2] > payload.len.u64() or row[3] > 1
                        changes.push(PageChange{channel: row[0], address: row[1], bytes: payload[start:row[2].usize()], expire_before: row[3] == 1})
                        start <- row[2].usize()
                raise RootError.Conflict if consumed != payload.len
                try merged(directory.entries, directory.end_offset, &changes, budget)
            request: Publication = Publication{store: directory.root.store, previous: directory.root.generation, transaction: transaction}
            try publish(path, request, clock, directory.end_offset, entries, payload)

    private:
        # Merge a strictly ordered write set. Only the first write to a channel
        # can discard earlier addresses. All other old extents are shared.
        def merged(old: darray[PageExtent], start: u64, changes: darray[PageChange]&, budget: usize) -> darray[PageExtent] error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.Exhausted if budget < 16 or changes.count > (budget - 16) / 40
            prefix, position =
                for change in changes |entries: mutable darray[PageExtent] = [], cursor: mutable usize = 0, offset: mutable u64 = start| -> (entries, cursor):
                    if entries.count > 0:
                        previous: PageExtent = entries[entries.count - 1]
                        raise RootError.Conflict if not before(previous, change.channel, change.address) or (change.expire_before and previous.channel == change.channel)
                    while cursor < old.count and before(old[cursor], change.channel, change.address) |cursor, entries|:
                        entries.push(old[cursor]) if old[cursor].channel != change.channel or not change.expire_before
                        cursor += 1
                    if cursor < old.count and old[cursor].channel == change.channel and old[cursor].address == change.address:
                        cursor += 1
                    raise RootError.Exhausted if change.bytes.len.u64() > 0x7fffffffffffffff - offset
                    entries.push(PageExtent{channel: change.channel, address: change.address, offset: offset, length: change.bytes.len.u64(), checksum: StoreRoots::checksum(change.bytes)})
                    offset <- offset + change.bytes.len.u64()
            raise RootError.Exhausted if prefix.count + old.count - position > (budget - 16) / 40
            for item in old[position:old.count] |result: mutable darray[PageExtent] = prefix| -> result:
                result.push(item)

        def write(path: cstr, request: Publication, clock: u64, start: u64, old: darray[PageExtent], changes: darray[PageChange]&, budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            entries: darray[PageExtent] = try merged(old, start, changes, budget)
            data: darray[u8] =
                for change in changes |data: mutable darray[u8] = []| -> data:
                    for byte in change.bytes |data|:
                        data.push(byte)
            try publish(path, request, clock, start, entries, data[0:data.count])

        def publish(path: cstr, request: Publication, clock: u64, start: u64, entries: darray[PageExtent], data: view[u8]) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            root: StoreRoot =
                manifest: darray[u8] =
                    for item in entries |record: mutable darray[u8] = StoreRoots::append_word([], Magic).append_word(clock)| -> record:
                        record <- record.append_word(item.channel).append_word(item.address).append_word(item.offset).append_word(item.length).append_word(item.checksum)
                try StorePublication::commit_extents(path, request, start, data, manifest[0:manifest.count])
            PageDirectory{root: root, end_offset: root.offset + root.length, clock: clock, entries: entries}
