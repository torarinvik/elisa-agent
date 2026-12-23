include "std:collections.elisa"
include "./publication.elisa.inc"
using StoreRoots::append_word

struct PageExtent:
    channel: u64
    address: u64
    offset: u64
    length: u64
    checksum: u64

include "./blocks.elisa.inc"

struct PageDirectory:
    root: StoreRoot
    end_offset: u64
    clock: u64
    entries: darray[PageExtent]
    blocks: darray[IndexBlock]

# This type cannot be passed to the full-directory writer.
struct PageSnapshot:
    root: StoreRoot
    clock: u64
    total: usize
    firsts: darray[PageExtent]
    blocks: darray[IndexBlock]

struct DirectoryScan:
    directory: PageDirectory
    total: usize

struct PageChange:
    channel: u64
    address: u64
    bytes: view[u8]
    expire_before: bool = false

struct PackedFrame:
    rows: darray[u64]
    data: darray[u8]

struct PageReceipt:
    store: u64
    generation: u64
    transaction: u64
    clock: u64
    entries: usize

module PageReceipts:
    public:
        def counted(directory: PageDirectory&, total_entries: usize) -> PageReceipt:
            PageReceipt{store: directory.root.store, generation: directory.root.generation, transaction: directory.root.transaction, clock: directory.clock, entries: total_entries}

        def receipt(snapshot: PageSnapshot&) -> PageReceipt:
            PageReceipt{store: snapshot.root.store, generation: snapshot.root.generation, transaction: snapshot.root.transaction, clock: snapshot.clock, entries: snapshot.total}

        def of(directory: PageDirectory&) -> PageReceipt:
            counted(directory, directory.entries.count)

include "./checkpoint.elisa.inc"

extend IndexedPages:
    private:
        def scanned(path: cstr, budget: usize, mode: DirectoryMode) -> DirectoryScan error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            empty: LookupIndex = LookupIndex{heads: {}, links: []}
            try read_directory(stream, budget, mode, &empty)

    public:
        # Read and validate metadata once per snapshot. No page bodies are fetched.
        def opened(path: cstr, budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            scan: DirectoryScan = try scanned(path, budget, DirectoryMode.Full)
            scan.directory

        def inspect(path: cstr, budget: usize) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            scan: DirectoryScan = try scanned(path, budget, DirectoryMode.Exact)
            PageReceipts::counted(&scan.directory, scan.total)

        def snapshot(path: cstr, budget: usize) -> PageSnapshot error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            scan: DirectoryScan = try scanned(path, budget, DirectoryMode.Sparse)
            PageSnapshot{root: scan.directory.root, clock: scan.directory.clock, total: scan.total, firsts: scan.directory.entries, blocks: scan.directory.blocks}

        def lookup(path: cstr, snapshot: PageSnapshot&, channel: u64, bound: u64) -> PageExtent? error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            index: usize =
                limit: usize = upper_bound(&snapshot.firsts, channel, bound)
                return null if limit == 0
                limit - 1
            try DirectoryBlocks::predecessor(path, snapshot.blocks[index], snapshot.root.offset, channel, bound)

        def advance(path: cstr, snapshot: PageSnapshot&, transaction: u64, clock: u64, changes: darray[PageChange]&, budget: usize) -> PageSnapshot error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try apply_changes(path, CheckpointVersion.Snapshot(snapshot.root), transaction, clock, changes, budget)

        # Own the bytes and cumulative ends together. Every publication still
        # validates the supplied version against the live checkpoint.
        def bind_pages(changes: darray[PageChange]&, budget: usize) -> PackedFrame error[RootError] can[Memory.Allocate, Abort.Panic]:
            can PageWrites with StructuredWrites(changes):
                try validate_page_order(changes.count, budget)
            data: darray[u8] = try packed_payload(changes, budget)
            rows: darray[u64] =
                for change in changes |words: mutable darray[u64] = [], end_offset: mutable u64 = 0| -> words:
                    end_offset += change.bytes.len.u64()
                    words <- words.push(change.channel).push(change.address).push(end_offset).push(1 if change.expire_before else 0)
            PackedFrame{rows: rows, data: data}

        def apply_changes(path: cstr, version: CheckpointVersion, transaction: u64, clock: u64, changes: darray[PageChange]&, budget: usize) -> PageSnapshot error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            data: darray[u8] = try packed_payload(changes, budget)
            can PageWrites with StructuredWrites(changes):
                return try commit(path, version, transaction, clock, changes.count, data[0:data.count], budget)

    private:
        def upper_bound(entries: darray[PageExtent]&, channel: u64, bound: u64) -> usize can[Abort.Panic]:
            while low < high |low: mutable usize = 0, high: mutable usize = entries.count| -> low:
                middle: usize = low + (high - low) / 2
                item: PageExtent = entries[middle]
                if item.channel < channel or (item.channel == channel and item.address <= bound):
                    low <- middle + 1
                else:
                    high <- middle

    public:
        # Greatest address no higher than the requested bound in a single channel.
        def latest(directory: PageDirectory&, channel: u64, bound: u64) -> PageExtent? can[Abort.Panic]:
            limit: usize = upper_bound(&directory.entries, channel, bound)
            return null if limit == 0 or directory.entries[limit - 1].channel != channel
            directory.entries[limit - 1]

        # Published extents are immutable. The file must remain in place throughout
        # the snapshot's lifetime. Never return unverified bytes to a caller.
        def fetched(path: cstr, item: PageExtent, budget: usize) -> darray[u8] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            try loaded_extent(stream, item, budget)

        def read_into(path: cstr, points: darray[PageLookup]&, ends: mutable view[i64], output: mutable view[u8], budget: usize) -> PageReceipt error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Exhausted if points.count > ends.len
            requested = LookupKeys::structured(points) can[Global.Read, Global.Write, Memory.Allocate, Abort.Panic]
            try read_requests(path, &requested, ends, output, budget) can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]

        def read_encoded_into(path: cstr, pairs: view[u64], ends: mutable view[i64], output: mutable view[u8], budget: usize) -> PageReceipt error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if pairs.len % 2 != 0
            raise RootError.Exhausted if pairs.len / 2 > ends.len
            requested = LookupKeys::encoded(pairs) can[Global.Read, Global.Write, Memory.Allocate, Abort.Panic]
            try read_requests(path, &requested, ends, output, budget) can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]

    private:
        def read_requests(path: cstr, requested: LookupIndex&, ends: mutable view[i64], output: mutable view[u8], budget: usize) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            scan: DirectoryScan = try read_directory(stream, budget, DirectoryMode.Exact, requested)
            directory: PageDirectory = scan.directory
            # Resolve once against this snapshot. Only publish ends after every
            # extent has passed its checksum, including repeated and empty pages.
            matches, total =
                for request in requested.links |matches: mutable darray[usize?] = [], total: mutable usize = 0| -> (matches, total):
                    limit = upper_bound(&directory.entries, request.point.channel, request.point.address)
                    if limit > 0 and directory.entries[limit - 1].channel == request.point.channel and directory.entries[limit - 1].address == request.point.address:
                        total <-
                            length = directory.entries[limit - 1].length
                            raise RootError.Exhausted if length > (output.len - total).u64()
                            total + length.usize()
                        matches.push(limit - 1)
                    else:
                        matches.push(null)
            payload: darray[u8] =
                for match_index in matches |data: mutable darray[u8] = [0 for _ in 0..<total], offset: mutable usize = 0, stream| -> data:
                    if match_index is place:
                        item = directory.entries[place]
                        try fill_at(stream, item, data[0:data.count], offset)
                        offset <- offset + item.length.usize()
            for index, match_index in matches.enumerate() |ends, cursor: mutable i64 = 0|:
                ends[index] <- |cursor|
                    if match_index is place:
                        cursor <- cursor + directory.entries[place].length.i64()
                        cursor
                    else:
                        -1
            for index, byte in payload.enumerate() |output|:
                output[index] <- byte
            PageReceipts::counted(&directory, scan.total)

        def read_directory(stream: mutable void&, budget: usize, mode: DirectoryMode, requested: LookupIndex&) -> DirectoryScan error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            header: DirectoryHeader = try opened_header(stream, budget)
            index: DirectoryIndex = try DirectoryBlocks::read(stream, header, mode, requested)
            DirectoryScan{directory: PageDirectory{root: header.root, end_offset: header.end_offset, clock: header.clock, entries: index.entries, blocks: index.blocks}, total: index.total}

        def opened_header(stream: mutable void&, budget: usize, version: CheckpointVersion? = null, transaction: u64 = 0, payload: u64 = 0) -> DirectoryHeader error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if not PosixFile::lock_shared(stream)
            base: CheckpointBase = |stream|
                if version is requested:
                    try StoreRecovery::matched(stream, requested, transaction, payload)
                else:
                    try StoreRecovery::verified_base(stream)
            try directory_header(stream, base, budget)

        # The directory of a root whose manifest is whole.
        def directory_header(stream: mutable void&, base: CheckpointBase, budget: usize) -> DirectoryHeader error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            root: StoreRoot = base.root
            raise RootError.Corrupt if root.length < 16
            raise RootError.Exhausted if root.length > budget.u64()
            header: mutable u8[16] = []
            raise RootError.Storage if fseek(stream, root.offset.isize(), FILEIO_SEEK_SET) != 0 or fread((&header[0]).cast[mutable void&], 1, 16, stream) != 16
            format: u64 = StoreRoots::read_word(header[0:16], 0)
            raise RootError.Unsupported if format != DirectoryBlocks::Flat and format != DirectoryBlocks::Blocked and format != DirectoryBlocks::Runs
            raise RootError.Corrupt if format == DirectoryBlocks::Flat and (root.length - 16) % 40 != 0
            DirectoryHeader{root: root, end_offset: base.append_offset, clock: StoreRoots::read_word(header[0:16], 8), format: format, entry_limit: (budget - 16) / 40}

        def loaded_extent(stream: mutable void&, item: PageExtent, budget: usize) -> darray[u8] error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Exhausted if item.length > budget.u64()
            bytes: mutable darray[u8] = [0 for _ in 0..<item.length.usize()]
            try fill_at(stream, item, bytes[0:bytes.count], 0)
            bytes

        # Check the extent before narrowing its on-disk length or forming a slice.
        def fill_at(stream: mutable void&, item: PageExtent, buffer: mutable view[u8], offset: usize) -> void error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Corrupt if offset > buffer.len or item.length > (buffer.len - offset).u64()
            target: mutable view[u8] = buffer[offset:offset + item.length.usize()]
            if item.length == target.len.u64():
                try fill(stream, item, target)
            else:
                raise RootError.Corrupt

        # Only fill private staging storage. A short read or bad checksum
        # must leave the caller's output untouched.
        def fill(stream: mutable void&, item: PageExtent, target: mutable view[u8]) -> void error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires item.length == target.len.u64()
            raise RootError.Corrupt if item.offset < StoreRoots::DataStart or item.offset > 0x7fffffffffffffff or item.length > 0x7fffffffffffffff - item.offset
            if target.len > 0:
                raise RootError.Storage if fseek(stream, item.offset.isize(), FILEIO_SEEK_SET) != 0 or fread((&target[0]).cast[mutable void&], 1, target.len, stream) != target.len
            raise RootError.Corrupt if StoreRoots::checksum(target[0:target.len]) != item.checksum

    public:
        def create(path: cstr, identity: u64, transaction: u64, clock: u64, changes: darray[PageChange]&, budget: usize = 0x7fffffffffffffff) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            request: Publication = Publication{store: identity, previous: null, transaction: transaction}
            try write(path, request, clock, StoreRoots::DataStart, [], [], changes, budget)

        def update(path: cstr, directory: PageDirectory&, transaction: u64, clock: u64, changes: darray[PageChange]&, budget: usize = 0x7fffffffffffffff) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if clock < directory.clock
            request: Publication = Publication{store: directory.root.store, previous: directory.root.generation, transaction: transaction}
            try write(path, request, clock, directory.end_offset, directory.entries, directory.blocks, changes, budget)

        # Each unsigned row is (channel, address, cumulative payload end,
        # expire-before flag). The publisher can borrow the entire payload.
        def create_encoded(path: cstr, identity: u64, transaction: u64, clock: u64, rows: view[u64], payload: view[u8], budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            request: Publication = Publication{store: identity, previous: null, transaction: transaction}
            try write_encoded(path, request, clock, StoreRoots::DataStart, [], [], rows, payload, budget)

        def update_encoded(path: cstr, directory: PageDirectory&, transaction: u64, clock: u64, rows: view[u64], payload: view[u8], budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if clock < directory.clock
            request: Publication = Publication{store: directory.root.store, previous: directory.root.generation, transaction: transaction}
            try write_encoded(path, request, clock, directory.end_offset, directory.entries, directory.blocks, rows, payload, budget)

        def advance_encoded(path: cstr, snapshot: PageSnapshot&, transaction: u64, clock: u64, rows: view[u64], payload: view[u8], budget: usize) -> PageSnapshot error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try apply_encoded(path, CheckpointVersion.Snapshot(snapshot.root), transaction, clock, rows, payload, budget)

        def apply_encoded(path: cstr, version: CheckpointVersion, transaction: u64, clock: u64, rows: view[u64], payload: view[u8], budget: usize) -> PageSnapshot error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            count: usize = try checked_rows(rows, payload, budget)
            can PageWrites with PackedWrites(rows, payload):
                return try commit(path, version, transaction, clock, count, payload, budget)

    private:
        def write_encoded(path: cstr, request: Publication, clock: u64, start: u64, old: darray[PageExtent], previous: darray[IndexBlock], rows: view[u64], payload: view[u8], budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            entries: darray[PageExtent] = try merge_packed(old, start, rows, payload, budget, [], [])
            try publish(path, request, clock, start, old, previous, entries, payload)

        def merge_packed[@owner](old: darray[PageExtent], start: u64, rows: view[u64], payload: view[u8], budget: usize, removed: darray[bool], spare: darray[PageExtent] @owner) -> darray[PageExtent] @owner error[RootError] can[Abort.Panic, Memory.Allocate]:
            count: usize = try checked_rows(rows, payload, budget)
            can PageWrites with PackedWrites(rows, payload):
                return try merge_writes[owner](old, start, count, budget, removed, spare)

        def checked_rows(rows: view[u64], payload: view[u8], budget: usize) -> usize error[RootError] can[Abort.Panic]:
            raise RootError.Conflict if rows.len % 4 != 0
            count: usize = rows.len / 4
            raise RootError.Exhausted if budget < 16 or count > (budget - 16) / 40
            # Monotone ends and an exact final end bound every borrowed slice.
            raise RootError.Conflict if:
                (0 if count == 0 else rows[rows.len - 2]) != payload.len.u64()
                any index in 0..<count where rows[4 * index + 3] > 1 or (index > 0 and rows[4 * index + 2] < rows[4 * index - 2])
            count

        def merged(old: darray[PageExtent], start: u64, changes: darray[PageChange]&, budget: usize) -> darray[PageExtent] error[RootError] can[Abort.Panic, Memory.Allocate]:
            can PageWrites with StructuredWrites(changes):
                return try merge_writes(old, start, changes.count, budget, [], [])

        # Merge a strictly ordered write set. Only the first write to a channel
        # can discard earlier addresses. All other old extents are shared.
        # A transaction may discard expired rows during the merge and reuse
        # a distinct output buffer from an earlier private generation.
        def merge_writes[@owner](old: darray[PageExtent], start: u64, count: usize, budget: usize, removed: darray[bool], spare: mutable darray[PageExtent] @owner) -> darray[PageExtent] @owner error[RootError] can[PageWrites, Abort.Panic, Memory.Allocate]:
            raise RootError.Exhausted if budget < 16 or count > (budget - 16) / 40
            raise RootError.Corrupt if removed.count != 0 and removed.count != old.count
            spare <- spare.clear()
            prefix, position =
                for index in 0..<count |entries: mutable darray[PageExtent] = spare, cursor: mutable usize = 0, offset: mutable u64 = start| -> (entries, cursor):
                    change: PageChange = PageWrites.change(index)
                    if entries.count > 0:
                        previous: PageExtent = entries[entries.count - 1]
                        raise RootError.Conflict if not DirectoryBlocks::before(previous, change.channel, change.address) or (change.expire_before and previous.channel == change.channel)
                    while cursor < old.count and DirectoryBlocks::before(old[cursor], change.channel, change.address) |cursor, entries|:
                        if removed.count == 0 or not removed[cursor]:
                            entries.push(old[cursor]) if old[cursor].channel != change.channel or not change.expire_before
                        cursor += 1
                    if cursor < old.count and old[cursor].channel == change.channel and old[cursor].address == change.address:
                        cursor += 1
                    raise RootError.Exhausted if change.bytes.len.u64() > 0x7fffffffffffffff - offset
                    entries.push(PageExtent{channel: change.channel, address: change.address, offset: offset, length: change.bytes.len.u64(), checksum: StoreRoots::checksum(change.bytes)})
                    offset <- offset + change.bytes.len.u64()
            raise RootError.Exhausted if prefix.count > (budget - 16) / 40
            for index, item in old[position:old.count].enumerate() |result: mutable darray[PageExtent] = prefix| -> result:
                if removed.count == 0 or not removed[position + index]:
                    raise RootError.Exhausted if result.count == (budget - 16) / 40
                    result.push(item)

        def packed_payload(changes: darray[PageChange]&, budget: usize) -> darray[u8] error[RootError] can[Memory.Allocate, Abort.Panic]:
            raise RootError.Exhausted if budget < 16 or changes.count > (budget - 16) / 40
            for change in changes |data: mutable darray[u8] = []| -> data:
                raise RootError.Exhausted if change.bytes.len > 0x7fffffffffffffff - data.count
                data <- data.extend(change.bytes)

        def write(path: cstr, request: Publication, clock: u64, start: u64, old: darray[PageExtent], previous: darray[IndexBlock], changes: darray[PageChange]&, budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            entries: darray[PageExtent] = try merged(old, start, changes, budget)
            data: darray[u8] = try packed_payload(changes, budget)
            try publish(path, request, clock, start, old, previous, entries, data[0:data.count])

        def publish(path: cstr, request: Publication, clock: u64, start: u64, old: darray[PageExtent], previous: darray[IndexBlock], entries: darray[PageExtent], data: view[u8]) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            index: EncodedIndex = DirectoryBlocks::encode(clock, start + data.len.u64(), &old, &previous, &entries)
            root: StoreRoot = try StorePublication::commit_extents(path, request, start, data, index.bytes[0:index.bytes.count])
            PageDirectory{root: root, end_offset: root.offset + root.length, clock: clock, entries: entries, blocks: index.blocks}

include "./compaction.elisa.inc"
