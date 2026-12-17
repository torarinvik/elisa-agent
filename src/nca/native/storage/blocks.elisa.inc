"""
Flat directories contain consecutive 40-byte extent records. A blocked
directory instead contains a sequence of (count, offset, CRC) triples.
Zero offset means that the records follow the triple. A nonzero offset
always names immutable records before this manifest, never another triple.
"""

struct PageLookup:
    channel: u64
    address: u64

struct LookupChain:
    point: PageLookup
    earlier: usize

struct LookupIndex:
    heads: dict[u64, usize]
    links: darray[LookupChain]

module LookupKeys:
    private:
        def hash(channel: u64, address: u64) -> u64:
            ctx_hash_u64(channel) ^ address

        effect Requests:
            def point(index: usize) -> PageLookup

        handler static Structured(points: darray[PageLookup]&) for Requests:
            def point(index: usize) -> PageLookup:
                points[index]

        handler static Packed(pairs: view[u64]) for Requests:
            def point(index: usize) -> PageLookup:
                PageLookup{channel: pairs[2 * index], address: pairs[2 * index + 1]}

        # Links retain request order even when keys collide or repeat.
        def indexed(count: usize) -> LookupIndex can[Requests, Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            for index in 0..<count |heads: mutable dict[u64, usize] = {}, links: mutable darray[LookupChain] = []| -> LookupIndex{heads: heads, links: links}:
                request: (point: PageLookup, key: u64) =
                    point = Requests.point(index)
                    (point, hash(point.channel, point.address))
                links.push(LookupChain{point: request.point, earlier: get heads[request.key] else 0})
                heads <- heads.put(request.key, links.count) can Global{Read,Write}

    public:
        def structured(points: darray[PageLookup]&) -> LookupIndex can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            can Requests with Structured(points):
                return indexed(points.count) can[Global.Read, Global.Write, Memory.Allocate, Abort.Panic]

        def encoded(pairs: view[u64]) -> LookupIndex can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            requires pairs.len % 2 == 0
            can Requests with Packed(pairs):
                return indexed(pairs.len / 2) can[Global.Read, Global.Write, Memory.Allocate, Abort.Panic]

        def contains(requested: LookupIndex&, item: PageExtent) -> bool can[Abort.Panic]:
            return false if requested.links.count == 0
            if requested.links.count == 1:
                only: PageLookup = requested.links[0].point
                return only.channel == item.channel and only.address == item.address
            while cursor > 0 |cursor: mutable usize = get requested.heads[hash(item.channel, item.address)] else 0| -> false:
                link: LookupChain = requested.links[cursor - 1]
                return true if link.point.channel == item.channel and link.point.address == item.address
                cursor <- link.earlier

struct IndexBlock:
    count: usize
    offset: u64
    checksum: u64

enum DirectoryMode:
    Full
    Sparse
    Exact

struct DirectoryHeader:
    root: StoreRoot
    end_offset: u64
    clock: u64
    format: u64

# One forward scan over a locked manifest. Shared leaves can lie far
# away, so retain nearby descriptors across seeks to those leaves.
struct DirectoryWindow:
    start: mutable u64
    bytes: mutable u8[4096]

struct DirectoryLeaf:
    block: IndexBlock
    next: u64
    count: usize
    items: PageExtent[100]

struct DirectoryIndex:
    total: usize
    entries: darray[PageExtent]
    blocks: darray[IndexBlock]

struct EncodedIndex:
    bytes: darray[u8]
    blocks: darray[IndexBlock]

module DirectoryBlocks:
    public:
        const Flat: u64 = 0x014547415041434e
        const Blocked: u64 = 0x024547415041434e
        const Runs: u64 = 0x034547415041434e
        const Capacity: usize = 100

        def read(stream: mutable void&, header: DirectoryHeader, budget: usize, mode: DirectoryMode, requested: LookupIndex&) -> DirectoryIndex error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires header.root.length >= 16 and budget >= 16
            match mode:
                DirectoryMode.Full:
                    can Selection with AllEntries():
                        return try scan(stream, header, budget)
                DirectoryMode.Sparse:
                    can Selection with FirstEntries():
                        return try scan(stream, header, budget)
                DirectoryMode.Exact:
                    can Selection with RequestedEntries(requested):
                        return try scan(stream, header, budget)

    private:
        # Only retention varies. Every policy checks every record, including
        # leaves that contain none of the requested pages.
        effect Selection:
            def keep_blocks() -> bool
            def retain(entries: mutable darray[PageExtent], items: view[PageExtent]) -> darray[PageExtent]

        handler static AllEntries() for Selection:
            def keep_blocks() -> bool:
                true

            def retain(entries: mutable darray[PageExtent], items: view[PageExtent]) -> darray[PageExtent]:
                entries.extend(items)
                entries

        handler static FirstEntries() for Selection:
            def keep_blocks() -> bool:
                true

            def retain(entries: mutable darray[PageExtent], items: view[PageExtent]) -> darray[PageExtent]:
                entries <- entries.push(items[0])
                entries

        handler static RequestedEntries(requested: LookupIndex&) for Selection:
            def keep_blocks() -> bool:
                false

            def retain(entries: mutable darray[PageExtent], items: view[PageExtent]) -> darray[PageExtent]:
                return entries if requested.links.count == 0
                for item in items |entries| -> entries:
                    entries.push(item) if LookupKeys::contains(requested, item)

        def scan(stream: mutable void&, header: DirectoryHeader, budget: usize) -> DirectoryIndex error[RootError] can[Selection, Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires header.root.length >= 16 and budget >= 16
            keep_blocks: bool = Selection.keep_blocks()
            while cursor < header.root.length |cursor: mutable u64 = 16, window: mutable DirectoryWindow = DirectoryWindow{start: 0, bytes: []}, total: mutable usize = 0, previous: mutable PageExtent? = null, entries: mutable darray[PageExtent] = [], blocks: mutable darray[IndexBlock] = [], stream| -> DirectoryIndex{total: total, entries: entries, blocks: blocks}:
                leaf: DirectoryLeaf = try decoded(stream, header, &window, cursor, (budget - 16) / 40 - total, previous, keep_blocks)
                cursor <- leaf.next
                total += leaf.count
                previous <- leaf.items[leaf.count - 1]
                blocks.push(leaf.block) if keep_blocks
                entries <- Selection.retain(entries, leaf.items[0:leaf.count])

    public:
        # Validate the complete leaf before a reader selects entries or a
        # writer shares it. The previous key checks order across leaves.
        def decoded(stream: mutable void&, header: DirectoryHeader, window: mutable DirectoryWindow&, cursor: mutable u64, remaining_entries: usize, previous: PageExtent?, keep_checksum: bool) -> DirectoryLeaf error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires cursor >= 16 and cursor < header.root.length
            count, offset, expected = |stream, window|
                if header.format != Flat:
                    raise RootError.Corrupt if header.root.length - cursor < 24
                    if window.start == 0 or cursor < window.start or cursor - window.start > 4096 - 24:
                        window.start <- cursor
                        remaining: u64 = header.root.length - cursor
                        try filled(stream, header.root.offset + cursor, window.bytes[0:(remaining.usize() if remaining < 4096 else 4096)])
                    start: usize = (cursor - window.start).usize()
                    bytes: view[u8] = window.bytes[0:4096]
                    (StoreRoots::read_word(bytes, start), StoreRoots::read_word(bytes, start + 8), StoreRoots::read_word(bytes, start + 16))
                else:
                    remaining: u64 = (header.root.length - cursor) / 40
                    (remaining if remaining < Capacity.u64() else Capacity.u64(), 0.u64(), 0.u64())
            cursor += 24 if header.format != Flat
            raise RootError.Corrupt if count == 0 or count > Capacity.u64()
            raise RootError.Exhausted if count.usize() > remaining_entries
            block, buffer = |cursor, stream|
                block, data = |cursor, stream|
                    size: u64 = count * 40
                    if offset == 0:
                        raise RootError.Corrupt if size > header.root.length - cursor
                    else:
                        raise RootError.Corrupt if offset < StoreRoots::DataStart or offset > header.root.offset or size > header.root.offset - offset
                    location: u64 = header.root.offset + cursor if offset == 0 else offset
                    cursor += size if offset == 0
                    raise RootError.Corrupt if header.format != Runs and count < Capacity.u64() and cursor != header.root.length
                    buffer: mutable u8[4000] = []
                    try filled(stream, location, buffer[0:size.usize()])
                    (IndexBlock{count: count.usize(), offset: location, checksum: StoreRoots::checksum(buffer[0:size.usize()]) if keep_checksum or header.format != Flat else 0}, buffer)
                raise RootError.Corrupt if header.format != Flat and block.checksum != expected
                (block, data)
            items: PageExtent[100] =
                for index in 0..<count.usize() |items: mutable PageExtent[100] = [], prior: mutable PageExtent? = previous| -> items:
                    item: PageExtent = try extent(buffer[40 * index:40 * index + 40], header.root.offset if offset == 0 else offset)
                    if prior is last:
                        raise RootError.Corrupt if not before(last, item.channel, item.address)
                    items[index] <- item
                    prior <- item
            DirectoryLeaf{block: block, next: cursor, count: count.usize(), items: items}

        # A sparse snapshot retains each block's first key and CRC. Only
        # the candidate block needs to be read again for a predecessor.
        def predecessor(path: cstr, block: IndexBlock, limit: u64, channel: u64, bound: u64) -> PageExtent? error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            count: usize = block.count
            raise RootError.Corrupt if count == 0 or count > Capacity
            buffer: u8[4000] =
                stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
                defer block:
                    _ = fclose(stream)
                try verified(stream, block, count)
            for index in 0..<count |result: mutable PageExtent? = null| -> result:
                item: PageExtent = try extent(buffer[40 * index:40 * index + 40], limit)
                break if item.channel > channel or (item.channel == channel and item.address > bound)
                result <- item if item.channel == channel

        def verified(stream: mutable void&, block: IndexBlock, count: usize) -> u8[4000] error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires count > 0 and count <= Capacity
            bytes: mutable u8[4000] = []
            try filled(stream, block.offset, bytes[0:count * 40])
            raise RootError.Corrupt if StoreRoots::checksum(bytes[0:count * 40]) != block.checksum
            bytes

        def before(item: PageExtent, channel: u64, address: u64) -> bool:
            item.channel < channel or (item.channel == channel and item.address < address)

    private:
        def filled(stream: mutable void&, offset: u64, target: mutable view[u8]) -> void error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires target.len > 0
            raise RootError.Storage if fseek(stream, offset.isize(), FILEIO_SEEK_SET) != 0 or fread((&target[0]).cast[mutable void&], 1, target.len, stream) != target.len

        def extent(bytes: view[u8], limit: u64) -> PageExtent error[RootError] can[Abort.Panic]:
            requires bytes.len == 40
            item: PageExtent = PageExtent{channel: StoreRoots::read_word(bytes, 0), address: StoreRoots::read_word(bytes, 8), offset: StoreRoots::read_word(bytes, 16), length: StoreRoots::read_word(bytes, 24), checksum: StoreRoots::read_word(bytes, 32)}
            raise RootError.Corrupt if item.offset < StoreRoots::DataStart or item.offset > limit or item.length > limit - item.offset
            item

    public:
        def appended(record: mutable darray[u8], item: PageExtent) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            record.append_word(item.channel).append_word(item.address).append_word(item.offset).append_word(item.length).append_word(item.checksum)

        # Compare metadata exactly. Checksums protect the bytes on disk and
        # are never used to decide whether two pages are interchangeable.
        def encode(clock: u64, location: u64, old: darray[PageExtent]&, previous: darray[IndexBlock]&, entries: darray[PageExtent]&) -> EncodedIndex can[Abort.Panic, Memory.Allocate]:
            plan: darray[IndexBlock] =
                candidate: darray[IndexBlock] = shifted(old, previous, entries)
                saved: usize = (total + block.count for block in candidate if block.offset != 0 with total: usize = 0)
                candidate if saved * 40 > candidate.count * 24 else inline_blocks([], entries.count)
            blocked: bool = any block in plan where block.offset != 0
            format: u64 =
                if not blocked:
                    Flat
                elif any index in 1..<plan.count where plan[index - 1].count != Capacity:
                    Runs
                else:
                    Blocked
            for block in plan |start: mutable usize = 0, record: mutable darray[u8] = StoreRoots::append_word([], format).append_word(clock), blocks: mutable darray[IndexBlock] = []| -> EncodedIndex{bytes: record, blocks: blocks}:
                if block.offset != 0:
                    record <- record.append_word(block.count.u64()).append_word(block.offset).append_word(block.checksum)
                    blocks <- blocks.push(block)
                else:
                    if blocked:
                        record <- record.append_word(block.count.u64()).append_word(0).append_word(0)
                    first: usize = record.count
                    record <- serialized(record, entries[start:start + block.count])
                    checksum: u64 = StoreRoots::checksum(record[first:record.count])
                    if blocked:
                        for shift in 0..<8 |record|:
                            record[first - 8 + shift] <- ((checksum >> (8 * shift).u64()) & 255).u8()
                    blocks <- blocks.push(IndexBlock{count: block.count, offset: location + first.u64(), checksum: checksum})
                start += block.count

    private:
        def serialized(record: mutable darray[u8], items: view[PageExtent]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            for item in items |record| -> record:
                record <- appended(record, item)

        def inline_blocks(blocks: mutable darray[IndexBlock], count: usize) -> darray[IndexBlock] can[Abort.Panic, Memory.Allocate]:
            while remaining > 0 |remaining: mutable usize = count, blocks| -> blocks:
                length: usize = remaining if remaining < Capacity else Capacity
                blocks <- blocks.push(IndexBlock{offset: 0, count: length, checksum: 0})
                remaining -= length

        # Merge the sorted directories. Reuse only ranges within one
        # validated source leaf, never a range crossing a descriptor.
        def shifted(old: darray[PageExtent]&, previous: darray[IndexBlock]&, entries: darray[PageExtent]&) -> darray[IndexBlock] can[Abort.Panic, Memory.Allocate]:
            blocks, written =
                for block in previous[0:previous.count] |base: mutable usize = 0, next: mutable usize = 0, written: mutable usize = 0, blocks: mutable darray[IndexBlock] = []| -> (blocks, written):
                    while source < base + block.count and next < entries.count |source: mutable usize = base, next, written, blocks|:
                        if before(old[source], entries[next].channel, entries[next].address):
                            source += 1
                        elif different(old[source], entries[next]):
                            next += 1
                        else:
                            length: usize =
                                while source + count < base + block.count and next + count < entries.count and not different(old[source + count], entries[next + count]) |count: mutable usize = 1| -> count:
                                    count += 1
                            if length >= 16:
                                blocks <- inline_blocks(blocks, next - written)
                                blocks <- |blocks|
                                    checksum: u64 =
                                        if length == block.count:
                                            block.checksum
                                        else:
                                            bytes: darray[u8] = serialized([], entries[next:next + length])
                                            StoreRoots::checksum(bytes[0:bytes.count])
                                    blocks.push(IndexBlock{offset: block.offset + 40 * (source - base).u64(), count: length, checksum: checksum})
                                written <- next + length
                            source += length
                            next += length
                    base += block.count
            inline_blocks(blocks, entries.count - written)

        def different(left: PageExtent, right: PageExtent) -> bool:
            left.channel != right.channel or left.address != right.address or left.offset != right.offset or left.length != right.length or left.checksum != right.checksum
