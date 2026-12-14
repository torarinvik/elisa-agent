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

    public:
        def indexed(points: darray[PageLookup]&) -> LookupIndex can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
            for point in points |heads: mutable dict[u64, usize] = {}, links: mutable darray[LookupChain] = []| -> LookupIndex{heads: heads, links: links}:
                key: u64 = hash(point.channel, point.address)
                links.push(LookupChain{point: point, earlier: get heads[key] else 0})
                heads <- heads.put(key, links.count) can Global{Read,Write}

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
        const Capacity: usize = 100

        def read(stream: mutable void&, header: DirectoryHeader, budget: usize, mode: DirectoryMode, requested: LookupIndex&) -> DirectoryIndex error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires header.root.length >= 16 and budget >= 16
            while cursor < header.root.length |cursor: mutable u64 = 16, total: mutable usize = 0, previous: mutable PageExtent? = null, entries: mutable darray[PageExtent] = [], blocks: mutable darray[IndexBlock] = [], stream| -> DirectoryIndex{total: total, entries: entries, blocks: blocks}:
                leaf: DirectoryLeaf = try decoded(stream, header, cursor, (budget - 16) / 40 - total, previous, mode != DirectoryMode.Exact)
                cursor <- leaf.next
                total += leaf.count
                previous <- leaf.items[leaf.count - 1]
                blocks.push(leaf.block) if mode != DirectoryMode.Exact
                if mode == DirectoryMode.Sparse:
                    entries.push(leaf.items[0])
                else:
                    for item in leaf.items[0:leaf.count] |entries|:
                        entries.push(item) if mode == DirectoryMode.Full or LookupKeys::contains(requested, item)

        # Validate the complete leaf before a reader selects entries or a
        # writer shares it. The previous key checks order across leaves.
        def decoded(stream: mutable void&, header: DirectoryHeader, cursor: mutable u64, remaining_entries: usize, previous: PageExtent?, keep_checksum: bool) -> DirectoryLeaf error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires cursor >= 16 and cursor < header.root.length
            count, offset, expected = |stream|
                if header.format == Blocked:
                    raise RootError.Corrupt if header.root.length - cursor < 24
                    triple: mutable u8[24] = []
                    try filled(stream, header.root.offset + cursor, triple[0:24])
                    (StoreRoots::read_word(triple[0:24], 0), StoreRoots::read_word(triple[0:24], 8), StoreRoots::read_word(triple[0:24], 16))
                else:
                    remaining: u64 = (header.root.length - cursor) / 40
                    (remaining if remaining < Capacity.u64() else Capacity.u64(), 0.u64(), 0.u64())
            cursor += 24 if header.format == Blocked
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
                    raise RootError.Corrupt if count < Capacity.u64() and cursor != header.root.length
                    buffer: mutable u8[4000] = []
                    try filled(stream, location, buffer[0:size.usize()])
                    (IndexBlock{offset: location, checksum: StoreRoots::checksum(buffer[0:size.usize()]) if keep_checksum or header.format == Blocked else 0}, buffer)
                raise RootError.Corrupt if header.format == Blocked and block.checksum != expected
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
        def predecessor(path: cstr, block: IndexBlock, count: usize, limit: u64, channel: u64, bound: u64) -> PageExtent? error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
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
            blocked, shared =
                count: usize = (entries.count + Capacity - 1) / Capacity
                shared: darray[bool] = [unchanged(index * Capacity, old, entries) for index in 0..<count]
                saved: usize = (total + (40 * width(entries.count, index * Capacity) if reused else 0) for index, reused in shared.enumerate() with total: usize = 0)
                (saved > count * 24, shared)
            format: u64 = Blocked if blocked else Flat
            for index, reused in shared.enumerate() |record: mutable darray[u8] = StoreRoots::append_word([], format).append_word(clock), blocks: mutable darray[IndexBlock] = []| -> EncodedIndex{bytes: record, blocks: blocks}:
                start: usize = index * Capacity
                length: usize = width(entries.count, start)
                if blocked and reused:
                    block: IndexBlock = previous[index]
                    record <- record.append_word(length.u64()).append_word(block.offset).append_word(block.checksum)
                    blocks.push(block)
                else:
                    if blocked:
                        record <- record.append_word(length.u64()).append_word(0).append_word(0)
                    first: usize = record.count
                    for item in entries[start:start + length] |record|:
                        record <- appended(record, item)
                    checksum: u64 = StoreRoots::checksum(record[first:record.count])
                    if blocked:
                        for shift in 0..<8 |record|:
                            record[first - 8 + shift] <- ((checksum >> (8 * shift).u64()) & 255).u8()
                    blocks.push(IndexBlock{offset: location + first.u64(), checksum: checksum})

    private:
        def width(count: usize, start: usize) -> usize:
            requires start <= count
            count - start if count - start < Capacity else Capacity

        def unchanged(start: usize, old: darray[PageExtent]&, entries: darray[PageExtent]&) -> bool can[Abort.Panic]:
            requires start < entries.count
            return false if start >= old.count
            length: usize = width(entries.count, start)
            return false if width(old.count, start) != length
            not (any index in start..<(start + length) where different(old[index], entries[index]))

        def different(left: PageExtent, right: PageExtent) -> bool:
            left.channel != right.channel or left.address != right.address or left.offset != right.offset or left.length != right.length or left.checksum != right.checksum
