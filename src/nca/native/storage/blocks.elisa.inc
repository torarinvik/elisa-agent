"""
Flat directories contain consecutive 40-byte extent records. A blocked
directory instead contains a sequence of (count, offset, CRC) triples.
Zero offset means that the records follow the triple. A nonzero offset
always names immutable records before this manifest, never another triple.
"""

struct IndexBlock:
    offset: u64
    checksum: u64

struct DirectoryIndex:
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

        def read(stream: mutable void&, root: StoreRoot, format: u64, budget: usize) -> DirectoryIndex error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires root.length >= 16 and budget >= 16
            raise RootError.Unsupported if format != Flat and format != Blocked
            raise RootError.Corrupt if format == Flat and (root.length - 16) % 40 != 0
            while cursor < root.length |cursor: mutable u64 = 16, entries: mutable darray[PageExtent] = [], blocks: mutable darray[IndexBlock] = [], stream| -> DirectoryIndex{entries: entries, blocks: blocks}:
                count, offset, expected =
                    if format == Blocked:
                        raise RootError.Corrupt if root.length - cursor < 24
                        header: mutable u8[24] = []
                        try filled(stream, root.offset + cursor, header[0:24])
                        (StoreRoots::read_word(header[0:24], 0), StoreRoots::read_word(header[0:24], 8), StoreRoots::read_word(header[0:24], 16))
                    else:
                        remaining: u64 = (root.length - cursor) / 40
                        (remaining if remaining < Capacity.u64() else Capacity.u64(), 0.u64(), 0.u64())
                cursor += 24 if format == Blocked
                raise RootError.Corrupt if count == 0 or count > Capacity.u64()
                raise RootError.Exhausted if entries.count + count.usize() > (budget - 16) / 40
                limit: u64 = root.offset if offset == 0 else offset
                buffer: u8[4000] =
                    block, data =
                        size: u64 = count * 40
                        if offset == 0:
                            raise RootError.Corrupt if size > root.length - cursor
                        else:
                            raise RootError.Corrupt if offset < StoreRoots::DataStart or offset > root.offset or size > root.offset - offset
                        location: u64 = root.offset + cursor if offset == 0 else offset
                        cursor += size if offset == 0
                        raise RootError.Corrupt if count < Capacity.u64() and cursor != root.length
                        buffer: mutable u8[4000] = []
                        try filled(stream, location, buffer[0:size.usize()])
                        (IndexBlock{offset: location, checksum: StoreRoots::checksum(buffer[0:size.usize()])}, buffer)
                    raise RootError.Corrupt if format == Blocked and block.checksum != expected
                    blocks.push(block)
                    data
                for index in 0..<count.usize() |entries|:
                    item: PageExtent = try extent(buffer[40 * index:40 * index + 40], limit)
                    raise RootError.Corrupt if entries.count > 0 and not before(entries[entries.count - 1], item.channel, item.address)
                    entries.push(item)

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
                        record <- record.append_word(item.channel).append_word(item.address).append_word(item.offset).append_word(item.length).append_word(item.checksum)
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
