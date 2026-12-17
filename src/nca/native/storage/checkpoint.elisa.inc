# Merge the ordered write set with one verified leaf at a time. The
# draft owns only the new manifest and its sparse lookup metadata.
struct CheckpointDraft:
    record: mutable darray[u8]
    firsts: mutable darray[PageExtent]
    blocks: mutable darray[IndexBlock]
    total: mutable usize
    next: mutable usize
    offset: mutable u64

struct CheckpointLayout:
    start: u64
    location: u64
    capacity: usize

module IndexedPages:
    private:
        effect PageWrites:
            def change(index: usize) -> PageChange

        handler static StructuredWrites(changes: darray[PageChange]&) for PageWrites:
            def change(index: usize) -> PageChange:
                changes[index]

        # Bind only after checking every cumulative end and expiry flag.
        handler static PackedWrites(rows: view[u64], payload: view[u8]) for PageWrites:
            def change(index: usize) -> PageChange:
                row: view[u64] = rows[4 * index:4 * index + 4]
                start: usize = 0 if index == 0 else rows[4 * index - 2].usize()
                PageChange{channel: row[0], address: row[1], bytes: payload[start:row[2].usize()], expire_before: row[3] == 1}

        def validate_page_order(count: usize, budget: usize) -> void error[RootError] can[PageWrites, Abort.Panic]:
            raise RootError.Exhausted if budget < 16 or count > (budget - 16) / 40
            for index in 1..<count:
                prior: PageChange = PageWrites.change(index - 1)
                change: PageChange = PageWrites.change(index)
                raise RootError.Conflict if prior.channel > change.channel or (prior.channel == change.channel and (prior.address >= change.address or change.expire_before))

        def commit(path: cstr, version: CheckpointVersion, transaction: u64, clock: u64, count: usize, payload: view[u8], budget: usize) -> PageSnapshot error[RootError] can[PageWrites, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try validate_page_order(count, budget)
            start, draft =
                stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
                defer block:
                    _ = fclose(stream)
                header: DirectoryHeader = try opened_header(stream, budget, version, transaction, payload.len.u64())
                raise RootError.Conflict if clock < header.clock or header.root.store != version.store or header.root.generation != version.generation
                raise RootError.Exhausted if payload.len.u64() > 0x7fffffffffffffff - header.end_offset
                draft: CheckpointDraft = |stream|
                    layout: CheckpointLayout = CheckpointLayout{start: header.end_offset, location: header.end_offset + payload.len.u64(), capacity: header.entry_limit}
                    try encoded(stream, header, clock, count, layout)
                (header.end_offset, draft)
            root: StoreRoot =
                request: Publication = Publication{store: version.store, previous: version.generation, transaction: transaction}
                try StorePublication::commit_extents(path, request, start, payload, draft.record[0:draft.record.count])
            PageSnapshot{root: root, clock: clock, total: draft.total, firsts: draft.firsts, blocks: draft.blocks}

        # Stage new extents consecutively. Source blocks precede the new
        # manifest and therefore have offsets below layout.location.
        def encoded(stream: mutable void&, header: DirectoryHeader, clock: u64, count: usize, layout: CheckpointLayout) -> CheckpointDraft error[RootError] can[PageWrites, Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            draft: mutable CheckpointDraft =
                record: darray[u8] = StoreRoots::append_word([], DirectoryBlocks::Flat).append_word(clock)
                CheckpointDraft{record: record, firsts: [], blocks: [], total: 0, next: 0, offset: layout.start}
            while cursor < header.root.length |cursor: mutable u64 = 16, window: mutable DirectoryWindow = DirectoryWindow{start: 0, bytes: []}, remaining: mutable usize = layout.capacity, previous: mutable PageExtent? = null, draft, stream|:
                raise RootError.Corrupt if cursor < 16
                leaf: DirectoryLeaf = try DirectoryBlocks::decoded(stream, header, &window, cursor, remaining, previous, true)
                cursor <- leaf.next
                remaining <- remaining - leaf.block.count
                previous <- leaf.items[leaf.block.count - 1]
                if draft.total % DirectoryBlocks::Capacity == 0 and reusable(&leaf, cursor == header.root.length, count, draft.next):
                    raise RootError.Exhausted if leaf.block.count > layout.capacity - draft.total
                    draft.blocks <- draft.blocks.push(leaf.block)
                    draft.firsts <- draft.firsts.push(leaf.items[0])
                    draft.total += leaf.block.count
                else:
                    for item in leaf.items[0:leaf.block.count] |draft|:
                        draft <- try consumed(draft, layout, count, item)
            while draft.next < count |draft|:
                draft <- try inserted(draft, layout, PageWrites.change(draft.next))
            raise RootError.Conflict if draft.offset != layout.location
            if draft.blocks.count < draft.firsts.count:
                remaining = draft.total % DirectoryBlocks::Capacity
                raise RootError.Corrupt if remaining == 0
                draft.blocks <- draft.blocks.push(sealed(&draft.record, layout, remaining))
            if draft.record.count == 16 + draft.total * 40:
                draft
            else:
                try assembled(stream, clock, draft, layout.location)

        # Only an uneconomical shared reference needs another leaf read.
        # Dense replacements already have the exact flat representation.
        def assembled(stream: mutable void&, clock: u64, draft: mutable CheckpointDraft, location: u64) -> CheckpointDraft error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            draft.record <- |draft, stream|
                blocked: bool = draft.record.count + 24 * draft.blocks.count < 16 + 40 * draft.total
                format: u64 = DirectoryBlocks::Blocked if blocked else DirectoryBlocks::Flat
                for index in 0..<draft.blocks.count |record: mutable darray[u8] = StoreRoots::append_word([], format).append_word(clock), draft, stream| -> record:
                    block: IndexBlock = draft.blocks[index]
                    shared: bool = block.offset < location
                    count: usize = block.count
                    raise RootError.Corrupt if count == 0 or count > DirectoryBlocks::Capacity
                    if blocked:
                        record <- record.append_word(count.u64()).append_word(block.offset if shared else 0).append_word(block.checksum)
                    if not blocked or not shared:
                        draft.blocks[index] <- IndexBlock{count: count, offset: location + record.count.u64(), checksum: block.checksum}
                        if shared:
                            buffer: u8[4000] = try DirectoryBlocks::verified(stream, block)
                            for byte in buffer[0:40 * count] |record|:
                                record.push(byte)
                        else:
                            first: usize = (block.offset - location).usize()
                            for byte in draft.record[first:first + 40 * count] |record|:
                                record.push(byte)
            draft

        def reusable(leaf: DirectoryLeaf&, final_leaf: bool, count: usize, next: usize) -> bool can[PageWrites, Abort.Panic]:
            # Only a terminal block can stay short, and only if no insert follows.
            return final_leaf and next == count if leaf.block.count != DirectoryBlocks::Capacity
            return true if next == count
            last: PageExtent = leaf.items[DirectoryBlocks::Capacity - 1]
            change: PageChange = PageWrites.change(next)
            DirectoryBlocks::before(last, change.channel, change.address) and (not change.expire_before or last.channel != change.channel)

        def consumed(draft: lmut CheckpointDraft, layout: CheckpointLayout, count: usize, item: PageExtent) -> void error[RootError] can[PageWrites, Memory.Allocate, Abort.Panic]:
            while draft.next < count |draft|:
                change: PageChange = PageWrites.change(draft.next)
                if DirectoryBlocks::before(item, change.channel, change.address):
                    return if change.expire_before and item.channel == change.channel
                    break
                draft <- try inserted(draft, layout, change)
                return if item.channel == change.channel and item.address == change.address
            draft <- try appended(draft, layout, item)

        def inserted(draft: lmut CheckpointDraft, layout: CheckpointLayout, change: PageChange) -> void error[RootError] can[Memory.Allocate, Abort.Panic]:
            raise RootError.Conflict if change.bytes.len.u64() > layout.location - draft.offset
            item: PageExtent = PageExtent{channel: change.channel, address: change.address, offset: draft.offset, length: change.bytes.len.u64(), checksum: StoreRoots::checksum(change.bytes)}
            draft.offset += change.bytes.len.u64()
            draft.next += 1
            draft <- try appended(draft, layout, item)

        def appended(draft: lmut CheckpointDraft, layout: CheckpointLayout, item: PageExtent) -> void error[RootError] can[Memory.Allocate, Abort.Panic]:
            raise RootError.Exhausted if draft.total >= layout.capacity
            if draft.total % DirectoryBlocks::Capacity == 0:
                draft.firsts <- draft.firsts.push(item)
            draft.record <- DirectoryBlocks::appended(draft.record, item)
            draft.total += 1
            if draft.total % DirectoryBlocks::Capacity == 0:
                draft.blocks <- draft.blocks.push(sealed(&draft.record, layout, DirectoryBlocks::Capacity))

        def sealed(record: darray[u8]&, layout: CheckpointLayout, count: usize) -> IndexBlock can[Abort.Panic]:
            requires count > 0 and count <= DirectoryBlocks::Capacity
            first: usize = record.count - 40 * count
            checksum: u64 = StoreRoots::checksum(record[first:record.count])
            IndexBlock{count: count, offset: layout.location + first.u64(), checksum: checksum}
