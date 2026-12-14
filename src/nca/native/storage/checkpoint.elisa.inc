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

struct CheckpointVersion:
    store: u64
    generation: u64
    expected: StoreRoot? = null

module IndexedPages:
    private:
        def commit(path: cstr, version: CheckpointVersion, transaction: u64, clock: u64, changes: darray[PageChange]&, payload: view[u8], budget: usize) -> PageSnapshot error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Exhausted if budget < 16 or changes.count > (budget - 16) / 40
            for index, change in changes.enumerate():
                if index > 0:
                    prior: PageChange = changes[index - 1]
                    raise RootError.Conflict if prior.channel > change.channel or (prior.channel == change.channel and (prior.address >= change.address or change.expire_before))
            start, draft =
                stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
                defer block:
                    _ = fclose(stream)
                header: DirectoryHeader = try opened_header(stream, budget, version.expected, transaction, payload.len.u64())
                raise RootError.Conflict if clock < header.clock or header.root.store != version.store or header.root.generation != version.generation
                raise RootError.Exhausted if payload.len.u64() > 0x7fffffffffffffff - header.end_offset
                draft: CheckpointDraft = |stream|
                    layout: CheckpointLayout = CheckpointLayout{start: header.end_offset, location: header.end_offset + payload.len.u64(), capacity: (budget - 16) / 40}
                    try encoded(stream, header, clock, changes, layout)
                (header.end_offset, draft)
            root: StoreRoot =
                request: Publication = Publication{store: version.store, previous: version.generation, transaction: transaction}
                try StorePublication::commit_extents(path, request, start, payload, draft.record[0:draft.record.count])
            PageSnapshot{root: root, clock: clock, total: draft.total, firsts: draft.firsts, blocks: draft.blocks}

        # Stage new extents consecutively. Source blocks precede the new
        # manifest and therefore have offsets below layout.location.
        def encoded(stream: mutable void&, header: DirectoryHeader, clock: u64, changes: darray[PageChange]&, layout: CheckpointLayout) -> CheckpointDraft error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            draft: mutable CheckpointDraft =
                record: darray[u8] = StoreRoots::append_word([], DirectoryBlocks::Flat).append_word(clock)
                CheckpointDraft{record: record, firsts: [], blocks: [], total: 0, next: 0, offset: layout.start}
            while cursor < header.root.length |cursor: mutable u64 = 16, window: mutable DirectoryWindow = DirectoryWindow{start: 0, bytes: []}, remaining: mutable usize = layout.capacity, previous: mutable PageExtent? = null, draft, stream|:
                leaf: DirectoryLeaf = try DirectoryBlocks::decoded(stream, header, &window, cursor, remaining, previous, true)
                cursor <- leaf.next
                remaining <- remaining - leaf.count
                previous <- leaf.items[leaf.count - 1]
                if draft.total % DirectoryBlocks::Capacity == 0 and (leaf.count == DirectoryBlocks::Capacity or cursor == header.root.length) and reusable(&leaf, changes, draft.next):
                    raise RootError.Exhausted if leaf.count > layout.capacity - draft.total
                    draft.blocks <- draft.blocks.push(leaf.block)
                    draft.firsts <- draft.firsts.push(leaf.items[0])
                    draft.total += leaf.count
                else:
                    for item in leaf.items[0:leaf.count] |draft|:
                        draft <- try consumed(draft, layout, changes, item)
            while draft.next < changes.count |draft|:
                draft <- try inserted(draft, layout, changes[draft.next])
            raise RootError.Conflict if draft.offset != layout.location
            if draft.blocks.count < draft.firsts.count:
                draft <- sealed(draft, layout, draft.total % DirectoryBlocks::Capacity)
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
                    count: usize = DirectoryBlocks::Capacity if index + 1 < draft.blocks.count else draft.total - index * DirectoryBlocks::Capacity
                    if blocked:
                        record <- record.append_word(count.u64()).append_word(block.offset if shared else 0).append_word(block.checksum)
                    if not blocked or not shared:
                        draft.blocks[index] <- IndexBlock{count: count, offset: location + record.count.u64(), checksum: block.checksum}
                        if shared:
                            buffer: u8[4000] = try DirectoryBlocks::verified(stream, block, count)
                            for byte in buffer[0:40 * count] |record|:
                                record.push(byte)
                        else:
                            first: usize = (block.offset - location).usize()
                            for byte in draft.record[first:first + 40 * count] |record|:
                                record.push(byte)
            draft

        def reusable(leaf: DirectoryLeaf&, changes: darray[PageChange]&, next: usize) -> bool can[Abort.Panic]:
            requires leaf.count > 0 and leaf.count <= DirectoryBlocks::Capacity
            return true if next == changes.count
            return false if leaf.count != DirectoryBlocks::Capacity
            last: PageExtent = leaf.items[leaf.count - 1]
            change: PageChange = changes[next]
            DirectoryBlocks::before(last, change.channel, change.address) and (not change.expire_before or last.channel != change.channel)

        def consumed(draft: mutable CheckpointDraft, layout: CheckpointLayout, changes: darray[PageChange]&, item: PageExtent) -> CheckpointDraft error[RootError] can[Memory.Allocate, Abort.Panic]:
            while draft.next < changes.count |draft|:
                change: PageChange = changes[draft.next]
                if DirectoryBlocks::before(item, change.channel, change.address):
                    return draft if change.expire_before and item.channel == change.channel
                    break
                draft <- try inserted(draft, layout, change)
                return draft if item.channel == change.channel and item.address == change.address
            try appended(draft, layout, item)

        def inserted(draft: mutable CheckpointDraft, layout: CheckpointLayout, change: PageChange) -> CheckpointDraft error[RootError] can[Memory.Allocate, Abort.Panic]:
            raise RootError.Conflict if change.bytes.len.u64() > layout.location - draft.offset
            item: PageExtent = PageExtent{channel: change.channel, address: change.address, offset: draft.offset, length: change.bytes.len.u64(), checksum: StoreRoots::checksum(change.bytes)}
            draft.offset += change.bytes.len.u64()
            draft.next += 1
            try appended(draft, layout, item)

        def appended(draft: mutable CheckpointDraft, layout: CheckpointLayout, item: PageExtent) -> CheckpointDraft error[RootError] can[Memory.Allocate, Abort.Panic]:
            raise RootError.Exhausted if draft.total >= layout.capacity
            if draft.total % DirectoryBlocks::Capacity == 0:
                draft.firsts <- draft.firsts.push(item)
            draft.record <- DirectoryBlocks::appended(draft.record, item)
            draft.total += 1
            sealed(draft, layout, DirectoryBlocks::Capacity) if draft.total % DirectoryBlocks::Capacity == 0 else draft

        def sealed(draft: mutable CheckpointDraft, layout: CheckpointLayout, count: usize) -> CheckpointDraft can[Memory.Allocate, Abort.Panic]:
            requires count > 0 and count <= DirectoryBlocks::Capacity
            draft.blocks <- |draft|
                first: usize = draft.record.count - 40 * count
                checksum: u64 = StoreRoots::checksum(draft.record[first:draft.record.count])
                draft.blocks.push(IndexBlock{count: count, offset: layout.location + first.u64(), checksum: checksum})
            draft
