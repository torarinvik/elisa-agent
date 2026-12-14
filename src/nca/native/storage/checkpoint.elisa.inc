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
    blocked: bool

module IndexedPages:
    private:
        def commit(path: cstr, snapshot: PageSnapshot&, transaction: u64, clock: u64, changes: darray[PageChange]&, payload: view[u8], budget: usize) -> PageSnapshot error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if clock < snapshot.clock
            raise RootError.Exhausted if budget < 16 or changes.count > (budget - 16) / 40 or snapshot.total > (budget - 16) / 40
            start, draft =
                stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
                defer block:
                    _ = fclose(stream)
                start: u64 = try checked_start(stream, snapshot)
                raise RootError.Exhausted if payload.len.u64() > 0x7fffffffffffffff - start
                draft: CheckpointDraft = |stream|
                    layout: CheckpointLayout = CheckpointLayout{start: start, location: start + payload.len.u64(), capacity: (budget - 16) / 40, blocked: try can_share(snapshot, changes)}
                    try encoded(stream, snapshot, clock, changes, layout)
                (start, draft)
            root: StoreRoot =
                request: Publication = Publication{store: snapshot.root.store, previous: snapshot.root.generation, transaction: transaction}
                try StorePublication::commit_extents(path, request, start, payload, draft.record[0:draft.record.count])
            PageSnapshot{root: root, clock: clock, total: draft.total, firsts: draft.firsts, blocks: draft.blocks}

        # If every first key is replaced, no old block can survive.
        # In that case write a flat directory directly.
        def can_share(snapshot: PageSnapshot&, changes: darray[PageChange]&) -> bool error[RootError] can[Abort.Panic]:
            for index, change in changes.enumerate() |matched: mutable usize = 0| -> matched < snapshot.firsts.count:
                if index > 0:
                    prior: PageChange = changes[index - 1]
                    raise RootError.Conflict if prior.channel > change.channel or (prior.channel == change.channel and (prior.address >= change.address or change.expire_before))
                if matched < snapshot.firsts.count:
                    first: PageExtent = snapshot.firsts[matched]
                    matched += 1 if first.channel == change.channel and first.address == change.address

        def checked_start(stream: mutable void&, snapshot: PageSnapshot&) -> u64 error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if not PosixFile::lock_shared(stream)
            current: StoreRoot = try StoreRecovery::descriptor(stream)
            raise RootError.Storage if fseek(stream, 0, FILEIO_SEEK_END) != 0
            size: isize = ftell(stream)
            raise RootError.Storage if size < 0
            if current.store == snapshot.root.store and current.generation == snapshot.root.generation and current.transaction == snapshot.root.transaction and current.checksum == snapshot.root.checksum and current.offset == snapshot.root.offset and current.length == snapshot.root.length:
                size.u64()
            else:
                raise RootError.Conflict

        def encoded(stream: mutable void&, snapshot: PageSnapshot&, clock: u64, changes: darray[PageChange]&, layout: CheckpointLayout) -> CheckpointDraft error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            draft: CheckpointDraft = try merged(stream, snapshot, clock, changes, layout)
            raise RootError.Conflict if draft.offset != layout.location
            if layout.blocked and draft.record.count >= 16 + draft.total * 40:
                flat: CheckpointLayout = CheckpointLayout{start: layout.start, location: layout.location, capacity: layout.capacity, blocked: false}
                try merged(stream, snapshot, clock, changes, flat)
            else:
                draft

        def merged(stream: mutable void&, snapshot: PageSnapshot&, clock: u64, changes: darray[PageChange]&, layout: CheckpointLayout) -> CheckpointDraft error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            draft: mutable CheckpointDraft =
                header: darray[u8] = StoreRoots::append_word([], DirectoryBlocks::Blocked if layout.blocked else DirectoryBlocks::Flat).append_word(clock)
                CheckpointDraft{record: header, firsts: [], blocks: [], total: 0, next: 0, offset: layout.start}
            for index, block in snapshot.blocks.enumerate() |draft, stream|:
                count: usize = DirectoryBlocks::Capacity if index + 1 < snapshot.blocks.count else snapshot.total - index * DirectoryBlocks::Capacity
                buffer: u8[4000] = try DirectoryBlocks::verified(stream, block, count)
                if layout.blocked and draft.total % DirectoryBlocks::Capacity == 0 and (try reusable(buffer[0:count * 40], snapshot.root.offset, changes, draft.next)):
                    raise RootError.Exhausted if count > layout.capacity - draft.total
                    draft.record <- draft.record.append_word(count.u64()).append_word(block.offset).append_word(block.checksum)
                    draft.blocks <- draft.blocks.push(block)
                    draft.firsts <- draft.firsts.push(snapshot.firsts[index])
                    draft.total += count
                else:
                    for position in 0..<count |draft|:
                        item: PageExtent = try DirectoryBlocks::extent(buffer[position * 40:position * 40 + 40], snapshot.root.offset)
                        draft <- try consumed(draft, layout, changes, item)
            while draft.next < changes.count |draft|:
                draft <- try inserted(draft, layout, changes[draft.next])
            if draft.blocks.count < draft.firsts.count:
                draft <- sealed(draft, layout, draft.total % DirectoryBlocks::Capacity)
            draft

        def reusable(bytes: view[u8], limit: u64, changes: darray[PageChange]&, next: usize) -> bool error[RootError] can[Abort.Panic]:
            requires bytes.len >= 40
            return true if next == changes.count
            return false if bytes.len != DirectoryBlocks::Capacity * 40
            last: PageExtent = try DirectoryBlocks::extent(bytes[bytes.len - 40:bytes.len], limit)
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
                draft.record <- draft.record.append_word(0).append_word(0).append_word(0) if layout.blocked
            draft.record <- DirectoryBlocks::appended(draft.record, item)
            draft.total += 1
            sealed(draft, layout, DirectoryBlocks::Capacity) if draft.total % DirectoryBlocks::Capacity == 0 else draft

        def sealed(draft: mutable CheckpointDraft, layout: CheckpointLayout, count: usize) -> CheckpointDraft can[Memory.Allocate, Abort.Panic]:
            requires count > 0 and count <= DirectoryBlocks::Capacity
            draft.blocks <- |draft|
                first: usize = draft.record.count - 40 * count
                checksum: u64 = StoreRoots::checksum(draft.record[first:draft.record.count])
                if layout.blocked:
                    draft.record[first - 24] <- count.u8()
                    for shift in 0..<8 |draft|:
                        draft.record[first - 8 + shift] <- ((checksum >> (8 * shift).u64()) & 255).u8()
                draft.blocks.push(IndexBlock{offset: layout.location + first.u64(), checksum: checksum})
            draft
