# A transaction reads the original extents and a private append buffer.
# No intermediate clock or directory is published.
struct ChannelStep:
    clock: u64
    batches: darray[ChannelBatch]

include "./step_runs.elisa.inc"

struct ChannelTransaction:
    original: PageDirectory
    clock: u64
    entries: darray[PageExtent]
    data: darray[u8]

extend IndexedPages:
    public:
        def write_frames(path: cstr, expected: PageReceipt, transaction: u64, steps: darray[ChannelStep]&, budget: usize, staging_bytes: usize, shared: bool = false) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if transaction == 0 or transaction == expected.transaction
            result: PageDirectory =
                draft: ChannelTransaction = try staged_frames(path, expected, steps, budget, staging_bytes, shared)
                raise RootError.Conflict if draft.original.root.transaction == transaction
                return PageReceipts::of(&draft.original) if draft.data.count == 0
                request: Publication = Publication{store: expected.store, previous: draft.original.root.generation, transaction: transaction}
                try publish(path, request, draft.clock, draft.original.end_offset, draft.original.entries, draft.original.blocks, draft.entries, draft.data[0:draft.data.count])
            PageReceipts::of(&result)

    private:
        def staged_frames(path: cstr, expected: PageReceipt, steps: darray[ChannelStep]&, budget: usize, staging_bytes: usize, shared: bool = false) -> ChannelTransaction error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            original: PageDirectory = |stream|
                empty: LookupIndex = LookupIndex{heads: {}, links: []}
                scan: DirectoryScan = try read_directory(stream, budget, DirectoryMode.Full, &empty)
                scan.directory
            try check_predecessor(&original, expected, shared)
            try staged_steps(stream, original, steps, budget, staging_bytes)

        # The steps on a snapshot already read, whose file the caller holds under the shared lock.
        def staged_steps(stream: mutable void&, original: PageDirectory, steps: darray[ChannelStep]&, budget: usize, staging_bytes: usize) -> ChannelTransaction error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            initial: ChannelCatalog = try channel_catalog(stream, &original)
            _ = |stream|
                merged: darray[ChannelStep] = try merged_steps(stream, &original, initial, steps, budget, staging_bytes)
                return try staged_each(stream, original, initial, &merged, budget, staging_bytes) if merged.count > 0
            try staged_each(stream, original, initial, steps, budget, staging_bytes)

        def staged_each(stream: mutable void&, original: PageDirectory, initial: ChannelCatalog, steps: darray[ChannelStep]&, budget: usize, staging_bytes: usize) -> ChannelTransaction error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            current, pending = |stream|
                for step in steps |stream, directory: mutable PageDirectory = original, spare: mutable darray[PageExtent] = [], catalog: mutable ChannelCatalog = initial, data: mutable darray[u8] = []| -> (directory, data):
                    raise RootError.Conflict if step.clock < directory.clock
                    frame: ChannelFrame = try planned_frame(stream, directory, catalog, &step.batches, budget, data[0:data.count])
                    if step.clock != directory.clock or frame.edits.count > 0:
                        try check_staging(&frame, &step.batches, staging_bytes - data.count)
                        catalog <- frame.catalog
                        directory <- |data, spare|
                            next, recycle = |data|
                                encoded: PackedFrame = packed_frame(&frame, &step.batches, step.clock)
                                start: u64 = original.end_offset + data.count.u64()
                                for byte in encoded.data |data|:
                                    data.push(byte)
                                (try frame_entries(&frame, start, encoded.rows[:], encoded.data[:], budget, spare), start > original.end_offset)
                            # Never recycle the original snapshot needed for publication.
                            spare <- directory.entries if recycle else []
                            PageDirectory{root: original.root, end_offset: original.end_offset, clock: step.clock, entries: next, blocks: []}
            try live_transaction(original, &current, pending[0:pending.count])

        # Charge packed headers and metadata as well as incoming page bodies,
        # even when a later step will release them before publication.
        def check_staging(frame: ChannelFrame&, batches: darray[ChannelBatch]&, available: usize) -> void error[RootError] can[Abort.Panic]:
            raise RootError.Exhausted if available < 72
            for edit in frame.edits |remaining: mutable usize = available - 72|:
                batch: ChannelBatch = batches[edit.source]
                raise RootError.Exhausted if remaining < 25 or batch.name.len > remaining - 25
                remaining <- remaining - 25 - batch.name.len
                raise RootError.Exhausted if edit.replacement.count > remaining
                remaining <- remaining - edit.replacement.count
                for row in batch.writes[edit.first:batch.writes.count] |remaining|:
                    raise RootError.Exhausted if row.bytes.len >= remaining or row.key.len > remaining - row.bytes.len - 1
                    remaining <- remaining - row.bytes.len - row.key.len - 1

        # Keep the original directory for block reuse. Relocate only the live
        # staged bytes, so overwritten catalogs and expired pages stay private.
        def live_transaction(original: PageDirectory, current: PageDirectory&, pending: view[u8]) -> ChannelTransaction error[RootError] can[Memory.Allocate, Abort.Panic]:
            for item in current.entries |entries: mutable darray[PageExtent] = [], data: mutable darray[u8] = []| -> ChannelTransaction{original: original, clock: current.clock, entries: entries, data: data}:
                if item.offset < original.end_offset:
                    entries.push(item)
                else:
                    entries.push(PageExtent{channel: item.channel, address: item.address, offset: original.end_offset + data.count.u64(), length: item.length, checksum: item.checksum})
                    start: usize = (item.offset - original.end_offset).usize()
                    raise RootError.Corrupt if start > pending.len or item.length > (pending.len - start).u64()
                    for byte in pending[start:start + item.length.usize()] |data|:
                        data.push(byte)

include "./journal_layout.elisa.inc"

extend IndexedPages:
    public:
        def write_frames_encoded(path: cstr, expected: PageReceipt, transaction: u64, names: darray[sview]&, frames: view[i64], groups: view[i64], pages: view[i64], payload: view[u8], budget: usize, staging_bytes: usize) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if not JournalLayout::valid(names.count, frames, groups, pages, payload)
            steps: darray[ChannelStep] =
                for frame in 0..<(frames.len / 2) |steps: mutable darray[ChannelStep] = []| -> steps:
                    raise RootError.Conflict if frames[2 * frame] < 0
                    batches: darray[ChannelBatch] =
                        first: usize = frames[2 * frame - 1].usize() if frame > 0 else 0
                        for group in first..<frames[2 * frame + 1].usize() |batches: mutable darray[ChannelBatch] = []| -> batches:
                            writes: darray[ChannelWrite] =
                                start: usize = groups[4 * group - 1].usize() if group > 0 else 0
                                for page in start..<groups[4 * group + 3].usize() |writes: mutable darray[ChannelWrite] = []| -> writes:
                                    raise RootError.Conflict if pages[3 * page] < 0
                                    offset, split, stop, keyed = JournalLayout::page_bounds(pages, page)
                                    writes.push(ChannelWrite{address: pages[3 * page].u64(), bytes: payload[offset:split], keyed: keyed, key: payload[split:stop]})
                            name: sview = names[groups[4 * group].usize()]
                            batches.push(ChannelBatch{name: name[:], writes: writes, before: groups[4 * group + 2] if groups[4 * group + 1] == 1 else 0})
                    steps.push(ChannelStep{clock: frames[2 * frame].u64(), batches: batches})
            try write_frames(path, expected, transaction, &steps, budget, staging_bytes)

        def advance_channels_encoded(path: cstr, expected: PageReceipt, transaction: u64, names: darray[sview]&, limits: view[i64], sizes: view[i64], payload: view[u8], budget: usize, staging_bytes: usize, shared: bool = false) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            steps: darray[ChannelStep] = try encoded_steps(expected.clock, names, limits, sizes, payload, staging_bytes)
            try write_frames(path, expected, transaction, &steps, budget, staging_bytes, shared)

        # The steps after CLOCK, one for each row of length pairs, as `advance_channels_encoded` takes them.
        def encoded_steps(clock: u64, names: darray[sview]&, limits: view[i64], sizes: view[i64], payload: view[u8], staging_bytes: usize) -> darray[ChannelStep] error[RootError] can[Memory.Allocate, Abort.Panic]:
            raise RootError.Conflict if not JournalLayout::valid_steps(clock.i64(), names.count, limits, sizes, payload)
            count: usize = sizes.len / 2 / names.count
            raise RootError.Exhausted if count > staging_bytes / 72
            for step in 0..<count |steps: mutable darray[ChannelStep] = [], cursor: mutable i64 = 0| -> steps:
                following: u64 = clock + step.u64() + 1
                batches: darray[ChannelBatch] = |cursor|
                    for index, limit in limits.enumerate() |changes: mutable darray[ChannelBatch] = [], cursor| -> changes:
                        writes: darray[ChannelWrite] = |cursor|
                            pair: usize = 2 * (step * names.count + index)
                            size: i64 = sizes[pair]
                            if size == -1:
                                []
                            else:
                                key: i64 = sizes[pair + 1]
                                first: i64 = cursor
                                cursor += size + (key if key >= 0 else 0)
                                [ChannelWrite{address: following - 1, bytes: payload[first:first + size], keyed: key >= 0, key: payload[first + size:cursor]}]
                        changes.push(ChannelBatch{name: names[index][:], writes: writes, before: following.i64() - limit + 1 if limit > 0 else 0})
                steps.push(ChannelStep{clock: following, batches: batches})
