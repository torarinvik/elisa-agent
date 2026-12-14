include "./channels.elisa.inc"
include "./retention.elisa.inc"

struct ChannelWrite:
    address: u64
    bytes: view[u8]
    keyed: bool = false
    key: view[u8]

struct ChannelBatch:
    name: view[u8]
    writes: darray[ChannelWrite]
    before: i64 = 0
    change_pin: bool = false
    address: u64 = 0
    pinned: bool = false

struct ChannelEdit:
    source: usize
    channel: NamedChannel
    first: usize
    replacement: darray[u8]

struct ChannelFrame:
    directory: PageDirectory
    catalog: ChannelCatalog
    edits: darray[ChannelEdit]
    removed: darray[bool]
    deleted: usize

struct PackedFrame:
    rows: darray[u64]
    data: darray[u8]

extend IndexedPages:
    public:
        def create_channels(path: cstr, identity: u64, transaction: u64, capacity: u64, budget: usize) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if capacity > 0x7fffffffffffffff
            directory: PageDirectory =
                header: darray[u8] =
                    catalog: ChannelCatalog = ChannelCatalog{capacity: capacity, used: 0, channels: 0, fingerprint: []}
                    channel_header([], catalog, 0)
                changes: darray[PageChange] = [PageChange{channel: 0, address: 0, bytes: header[0:header.count]}]
                try create(path, identity, transaction, 0, &changes, budget)
            PageReceipts::of(&directory)

        def write_channel(path: cstr, expected: PageReceipt, transaction: u64, clock: u64, name: view[u8], writes: darray[ChannelWrite]&, budget: usize, policy: Retention) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            batches: darray[ChannelBatch] = [ChannelBatch{name: name, writes: [row for row in writes], before: policy.before, change_pin: policy.change_pin, address: policy.address, pinned: policy.pinned}]
            try IndexedPages::write_frame(path, expected, transaction, clock, &batches, budget)

        def write_frame(path: cstr, expected: PageReceipt, transaction: u64, clock: u64, batches: darray[ChannelBatch]&, budget: usize) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if clock < expected.clock or transaction == 0 or transaction == expected.transaction
            updated: PageDirectory =
                frame: ChannelFrame = try prepared_frame(path, expected, batches, budget)
                return expected if clock == expected.clock and frame.edits.count == 0
                encoded: PackedFrame = packed_frame(&frame, batches, clock)
                try publish_frame(path, &frame, transaction, clock, encoded.rows[0:encoded.rows.count], encoded.data[0:encoded.data.count], budget)
            PageReceipts::of(&updated)

    private:
        # All channels share a single locked predecessor. Release the shared
        # lock before publication, which checks the predecessor again.
        def prepared_frame(path: cstr, expected: PageReceipt, batches: darray[ChannelBatch]&, budget: usize) -> ChannelFrame error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            directory: PageDirectory = |stream|
                empty: LookupIndex = LookupIndex{heads: {}, links: []}
                scan: DirectoryScan = try read_directory(stream, budget, DirectoryMode.Full, &empty)
                scan.directory
            try check_predecessor(&directory, expected)
            catalog: ChannelCatalog = try channel_catalog(stream, &directory)
            empty: u8[1] = []
            try planned_frame(stream, directory, catalog, batches, budget, empty[0:0])

        def check_predecessor(directory: PageDirectory&, expected: PageReceipt, shared: bool = false) -> void error[RootError]:
            # A shared handle follows newer record commits at the same clock.
            # A snapshot handle requires the exact original receipt.
            if shared and directory.root.generation > expected.generation:
                raise RootError.Conflict if expected.store != directory.root.store or expected.clock != directory.clock
                return
            raise RootError.Conflict if expected.store != directory.root.store or expected.generation != directory.root.generation or expected.transaction != directory.root.transaction or expected.clock != directory.clock or expected.entries != directory.entries.count

        def planned_frame(stream: mutable void&, directory: PageDirectory, catalog: ChannelCatalog, batches: darray[ChannelBatch]&, budget: usize, pending: view[u8]) -> ChannelFrame error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            plans, channels, removed, released, deleted =
                for index, batch in batches.enumerate() |stream, plans: mutable darray[RetentionPlan] = [], removed: mutable darray[bool] = [false for _ in directory.entries], released: mutable u64 = 0, deleted: mutable usize = 0, channels: mutable darray[NamedChannel] = []| -> (plans, channels, removed, released, deleted):
                    raise RootError.Conflict if batch.change_pin and batch.writes.count != 0
                    raise RootError.Exhausted if budget < 25 or batch.name.len > budget - 25
                    for prior in batches[0:index]:
                        raise RootError.Conflict if same_bytes(prior.name, batch.name)
                    plan: RetentionPlan = |stream, channels, removed|
                        channel: NamedChannel = try named_channel(stream, &directory, catalog.channels, batch.name, budget, pending)
                        raise RootError.Conflict if channel.kind == 2
                        raise RootError.Corrupt if channel.used > catalog.used
                        channels.push(channel)
                        policy: Retention = Retention{before: batch.before, change_pin: batch.change_pin, address: batch.address, pinned: batch.pinned}
                        try retention_plan(stream, &directory, channel, policy, budget, removed[0:removed.count], pending)
                    raise RootError.Corrupt if plan.released > catalog.used - released
                    released <- released + plan.released
                    deleted <- deleted + 2 * plan.count
                    plans.push(plan)
            edits, used, total =
                for index, batch in batches.enumerate() |edits: mutable darray[ChannelEdit] = [], used: mutable u64 = catalog.used - released, total: mutable usize = catalog.channels, entries: mutable usize = directory.entries.count - deleted| -> (edits, used, total):
                    plan: RetentionPlan = plans[index]
                    if batch.writes.count > 0 or plan.count > 0 or plan.replacement.count > 0:
                        previous: NamedChannel = channels[index]
                        if previous.number == 0:
                            total += 1
                            entries += 1
                        edit: ChannelEdit = try admitted_channel(&directory, index, batch, previous, plan, total, catalog.capacity - used, budget)
                        entries <- entries + 2 * (batch.writes.count - edit.first)
                        raise RootError.Exhausted if entries > (budget - 16) / 40
                        edits.push(edit)
                        used <- used + (edit.channel.used - (previous.used - plan.released))
            ordered: darray[ChannelEdit] =
                slots: darray[usize] =
                    for index, edit in edits.enumerate() |slots: mutable darray[usize] = [0 for _ in 0..<total]| -> slots:
                        slots[edit.channel.number.usize() - 1] <- index + 1
                [edits[slot - 1] for slot in slots if slot != 0]
            ChannelFrame{directory: directory, catalog: ChannelCatalog{capacity: catalog.capacity, used: used, channels: total, fingerprint: catalog.fingerprint}, edits: ordered, removed: removed, deleted: deleted}

        def admitted_channel(directory: PageDirectory&, index: usize, batch: ChannelBatch, previous: NamedChannel, plan: RetentionPlan, total: usize, room: u64, budget: usize) -> ChannelEdit error[RootError] can[Abort.Panic, Memory.Allocate]:
            number: u64 = previous.number if previous.number != 0 else total.u64()
            first, charge, position =
                for place, row in batch.writes.enumerate() |expired: mutable usize = 0, charge: mutable u64 = 0, position: mutable u64 = previous.position| -> (expired, charge, position):
                    raise RootError.Conflict if row.address > 0x7fffffffffffffff or (place > 0 and row.address <= batch.writes[place - 1].address)
                    position <- row.address if (place == 0 or row.address.i64() >= batch.before) and row.address > position
                    if row.address.i64() < batch.before:
                        expired += 1
                    else:
                        raise RootError.Conflict if not row.keyed and row.key.len != 0
                        raise RootError.Exhausted if row.key.len >= budget
                        if latest(directory, 2 * number - 1, row.address) is old:
                            raise RootError.Conflict if old.address == row.address
                        raise RootError.Capacity if row.bytes.len.u64() > room - charge
                        charge <- charge + row.bytes.len.u64()
                        raise RootError.Capacity if row.key.len.u64() > room - charge
                        charge <- charge + row.key.len.u64()
            ChannelEdit{source: index, first: first, replacement: plan.replacement, channel: NamedChannel{number: number, kind: 1, position: position, used: previous.used - plan.released + charge, entries: previous.entries - plan.count.u64() + (batch.writes.count - first).u64()}}

        def publish_frame(path: cstr, state: ChannelFrame&, transaction: u64, clock: u64, rows: view[u64], data: view[u8], budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            entries: darray[PageExtent] = try frame_entries(state, state.directory.end_offset, rows, data, budget)
            request: Publication = Publication{store: state.directory.root.store, previous: state.directory.root.generation, transaction: transaction}
            try publish(path, request, clock, state.directory.end_offset, state.directory.entries, state.directory.blocks, entries, data)

        def frame_entries(state: ChannelFrame&, start: u64, rows: view[u64], data: view[u8], budget: usize) -> darray[PageExtent] error[RootError] can[Abort.Panic, Memory.Allocate]:
            changes: darray[PageChange] = try unpacked(rows, data, budget)
            if state.deleted == 0:
                try merged(state.directory.entries, start, &changes, budget)
            else:
                retained: darray[PageExtent] = [item for index, item in state.directory.entries.enumerate() if not state.removed[index]]
                try merged(retained, start, &changes, budget)

        def channel_header(data: mutable darray[u8], catalog: ChannelCatalog, clock: u64) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            prefix: darray[u8] = StoreRoots::append_word(data, 0x3130504d4941434e).append_word(catalog.capacity).append_word(catalog.used).append_word(clock).append_word(catalog.channels.u64())
            for word in catalog.fingerprint |data: mutable darray[u8] = prefix| -> data:
                data <- StoreRoots::append_word(data, word)

        def packed_frame(frame: ChannelFrame&, batches: darray[ChannelBatch]&, clock: u64) -> PackedFrame can[Abort.Panic, Memory.Allocate]:
            headers, catalog =
                for edit in frame.edits |rows: mutable darray[u64] = [0, 0, 72, 0], data: mutable darray[u8] = channel_header([], frame.catalog, clock)| -> (rows, data):
                    data <- data.push(edit.channel.kind)
                    data <- StoreRoots::append_word(data, edit.channel.position).append_word(edit.channel.used).append_word(edit.channel.entries)
                    for byte in batches[edit.source].name |data|:
                        data.push(byte)
                    rows <- rows.push(0).push(edit.channel.number).push(data.count.u64()).push(0)
            for edit in frame.edits |rows: mutable darray[u64] = headers, data: mutable darray[u8] = catalog| -> PackedFrame{rows: rows, data: data}:
                batch: ChannelBatch = batches[edit.source]
                metadata: u64 = 2 * edit.channel.number
                if edit.replacement.count > 0:
                    for byte in edit.replacement |data|:
                        data.push(byte)
                    rows <- rows.push(metadata).push(batch.address).push(data.count.u64()).push(0)
                else:
                    live: view[ChannelWrite] = batch.writes[edit.first:batch.writes.count]
                    for row in live |data, rows|:
                        for byte in row.bytes |data|:
                            data.push(byte)
                        rows <- rows.push(metadata - 1).push(row.address).push(data.count.u64()).push(0)
                    for row in live |data, rows|:
                        data <- data.push(2 if row.keyed else 0)
                        for byte in row.key |data|:
                            data.push(byte)
                        rows <- rows.push(metadata).push(row.address).push(data.count.u64()).push(0)

include "./channel_transactions.elisa.inc"
