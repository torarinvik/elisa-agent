include "./channels.elisa.inc"
include "./retention.elisa.inc"

struct ChannelWrite:
    address: u64
    bytes: view[u8]
    keyed: bool = false
    key: view[u8]

struct ChannelState:
    directory: PageDirectory
    catalog: ChannelCatalog
    channel: NamedChannel
    plan: RetentionPlan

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

        # Release the snapshot lock before publication. The exclusive commit
        # rechecks the predecessor and the physical end of the append log.
        def write_channel(path: cstr, expected: PageReceipt, transaction: u64, clock: u64, name: view[u8], writes: darray[ChannelWrite]&, budget: usize, policy: Retention) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if clock < expected.clock or transaction == 0 or transaction == expected.transaction
            raise RootError.Conflict if policy.change_pin and writes.count != 0
            updated: PageDirectory =
                state: ChannelState = try channel_state(path, expected, name, budget, policy)
                raise RootError.Conflict if state.channel.kind == 2
                raise RootError.Exhausted if budget < 25 or name.len > budget - 25
                if clock == expected.clock and writes.count == 0 and state.plan.count == 0 and state.plan.replacement.count == 0:
                    return expected
                rows, data =
                    live: view[ChannelWrite] =
                        start: usize =
                            for index, row in writes.enumerate() |expired: mutable usize = 0| -> expired:
                                raise RootError.Conflict if row.address > 0x7fffffffffffffff or (index > 0 and row.address <= writes[index - 1].address)
                                expired += 1 if row.address.i64() < policy.before
                        writes[start:writes.count]
                    number: u64 = state.channel.number if state.channel.number != 0 else state.catalog.channels.u64() + 1
                    payload: mutable darray[u8] =
                        prefix: darray[u8] = try channel_prefix([], &state, number, clock, name, live, budget)
                        channel_payload(prefix, live)
                    for byte in state.plan.replacement |payload|:
                        payload.push(byte)
                    (channel_offsets(number, name.len, live, &state.plan, policy.address), payload)
                try publish_channel(path, &state, transaction, clock, rows[0:rows.count], data[0:data.count], budget)
            PageReceipts::of(&updated)

    private:
        def channel_state(path: cstr, expected: PageReceipt, name: view[u8], budget: usize, policy: Retention) -> ChannelState error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            directory: PageDirectory = |stream|
                empty: LookupIndex = LookupIndex{heads: {}, links: []}
                scan: DirectoryScan = try read_directory(stream, budget, DirectoryMode.Full, &empty)
                scan.directory
            raise RootError.Conflict if expected.store != directory.root.store or expected.generation != directory.root.generation or expected.transaction != directory.root.transaction or expected.clock != directory.clock or expected.entries != directory.entries.count
            catalog: ChannelCatalog = try channel_catalog(stream, &directory)
            channel: NamedChannel = try named_channel(stream, &directory, catalog.channels, name, budget)
            raise RootError.Corrupt if channel.used > catalog.used
            plan: RetentionPlan = try retention_plan(stream, &directory, channel, policy, budget)
            ChannelState{directory: directory, catalog: catalog, channel: channel, plan: plan}

        def publish_channel(path: cstr, state: ChannelState&, transaction: u64, clock: u64, rows: view[u64], data: view[u8], budget: usize) -> PageDirectory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            if state.plan.count == 0:
                return try update_encoded(path, &state.directory, transaction, clock, rows, data, budget)
            entries: darray[PageExtent] =
                retained: darray[PageExtent] = [item for index, item in state.directory.entries.enumerate() if not state.plan.removed[index]]
                changes: darray[PageChange] = try unpacked(rows, data, budget)
                try merged(retained, state.directory.end_offset, &changes, budget)
            request: Publication = Publication{store: state.directory.root.store, previous: state.directory.root.generation, transaction: transaction}
            try publish(path, request, clock, state.directory.end_offset, state.directory.entries, state.directory.blocks, entries, data)

        def channel_header(data: mutable darray[u8], catalog: ChannelCatalog, clock: u64) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            prefix: darray[u8] = StoreRoots::append_word(data, 0x3130504d4941434e).append_word(catalog.capacity).append_word(catalog.used).append_word(clock).append_word(catalog.channels.u64())
            for word in catalog.fingerprint |data: mutable darray[u8] = prefix| -> data:
                data <- StoreRoots::append_word(data, word)

        def channel_prefix(header: mutable darray[u8], state: ChannelState&, number: u64, clock: u64, name: view[u8], writes: view[ChannelWrite], budget: usize) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            requires budget >= 25 and number > 0
            raise RootError.Exhausted if writes.len > (budget - 16) / 80
            raise RootError.Exhausted if state.directory.entries.count - 2 * state.plan.count + 2 * writes.len + (1 if state.channel.number == 0 else 0) > (budget - 16) / 40
            charge, position =
                for row in writes |charge: mutable u64 = 0, position: mutable u64 = state.channel.position| -> (charge, position):
                    raise RootError.Conflict if not row.keyed and row.key.len != 0
                    raise RootError.Exhausted if row.key.len >= budget
                    if latest(&state.directory, 2 * number - 1, row.address) is old:
                        raise RootError.Conflict if old.address == row.address
                    raise RootError.Capacity if row.bytes.len.u64() > state.catalog.capacity - (state.catalog.used - state.plan.released) - charge
                    charge <- charge + row.bytes.len.u64()
                    raise RootError.Capacity if row.key.len.u64() > state.catalog.capacity - (state.catalog.used - state.plan.released) - charge
                    charge <- charge + row.key.len.u64()
                    position <- row.address if row.address > position
            prefix: darray[u8] = |header|
                header <-
                    catalog: ChannelCatalog = ChannelCatalog{capacity: state.catalog.capacity, used: state.catalog.used - state.plan.released + charge, channels: state.catalog.channels + (1 if state.channel.number == 0 else 0), fingerprint: state.catalog.fingerprint}
                    channel_header(header, catalog, clock)
                header <- header.push(1)
                StoreRoots::append_word(header, position).append_word(state.channel.used - state.plan.released + charge).append_word(state.channel.entries - state.plan.count.u64() + writes.len.u64())
            for byte in name |data: mutable darray[u8] = prefix| -> data:
                data.push(byte)

        def channel_payload(prefix: mutable darray[u8], writes: view[ChannelWrite]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            pages: darray[u8] =
                for row in writes |data: mutable darray[u8] = prefix| -> data:
                    for byte in row.bytes |data|:
                        data.push(byte)
            for row in writes |data: mutable darray[u8] = pages| -> data:
                data.push(2 if row.keyed else 0)
                for byte in row.key |data|:
                    data.push(byte)

        def channel_offsets(number: u64, name_length: usize, writes: view[ChannelWrite], plan: RetentionPlan&, address: u64) -> darray[u64] can[Abort.Panic, Memory.Allocate]:
            pages, end =
                start: u64 = 97 + name_length.u64()
                if plan.replacement.count > 0:
                    return [0, 0, 72, 0, 0, number, start, 0, 2 * number, address, start + plan.replacement.count.u64(), 0]
                for row in writes |rows: mutable darray[u64] = [0, 0, 72, 0, 0, number, start, 0], offset: mutable u64 = start| -> (rows, offset):
                    offset <- offset + row.bytes.len.u64()
                    rows <- rows.push(2 * number - 1).push(row.address).push(offset).push(0)
            for row in writes |rows: mutable darray[u64] = pages, offset: mutable u64 = end| -> rows:
                offset <- offset + 1 + row.key.len.u64()
                rows <- rows.push(2 * number).push(row.address).push(offset).push(0)
