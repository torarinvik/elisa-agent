include "./channels.elisa.inc"

struct ChannelWrite:
    address: u64
    bytes: view[u8]
    keyed: bool = false
    key: view[u8]

struct ChannelState:
    directory: PageDirectory
    catalog: ChannelCatalog
    channel: NamedChannel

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
        def write_channel(path: cstr, expected: PageReceipt, transaction: u64, clock: u64, name: view[u8], writes: darray[ChannelWrite]&, budget: usize) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if clock < expected.clock or transaction == 0 or transaction == expected.transaction
            updated: PageDirectory =
                state: ChannelState = try channel_state(path, expected, name, budget)
                raise RootError.Conflict if state.channel.kind == 2
                raise RootError.Exhausted if budget < 25 or name.len > budget - 25
                rows, data =
                    number: u64 = state.channel.number if state.channel.number != 0 else state.catalog.channels.u64() + 1
                    prefix: darray[u8] = try channel_prefix([], &state, number, clock, name, writes, budget)
                    (channel_offsets(number, name.len, writes), channel_payload(prefix, writes))
                try update_encoded(path, &state.directory, transaction, clock, rows[0:rows.count], data[0:data.count], budget)
            PageReceipts::of(&updated)

    private:
        def channel_state(path: cstr, expected: PageReceipt, name: view[u8], budget: usize) -> ChannelState error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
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
            ChannelState{directory: directory, catalog: catalog, channel: channel}

        def channel_header(data: mutable darray[u8], catalog: ChannelCatalog, clock: u64) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            prefix: darray[u8] = StoreRoots::append_word(data, 0x3130504d4941434e).append_word(catalog.capacity).append_word(catalog.used).append_word(clock).append_word(catalog.channels.u64())
            for word in catalog.fingerprint |data: mutable darray[u8] = prefix| -> data:
                data <- StoreRoots::append_word(data, word)

        def channel_prefix(header: mutable darray[u8], state: ChannelState&, number: u64, clock: u64, name: view[u8], writes: darray[ChannelWrite]&, budget: usize) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            requires budget >= 25 and number > 0
            raise RootError.Exhausted if writes.count > (budget - 16) / 80
            raise RootError.Exhausted if state.directory.entries.count + 2 * writes.count + (1 if state.channel.number == 0 else 0) > (budget - 16) / 40
            charge, position =
                for index, row in writes.enumerate() |charge: mutable u64 = 0, position: mutable u64 = state.channel.position| -> (charge, position):
                    raise RootError.Conflict if row.address > 0x7fffffffffffffff or (index > 0 and row.address <= writes[index - 1].address)
                    raise RootError.Conflict if not row.keyed and row.key.len != 0
                    raise RootError.Exhausted if row.key.len >= budget
                    if latest(&state.directory, 2 * number - 1, row.address) is old:
                        raise RootError.Conflict if old.address == row.address
                    raise RootError.Capacity if row.bytes.len.u64() > state.catalog.capacity - state.catalog.used - charge
                    charge <- charge + row.bytes.len.u64()
                    raise RootError.Capacity if row.key.len.u64() > state.catalog.capacity - state.catalog.used - charge
                    charge <- charge + row.key.len.u64()
                    position <- row.address if row.address > position
            prefix: darray[u8] = |header|
                header <-
                    catalog: ChannelCatalog = ChannelCatalog{capacity: state.catalog.capacity, used: state.catalog.used + charge, channels: state.catalog.channels + (1 if state.channel.number == 0 else 0), fingerprint: state.catalog.fingerprint}
                    channel_header(header, catalog, clock)
                header <- header.push(1)
                StoreRoots::append_word(header, position).append_word(state.channel.used + charge).append_word(state.channel.entries + writes.count.u64())
            for byte in name |data: mutable darray[u8] = prefix| -> data:
                data.push(byte)

        def channel_payload(prefix: mutable darray[u8], writes: darray[ChannelWrite]&) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            pages: darray[u8] =
                for row in writes |data: mutable darray[u8] = prefix| -> data:
                    for byte in row.bytes |data|:
                        data.push(byte)
            for row in writes |data: mutable darray[u8] = pages| -> data:
                data.push(2 if row.keyed else 0)
                for byte in row.key |data|:
                    data.push(byte)

        def channel_offsets(number: u64, name_length: usize, writes: darray[ChannelWrite]&) -> darray[u64] can[Abort.Panic, Memory.Allocate]:
            pages, end =
                start: u64 = 97 + name_length.u64()
                for row in writes |rows: mutable darray[u64] = [0, 0, 72, 0, 0, number, start, 0], offset: mutable u64 = start| -> (rows, offset):
                    offset <- offset + row.bytes.len.u64()
                    rows <- rows.push(2 * number - 1).push(row.address).push(offset).push(0)
            for row in writes |rows: mutable darray[u64] = pages, offset: mutable u64 = end| -> rows:
                offset <- offset + 1 + row.key.len.u64()
                rows <- rows.push(2 * number).push(row.address).push(offset).push(0)
