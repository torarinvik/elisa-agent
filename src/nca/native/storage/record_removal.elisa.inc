extend IndexedPages:
    private:
        effect RemovalTarget:
            def check(body: view[u8], reference: view[u8]) -> void error[RootError]

        # Raw edits already authenticated the supplied bytes.
        handler static ExactBody(expected: view[u8]) for RemovalTarget:
            def check(body: view[u8], reference: view[u8]) -> void error[RootError]:
                raise RootError.Corrupt if not same_bytes(body, expected)

        handler static StoredBody() for RemovalTarget:
            def check(body: view[u8], reference: view[u8]) -> void error[RootError]:
                try verify_identity(body, reference)
                try RecordCodec::validate(body)

        def exact_removal(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, reference: view[u8], position: u64, budget: usize, expected: view[u8]) -> (mask: darray[bool], remaining: NamedChannel, charge: u64) error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires reference.len == 71 and channel.number > 0 and position > 0
            can RemovalTarget with ExactBody(expected):
                return try removal(stream, directory, channel, reference, position, budget)

        def stored_removal(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, reference: view[u8], position: u64, budget: usize) -> (mask: darray[bool], remaining: NamedChannel, charge: u64) error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires reference.len == 71 and channel.number > 0 and position > 0
            can RemovalTarget with StoredBody():
                return try removal(stream, directory, channel, reference, position, budget)

        # Read the target and its possible children once under the same lock.
        def removal(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, reference: view[u8], position: u64, budget: usize) -> (mask: darray[bool], remaining: NamedChannel, charge: u64) error[RootError] can[RemovalTarget, Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires reference.len == 71 and channel.number > 0 and position > 0
            charge = |stream|
                affected: view[PageExtent] =
                    data = channel.number * 2 - 1
                    directory.entries[upper_bound(&directory.entries, data, position - 1):upper_bound(&directory.entries, data, 0xffffffffffffffff)]
                raise RootError.Corrupt if affected.len == 0 or affected[0].address != position
                _ = |stream|
                    largest: u64 = (item.length if item.length > size else size for item in affected with size: u64 = 0)
                    if largest > budget.u64():
                        # A later oversized child must not hide an invalid target.
                        _ = |stream|
                            body = try loaded_extent(stream, affected[0], budget)
                            try RemovalTarget.check(body[:], reference)
                        raise RootError.Exhausted
                    for index, item in affected.enumerate() |stream, scratch: mutable darray[u8] = [0 for _ in 0..<largest.usize()]|:
                        try fill_at(stream, item, scratch[:], 0)
                        body = scratch[0:item.length.usize()]
                        if index == 0:
                            try RemovalTarget.check(body, reference)
                        else:
                            try check_links(stream, directory, channel, body, reference, budget)
                affected[0].length + reference.len.u64()
            raise RootError.Conflict if charge > channel.used or channel.entries == 0
            mask: darray[bool] =
                data = channel.number * 2 - 1
                [item.address == position and (item.channel == data or item.channel == data + 1) for item in directory.entries]
            raise RootError.Conflict if (n + 1 for drop in mask if drop with n: usize = 0) != 2
            remaining = NamedChannel{number: channel.number, kind: ChannelKind.Records, position: channel.position, used: channel.used - charge, entries: channel.entries - 1}
            (mask, remaining, charge)

    public:
        # Zero means absent. Every removed record also releases its 71-byte key.
        def remove_record(path: cstr, name: view[u8], reference: view[u8], transaction: u64, budget: usize, payload_bytes: usize) -> u64 error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if transaction == 0
            return 0 if reference.len != 71
            while released == 0 |released: mutable u64 = 0| -> released:
                released <-
                    frame, charge =
                        stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
                        defer block:
                            _ = fclose(stream)
                        directory: PageDirectory = |stream|
                            empty: LookupIndex = LookupIndex{heads: {}, links: []}
                            scan: DirectoryScan = try read_directory(stream, budget, DirectoryMode.Full, &empty)
                            scan.directory
                        mask, edits, updated, charge = |stream|
                            catalog = try channel_catalog(stream, &directory)
                            mask, remaining, charge = |stream|
                                channel = try record_channel(stream, &directory, catalog, name, budget)
                                position = try reference_position(stream, &directory, channel, reference)
                                return 0 if position == 0
                                raise RootError.Corrupt if channel.number == 0
                                raise RootError.Conflict if transaction == directory.root.transaction
                                raise RootError.Exhausted if budget < 25 or name.len > budget - 25
                                try stored_removal(stream, &directory, channel, reference, position, payload_bytes)
                            edits: darray[ChannelEdit] = [ChannelEdit{source: 0, channel: remaining, first: 0, replacement: []}]
                            (mask, edits, ChannelCatalog{capacity: catalog.capacity, used: catalog.used - charge, channels: catalog.channels, fingerprint: catalog.fingerprint}, charge)
                        (ChannelFrame{directory: directory, catalog: updated, edits: edits, removed: mask, deleted: 2}, charge)
                    catch publish_record(path, &frame, transaction, name, [], budget):
                        _:
                            charge
                        error failure:
                            raise failure if failure != RootError.Conflict
                            current = try inspect(path, budget)
                            0.u64() if current.store == frame.directory.root.store and current.generation > frame.directory.root.generation else raise failure
