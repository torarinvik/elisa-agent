include "../residency.elisa.inc"

extend IndexedPages:
    private:
        def visible_extent(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, address: i64, retention: i64, budget: usize) -> PageExtent? error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return null if address < 0 or channel.kind != ChannelKind.Pages
            item: PageExtent = get latest(directory, channel.number * 2 - 1, address.u64()) else return null
            return null if item.address != address.u64()
            if address > directory.clock.i64() or (retention > 0 and address <= directory.clock.i64() - retention):
                bytes, descriptor = |stream|
                    metadata: PageExtent = get latest(directory, channel.number * 2, item.address) else raise RootError.Corrupt
                    raise RootError.Corrupt if metadata.address != item.address or metadata.length == 0
                    (try loaded_extent(stream, metadata, budget), metadata)
                raise RootError.Corrupt if bytes[0] > 3 or (bytes[0] < 2 and descriptor.length != 1)
                return null if (bytes[0] & 1) == 0
            item

        def resolve_channels(stream: mutable void&, directory: PageDirectory&, names: darray[sview]&, budget: usize) -> darray[NamedChannel] error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            catalog: ChannelCatalog = try channel_catalog(stream, directory)
            for name in names[0:names.count] |stream, seen: mutable set[sview] = {}, channels: mutable darray[NamedChannel] = []| -> channels:
                raise RootError.Conflict if name in seen
                seen <- seen.add(name)
                channels.push(try named_channel(stream, directory, catalog.channels, name[:], budget, name[0:0]))

        effect SnapshotReads:
            def observe(points: view[i64], returned: view[i64]) -> bool

        handler static ReadOnly() for SnapshotReads:
            def observe(points: view[i64], returned: view[i64]) -> bool:
                true

        handler static Replay(budgets: view[i64], misses: mutable view[i64], entries: i64) for SnapshotReads:
            def observe(points: view[i64], returned: view[i64]) -> bool can[Memory.Allocate, Abort.Panic, Global.Read, Global.Write]:
                catch Residency::replay_reads(points, returned, budgets, misses, entries) can Global{Read,Write}:
                    reads:
                        reads == returned.len / 3
                    error failure:
                        false

        def read_snapshot(path: cstr, expected: PageReceipt, channels: darray[ChannelState]&, names: darray[sview]&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8], resident: ResidentBudget, budget: usize, shared: bool) -> CachedPageReadResult error[RootError] can[SnapshotReads, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            directory: PageDirectory = |stream|
                empty: LookupIndex = LookupIndex{heads: {}, links: []}
                scan: DirectoryScan = try read_directory(stream, budget, DirectoryMode.Full, &empty)
                scan.directory
            try check_predecessor(&directory, expected, shared)
            try copied_points(stream, &directory, expected.clock.i64(), channels, names, points, rows, payload, resident, budget) can Global{Read,Write}

        # The visible pages at POINTS of a snapshot whose file the caller holds. The outputs change only at the end.
        def copied_points(stream: mutable void&, directory: PageDirectory&, clock: i64, channels: darray[ChannelState]&, names: darray[sview]&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8], resident: ResidentBudget, budget: usize) -> CachedPageReadResult error[RootError] can[SnapshotReads, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            raise RootError.Conflict if:
                points.len % 2 != 0 or rows.len % 3 != 0 or channels.count != names.count
                resident.bytes < 0 or resident.entries < 0 or clock < 0
                any channel in channels where channel.retention < 0
            output, data, hits = |stream|
                resolved: darray[NamedChannel] = try resolve_channels(stream, directory, names, budget)
                for request in 0..<(points.len.i64() / 2) |stream, output: mutable darray[i64] = [], data: mutable darray[u8] = [], cache: mutable ResidentPages = PageResidency::empty(), hits: mutable i64 = 0| -> (output, data, hits):
                    page: PageAddress = PageAddress{channel: points[2 * request], address: points[2 * request + 1]}
                    raise RootError.Conflict if page.channel < 0 or page.channel >= names.count
                    found: bool = |cache, data, hits, stream|
                        state: ChannelState = channels[page.channel]
                        if page.address == clock and state.pending:
                            raise RootError.Exhausted if state.encoded.len > payload.len - data.count
                            data.extend(state.encoded)
                            hits += 1
                            true
                        elif PageResidency::touch(cache, page) is span:
                            assert(span.first <= span.end and span.end <= data.count and data.count <= payload.len)
                            raise RootError.Exhausted if span.end - span.first > payload.len - data.count
                            data <- PageResidency::reuse(data, span, payload.len)
                            hits += 1
                            true
                        elif (try visible_extent(stream, directory, resolved[page.channel], page.address, state.retention, budget)) is item:
                            raise RootError.Exhausted if item.length > (payload.len - data.count).u64()
                            _ = |data, stream, cache|
                                span: PageSpan = |data, stream|
                                    first: usize = data.count
                                    data.resize(first + item.length.usize())
                                    try fill_at(stream, item, data[0:data.count], first)
                                    PageSpan{first: first, end: data.count}
                                assert(span.end >= span.first and resident.bytes >= 0 and resident.entries >= 0)
                                cache <- PageResidency::remember(cache, page, span, resident) can Global{Read,Write}
                            true
                        else:
                            false
                    if found:
                        raise RootError.Exhausted if rows.len - output.count < 3
                        row: i64[3] = [request, page.address, data.count.i64()]
                        output.extend(row[:])
            raise RootError.Conflict if not (SnapshotReads.observe(points, output[:]) can Global{Read,Write})
            for index, cell in output[0:output.count].enumerate() |rows|:
                rows[index] <- cell
            if data.count > 0:
                _ = memcpy((&payload[0]).cast[mutable void&], (&data[0]).cast[void&], data.count)
            CachedPageReadResult{clock: clock, rows: output.count.i64() / 3, bytes: data.count.i64(), hits: hits, fetches: points.len.i64() / 2 - hits}

    public:
        def read_working_into(path: cstr, expected: PageReceipt, channels: darray[ChannelState]&, names: darray[sview]&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8], resident: ResidentBudget, budget: usize, shared: bool = false) -> CachedPageReadResult error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            can SnapshotReads with ReadOnly():
                return try read_snapshot(path, expected, channels, names, points, rows, payload, resident, budget, shared) can Global{Read,Write}

        def read_and_replay_into(path: cstr, expected: PageReceipt, channels: darray[ChannelState]&, names: darray[sview]&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8], resident: ResidentBudget, budget: usize, budgets: view[i64], misses: mutable view[i64], shared: bool = false) -> CachedPageReadResult error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            can SnapshotReads with Replay(budgets, misses, resident.entries):
                return try read_snapshot(path, expected, channels, names, points, rows, payload, resident, budget, shared) can Global{Read,Write}
