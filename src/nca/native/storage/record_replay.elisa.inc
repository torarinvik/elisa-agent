extend IndexedPages:
    private:
        # Select the body policy once per page. Metadata scans never open
        # payload extents. A replay stops before a later body that cannot fit.
        effect RecordBodies:
            def include_payload() -> bool

        handler static MetadataOnly() for RecordBodies:
            def include_payload() -> bool:
                false

        handler static VerifiedReplay() for RecordBodies:
            def include_payload() -> bool:
                true

        effect PageProjection[Row]:
            def project(position: u64, reference: view[u8], encoded: darray[u8]) -> Row error[RootError]

        handler static EncodedRow() for PageProjection[RecordRow]:
            def project(position: u64, reference: view[u8], encoded: darray[u8]) -> RecordRow error[RootError]:
                RecordRow{position: position, reference: darray[u8](reference), encoded: encoded}

        handler static DecodedRow() for PageProjection[ReplayRecord]:
            def project(position: u64, reference: view[u8], encoded: darray[u8]) -> ReplayRecord error[RootError]:
                ReplayRecord{position: position, reference: darray[u8](reference), value: try RecordCodec::decode(encoded[:])}

        handler static SelectedRow(type_id: sview, source: sview) for PageProjection[ReplayPayload]:
            def project(position: u64, reference: view[u8], encoded: darray[u8]) -> ReplayPayload error[RootError]:
                can RecordCodec::Projection[ReplayPayload] with RecordCodec::SelectedPayload(position, reference, type_id, source):
                    return try RecordCodec::projected[ReplayPayload](encoded[:])

        def record_rows[Row](stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, query: RecordQuery, payload_bytes: usize) -> darray[Row] error[RootError] can[RecordBodies, PageProjection[Row], Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return [] if channel.entries == 0 or query.limit == 0
            raise RootError.Corrupt if channel.number == 0
            if query.reference.len != 0:
                position: u64 = try reference_position(stream, directory, channel, query.reference, query.after)
                return [] if position == 0
                body: darray[u8] = |stream|
                    extent: PageExtent = try record_extent(directory, channel, position)
                    try verified_body(stream, extent, query.reference, payload_bytes)
                return [try PageProjection[Row].project(position, query.reference, body)]
            first, end = record_range(directory, channel, query.after)
            for item in directory.entries[first:end] |stream, remaining: mutable usize = payload_bytes, rows: mutable darray[Row] = []| -> rows:
                return rows if rows.count == query.limit
                bytes: u8[72] = try record_metadata(stream, item)
                encoded: darray[u8] = |stream|
                    if RecordBodies.include_payload():
                        raise RootError.Corrupt if item.address == 0
                        extent: PageExtent = try record_extent(directory, channel, item.address)
                        return rows if extent.length > remaining.u64() and rows.count != 0
                        try verified_body(stream, extent, bytes[1:72], remaining)
                    else:
                        []
                remaining -= encoded.count
                rows <- rows.push(try PageProjection[Row].project(item.address, bytes[1:72], encoded))

        def read_record_page[Row](path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> (receipt: PageReceipt, channel: NamedChannel, rows: darray[Row]) error[RootError] can[RecordBodies, PageProjection[Row], Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            directory: PageDirectory = |stream|
                empty: LookupIndex = LookupIndex{heads: {}, links: []}
                scan: DirectoryScan = try read_directory(stream, budget, DirectoryMode.Full, &empty)
                scan.directory
            channel: NamedChannel = |stream|
                catalog: ChannelCatalog = try channel_catalog(stream, &directory)
                try record_channel(stream, &directory, catalog, query.name, budget)
            rows: darray[Row] = try record_rows[Row](stream, &directory, channel, query, payload_bytes)
            (PageReceipts::of(&directory), channel, rows)

        def replay_page[Row](path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> darray[Row] error[RootError] can[PageProjection[Row], Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can RecordBodies with VerifiedReplay():
                _, _, batch = try read_record_page[Row](path, query, budget, payload_bytes)
                return batch

        def encoded_replay(path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> darray[RecordRow] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can PageProjection[RecordRow] with EncodedRow():
                return try replay_page[RecordRow](path, query, budget, payload_bytes)

    public:
        def read_records(path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> RecordResult error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can RecordBodies with MetadataOnly():
                can PageProjection[RecordRow] with EncodedRow():
                    receipt, channel, rows = try read_record_page[RecordRow](path, query, budget, payload_bytes)
                    return RecordResult{receipt: receipt, used: channel.used, entries: channel.entries, position: channel.position, rows: rows}

        def replay_records_into(path: cstr, query: RecordQuery, rows: mutable view[u64], references: mutable view[u8], payload: mutable view[u8], budget: usize, payload_bytes: usize) -> usize error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if query.reference.len != 0
            raise RootError.Exhausted if query.limit > rows.len / 2 or query.limit > references.len / 71
            records: darray[RecordRow] =
                capacity: usize = payload.len if payload.len < payload_bytes else payload_bytes
                try encoded_replay(path, query, budget, capacity)
            # Match object replay validation before touching any caller storage.
            for row in records:
                try RecordCodec::validate(row.encoded[:])
            for index, row in records[:].enumerate() |rows, references, payload, end: mutable usize = 0|:
                _ = memcpy((&references[index * 71]).cast[mutable void&], (&row.reference[0]).cast[void&], 71)
                _ = memcpy((&payload[end]).cast[mutable void&], (&row.encoded[0]).cast[void&], row.encoded.count)
                end += row.encoded.count
                rows[index * 2] <- row.position
                rows[index * 2 + 1] <- end.u64()
            records.count

        def replay_records(path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> darray[ReplayRecord] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if query.reference.len != 0
            can PageProjection[ReplayRecord] with DecodedRow():
                return try replay_page[ReplayRecord](path, query, budget, payload_bytes)

        def replay_payloads(path: cstr, query: RecordQuery, type_id: sview, source: sview, budget: usize, payload_bytes: usize) -> darray[ReplayPayload] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if query.reference.len != 0
            can PageProjection[ReplayPayload] with SelectedRow(type_id, source):
                rows = try replay_page[ReplayPayload](path, query, budget, payload_bytes)
                # Preserve the final scanned position even when no records match.
                return [row for index, row in rows.enumerate() if row.matched or index + 1 == rows.count]
