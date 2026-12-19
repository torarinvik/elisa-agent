extend IndexedPages:
    private:
        # Select the body policy once per page. Metadata scans never open
        # payload extents. A replay stops before a later body that cannot fit.
        effect RecordBodies:
            def include_payload() -> bool

            def on_empty(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, budget: usize) -> bool error[RootError]

        handler static MetadataOnly() for RecordBodies:
            def include_payload() -> bool:
                false

            def on_empty(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, budget: usize) -> bool error[RootError]:
                false

        handler static VerifiedReplay() for RecordBodies:
            def include_payload() -> bool:
                true

            def on_empty(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, budget: usize) -> bool error[RootError]:
                false

        # An unchanged index can verify its cached reference in this snapshot.
        # If the cursor advances the caller must check the resulting index instead.
        handler static VerifyRetained(reference: view[u8]) for RecordBodies:
            def include_payload() -> bool:
                true

            def on_empty(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, budget: usize) -> bool error[RootError]:
                try verified_retention(stream, directory, channel, reference, budget)

        handler static CheckRetained(references: view[sview], retained: mutable view[u8], payloads: bool) for RecordBodies:
            def include_payload() -> bool:
                payloads

            def on_empty(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, budget: usize) -> bool error[RootError]:
                flags: darray[u8] =
                    for index, reference in references.enumerate() |stream, flags: mutable darray[u8] = [0 for _ in references]| -> flags:
                        present: bool = try verified_retention(stream, directory, channel, reference, budget)
                        flags[index] <- 1 if present else 0
                for index, flag in flags.enumerate() |retained|:
                    retained[index] <- flag
                true

        def verified_retention(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, reference: view[u8], budget: usize) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return false if reference.len == 0 or channel.entries == 0
            raise RootError.Corrupt if channel.number == 0
            _ = |stream|
                body: darray[u8] = |stream|
                    position = try reference_position(stream, directory, channel, reference)
                    return false if position == 0
                    try verified_body(stream, try record_extent(directory, channel, position), reference, budget)
                try RecordCodec::validate(body[:])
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

        def selected_rows(rows: darray[ReplayPayload]&) -> darray[ReplayPayload] can[Memory.Allocate, Abort.Panic]:
            # Preserve the final scanned position even when no records match.
            [row for index, row in rows.enumerate() if row.matched or index + 1 == rows.count]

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

        def read_record_page[Row](path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> (receipt: PageReceipt, channel: NamedChannel, rows: darray[Row], retained: bool) error[RootError] can[RecordBodies, PageProjection[Row], Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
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
            receipt = PageReceipts::of(&directory)
            _ = |stream|
                rows: darray[Row] = try record_rows[Row](stream, &directory, channel, query, payload_bytes)
                return (receipt, channel, rows, false) if rows.count != 0
            retained = try RecordBodies.on_empty(stream, &directory, channel, payload_bytes)
            (receipt, channel, [], retained)

        def replay_page[Row](path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> darray[Row] error[RootError] can[PageProjection[Row], Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can RecordBodies with VerifiedReplay():
                _, _, batch, _ = try read_record_page[Row](path, query, budget, payload_bytes)
                return batch

        def encoded_replay(path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> darray[RecordRow] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can PageProjection[RecordRow] with EncodedRow():
                return try replay_page[RecordRow](path, query, budget, payload_bytes)

    public:
        # Write ordered retention flags only if this snapshot has no rows after the cursor.
        def retained_at_cursor(path: cstr, name: view[u8], after: u64, references: view[sview], retained: mutable view[u8], budget: usize, payload_bytes: usize) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if references.len != retained.len
            query: RecordQuery = RecordQuery{name: name, reference: name[:0], after: after, limit: 1}
            can RecordBodies with CheckRetained(references, retained, false):
                can PageProjection[RecordRow] with EncodedRow():
                    _, _, _, unchanged = try read_record_page[RecordRow](path, query, budget, payload_bytes)
                    return unchanged

        def read_records(path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> RecordResult error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can RecordBodies with MetadataOnly():
                can PageProjection[RecordRow] with EncodedRow():
                    receipt, channel, rows, _ = try read_record_page[RecordRow](path, query, budget, payload_bytes)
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
                return selected_rows(&rows)

        def refresh_payloads(path: cstr, query: RecordQuery, type_id: sview, source: sview, reference: view[u8], budget: usize, payload_bytes: usize) -> (selected: darray[ReplayPayload], retained: bool) error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if query.reference.len != 0 or reference.len == 0 or query.limit == 0
            can RecordBodies with VerifyRetained(reference):
                can PageProjection[ReplayPayload] with SelectedRow(type_id, source):
                    _, _, rows, retained = try read_record_page[ReplayPayload](path, query, budget, payload_bytes)
                    return (selected_rows(&rows), retained)

        # Read the next verified page, or publish ordered retention flags if no page remains.
        def refresh_payload_batch(path: cstr, query: RecordQuery, type_id: sview, source: sview, references: view[sview], retained: mutable view[u8], budget: usize, payload_bytes: usize) -> darray[ReplayPayload] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if query.reference.len != 0 or query.limit == 0 or references.len != retained.len
            can RecordBodies with CheckRetained(references, retained, true):
                can PageProjection[ReplayPayload] with SelectedRow(type_id, source):
                    _, _, rows, _ = try read_record_page[ReplayPayload](path, query, budget, payload_bytes)
                    return selected_rows(&rows)
