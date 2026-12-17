include "std:sha256.elisa"
include "./record_layout.elisa.inc"
include "./record_codec.elisa.inc"

struct RecordQuery:
    name: view[u8]
    reference: view[u8]
    after: u64
    limit: usize

struct RecordRow:
    position: u64
    reference: darray[u8]
    encoded: darray[u8]

struct ReplayRecord:
    position: u64
    reference: darray[u8]
    value: RecordValue

struct RecordBatch:
    values: darray[RecordValue]
    missing: bool

struct RecordPayloadBatch:
    values: darray[darray[u8]]
    missing: bool

struct RecordResult:
    receipt: PageReceipt
    used: u64
    entries: u64
    position: u64
    rows: darray[RecordRow]

extend IndexedPages:
    public:
        def record_reference(encoded: view[u8]) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.Exhausted if encoded.len.u64() > 0x1fffffffffffffff
            digest: u8[32] = Sha256::digest(encoded)
            for byte in digest[0:32] |reference: mutable darray[u8] = [115, 104, 97, 50, 53, 54, 58]| -> reference:
                reference <- reference.push(RecordCodec::hex_digit(byte >> 4)).push(RecordCodec::hex_digit(byte & 15))

        def valid_record_evidence(references: view[u8], outcomes: view[u8], expected: view[u8]) -> bool error[RootError] can[Abort.Panic, Memory.Allocate]:
            return false if references.len % 71 != 0 or references.len / 71 != outcomes.len
            raise RootError.Exhausted if outcomes.len > (0x1fffffffffffffff - 22) / 75
            can EvidenceSource with PackedEvidence(references):
                return try check_evidence(outcomes, expected)

        def valid_text_evidence(references: darray[sview]&, outcomes: view[u8], expected: view[u8]) -> bool error[RootError] can[Abort.Panic, Memory.Allocate]:
            return false if references.count != outcomes.len
            can EvidenceSource with TextEvidence(references):
                return try check_evidence(outcomes, expected)

    private:
        effect EvidenceSource:
            def append_key(message: mutable darray[u8], index: usize) -> darray[u8]

        handler static PackedEvidence(references: view[u8]) for EvidenceSource:
            def append_key(message: mutable darray[u8], index: usize) -> darray[u8]:
                message <- reference_header(message)
                message <- message.extend(references[71 * index:71 * index + 71])
                message

        handler static TextEvidence(references: darray[sview]&) for EvidenceSource:
            def append_key(message: mutable darray[u8], index: usize) -> darray[u8]:
                message <-
                    if references[index].len == 71:
                        reference_header(message)
                    else:
                        frame_header(message, 's', references[index].len)
                message <- message.extend(references[index])
                message

        def reference_header(message: mutable darray[u8]) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            message += "s71:"
            message

        def frame_header(message: mutable darray[u8], tag: u8, length: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            message <- message.push(tag)
            message <- f64_fmt_push_digit_run(&message, length.u64(), f64_fmt_digit_count(length.u64()), 0)
            message <- message.push(':')
            message

        # value_digest frames each UTF-8 string by its byte length. Outcomes
        # constrain the evidence but do not contribute to the benchmark identity.
        def check_evidence(outcomes: view[u8], expected: view[u8]) -> bool error[RootError] can[EvidenceSource, Abort.Panic, Memory.Allocate]:
            return false if outcomes.len == 0 or expected.len != 71
            actual: darray[u8] =
                encoded: darray[u8] =
                    for index, bit in outcomes.enumerate() |message: mutable darray[u8] = frame_header([], 'l', outcomes.len)| -> message:
                        return false if bit != '0' and bit != '1'
                        message <- EvidenceSource.append_key(message, index)
                try record_reference(encoded[:])
            same_bytes(actual[:], expected)

        def verify_identity(encoded: view[u8], reference: view[u8]) -> void error[RootError] can[Abort.Panic, Memory.Allocate]:
            actual: darray[u8] = try record_reference(encoded)
            raise RootError.DigestMismatch if not same_bytes(actual[0:actual.count], reference)

        def record_channel(stream: mutable void&, directory: PageDirectory&, catalog: ChannelCatalog, name: view[u8], budget: usize) -> NamedChannel error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            channel: NamedChannel = |stream|
                try named_channel(stream, directory, catalog.channels, name, budget, name[0:0])
            raise RootError.Conflict if channel.kind == 1
            raise RootError.Corrupt if channel.used > catalog.used or channel.position > 0x7fffffffffffffff
            raise RootError.Corrupt if channel.kind == 0 and channel.entries != 0
            channel

        def record_metadata(stream: mutable void&, item: PageExtent) -> u8[72] error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Corrupt if item.length != 72 or item.address == 0
            bytes: mutable u8[72] = []
            try fill(stream, item, bytes[0:72])
            bytes if bytes[0] == 0 and RecordCodec::valid_reference(bytes[1:72]) else raise RootError.Corrupt

        def record_extent(directory: PageDirectory&, channel: NamedChannel, position: u64) -> PageExtent error[RootError] can[Abort.Panic]:
            requires channel.number > 0 and position > 0
            item: PageExtent = get latest(directory, channel.number * 2 - 1, position) else raise RootError.Corrupt
            raise RootError.Corrupt if item.address != position
            item

        def record_range(directory: PageDirectory&, channel: NamedChannel, after: u64) -> (first: usize, end: usize) can[Abort.Panic]:
            metadata: u64 = channel.number * 2
            (upper_bound(&directory.entries, metadata, after), upper_bound(&directory.entries, metadata, 0xffffffffffffffff))

        # Metadata starts with a zero flag, which leaves the zero CRC seed
        # unchanged. The directory CRC only excludes candidates. Always
        # compare full references and keep looking for duplicate bindings.
        def reference_position(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, reference: view[u8], after: u64 = 0) -> u64 error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return 0 if channel.entries == 0 or reference.len != 71
            first, end = record_range(directory, channel, after)
            checksum: u64 = StoreRoots::checksum(reference)
            for item in directory.entries[first:end] |stream, position: mutable u64 = 0| -> position:
                raise RootError.Corrupt if item.length != 72 or item.address == 0
                if item.checksum == checksum:
                    bytes: u8[72] = try record_metadata(stream, item)
                    if same_bytes(bytes[1:72], reference):
                        raise RootError.Corrupt if position != 0
                        position <- item.address

        def verified_body(stream: mutable void&, extent: PageExtent, reference: view[u8], budget: usize) -> darray[u8] error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            body: darray[u8] = try loaded_extent(stream, extent, budget)
            try verify_identity(body[0:body.count], reference)
            body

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

        def record_rows(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, query: RecordQuery, payload_bytes: usize) -> darray[RecordRow] error[RootError] can[RecordBodies, Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return [] if channel.entries == 0 or query.limit == 0
            raise RootError.Corrupt if channel.number == 0
            if query.reference.len != 0:
                position: u64 = try reference_position(stream, directory, channel, query.reference, query.after)
                return [] if position == 0
                extent: PageExtent = try record_extent(directory, channel, position)
                return [RecordRow{position: position, reference: [byte for byte in query.reference], encoded: try verified_body(stream, extent, query.reference, payload_bytes)}]
            first, end = record_range(directory, channel, query.after)
            for item in directory.entries[first:end] |stream, remaining: mutable usize = payload_bytes, rows: mutable darray[RecordRow] = []| -> rows:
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
                rows.push(RecordRow{position: item.address, reference: [byte for byte in bytes[1:72]], encoded: encoded})

        effect RecordReferenceSource:
            def at(index: usize) -> view[u8]

        handler static ByteReferences(references: darray[darray[u8]]&) for RecordReferenceSource:
            def at(index: usize) -> view[u8]:
                references[index][:]

        handler static TextReferences(references: darray[sview]&) for RecordReferenceSource:
            def at(index: usize) -> view[u8]:
                references[index]

        # Chain requests with equal checksums. Matching every link preserves
        # repeated requests without confusing checksum collisions for hits.
        def requested_positions(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, count: usize) -> darray[u64] error[RootError] can[RecordReferenceSource, Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            heads, earlier =
                for index in 0..<count |heads: mutable dict[u64, usize] = {}, links: mutable darray[usize] = []| -> (heads, links):
                    key: u64 = StoreRoots::checksum(RecordReferenceSource.at(index))
                    links <- links.push(get heads[key] else 0)
                    heads <- heads.put(key, links.count) can Global{Read,Write}
            first, end = record_range(directory, channel, 0)
            for item in directory.entries[first:end] |stream, positions: mutable darray[u64] = [0 for _ in 0..<count]| -> positions:
                raise RootError.Corrupt if item.length != 72 or item.address == 0
                head: usize = get heads[item.checksum] else 0
                if head != 0:
                    bytes: u8[72] = try record_metadata(stream, item)
                    positions <-
                        while cursor != 0 |cursor: mutable usize = head, positions| -> positions:
                            cursor <- |positions|
                                if same_bytes(bytes[1:72], RecordReferenceSource.at(cursor - 1)):
                                    raise RootError.Corrupt if positions[cursor - 1] != 0
                                    positions[cursor - 1] <- item.address
                                earlier[cursor - 1]

        def lookup_ordered(path: cstr, name: view[u8], count: usize, budget: usize, payload_bytes: usize) -> RecordBatch error[RootError] can[RecordReferenceSource, Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            directory: PageDirectory = |stream|
                empty: LookupIndex = LookupIndex{heads: {}, links: []}
                scan: DirectoryScan = try read_directory(stream, budget, DirectoryMode.Full, &empty)
                scan.directory
            channel: NamedChannel = |stream|
                catalog: ChannelCatalog = try channel_catalog(stream, &directory)
                try record_channel(stream, &directory, catalog, name, budget)
            return RecordBatch{values: [], missing: count != 0} if channel.entries == 0 or count == 0
            raise RootError.Corrupt if channel.number == 0
            # One reference needs no hash table or collision chain.
            positions: darray[u64] = |stream|
                if count == 1:
                    reference: view[u8] = RecordReferenceSource.at(0)
                    [try reference_position(stream, &directory, channel, reference)]
                else:
                    try requested_positions(stream, &directory, channel, count) can Global{Read,Write}
            for index, position in positions.enumerate() |stream, remaining: mutable usize = payload_bytes, values: mutable darray[RecordValue] = []| -> RecordBatch{values: values, missing: false}:
                return RecordBatch{values: values, missing: true} if position == 0
                value, used = |stream|
                    body: darray[u8] = |stream|
                        extent: PageExtent = try record_extent(&directory, channel, position)
                        return RecordBatch{values: values, missing: false} if extent.length > remaining.u64() and index > 0
                        try verified_body(stream, extent, RecordReferenceSource.at(index), remaining)
                    (try RecordCodec::decode(body[0:body.count]), body.count)
                remaining -= used
                values <- values.push(value)

        # Preserve the same snapshot, canonical decoder and missing prefix.
        # Only the payload crosses the host boundary.
        def project_payloads(batch: RecordBatch&) -> RecordPayloadBatch error[RootError] can[Abort.Panic, Memory.Allocate]:
            for value in batch.values |payloads: mutable darray[darray[u8]] = []| -> RecordPayloadBatch{values: payloads, missing: batch.missing}:
                try validate_metadata(&value)
                payloads <- payloads.push(value.payload)

        def replay_page(path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> RecordResult error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can RecordBodies with VerifiedReplay():
                return try read_record_page(path, query, budget, payload_bytes)

        def read_record_page(path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> RecordResult error[RootError] can[RecordBodies, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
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
            rows: darray[RecordRow] = try record_rows(stream, &directory, channel, query, payload_bytes)
            RecordResult{receipt: PageReceipts::of(&directory), used: channel.used, entries: channel.entries, position: channel.position, rows: rows}

    public:
        def lookup_records(path: cstr, name: view[u8], references: darray[darray[u8]]&, budget: usize, payload_bytes: usize) -> RecordBatch error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can RecordReferenceSource with ByteReferences(references):
                return try lookup_ordered(path, name, references.count, budget, payload_bytes) can Global{Read,Write}

        def lookup_payloads(path: cstr, name: view[u8], references: darray[darray[u8]]&, budget: usize, payload_bytes: usize) -> RecordPayloadBatch error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            batch: RecordBatch = try lookup_records(path, name, references, budget, payload_bytes) can Global{Read,Write}
            try project_payloads(&batch)

        def lookup_text_records(path: cstr, name: view[u8], references: darray[sview]&, budget: usize, payload_bytes: usize) -> RecordBatch error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can RecordReferenceSource with TextReferences(references):
                return try lookup_ordered(path, name, references.count, budget, payload_bytes) can Global{Read,Write}

        def lookup_text_payloads(path: cstr, name: view[u8], references: darray[sview]&, budget: usize, payload_bytes: usize) -> RecordPayloadBatch error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            batch: RecordBatch = try lookup_text_records(path, name, references, budget, payload_bytes) can Global{Read,Write}
            try project_payloads(&batch)

        def read_records(path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> RecordResult error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can RecordBodies with MetadataOnly():
                return try read_record_page(path, query, budget, payload_bytes)

        def replay_records_into(path: cstr, query: RecordQuery, rows: mutable view[u64], references: mutable view[u8], payload: mutable view[u8], budget: usize, payload_bytes: usize) -> usize error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if query.reference.len != 0
            raise RootError.Exhausted if query.limit > rows.len / 2 or query.limit > references.len / 71
            page: RecordResult =
                capacity: usize = payload.len if payload.len < payload_bytes else payload_bytes
                try replay_page(path, query, budget, capacity)
            # Match object replay validation before touching any caller storage.
            for row in page.rows:
                _ = try RecordCodec::decode(row.encoded[:])
            for index, row in page.rows[:].enumerate() |rows, references, payload, end: mutable usize = 0|:
                _ = memcpy((&references[index * 71]).cast[mutable void&], (&row.reference[0]).cast[void&], 71)
                _ = memcpy((&payload[end]).cast[mutable void&], (&row.encoded[0]).cast[void&], row.encoded.count)
                end += row.encoded.count
                rows[index * 2] <- row.position
                rows[index * 2 + 1] <- end.u64()
            page.rows.count

        def replay_records(path: cstr, query: RecordQuery, budget: usize, payload_bytes: usize) -> darray[ReplayRecord] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if query.reference.len != 0
            page: RecordResult = try replay_page(path, query, budget, payload_bytes)
            [ReplayRecord{position: row.position, reference: row.reference, value: try RecordCodec::decode(row.encoded[0:row.encoded.count])} for row in page.rows]

# The codec supplies canonical bodies. Elisa verifies the digest and
# checks provenance against the same generation used for publication.
struct RecordAppend:
    position: u64
    reference: darray[u8]

struct EncodedRecords:
    ends: darray[u64]
    references: darray[u8]
    payload: darray[u8]

struct RecordReplacement:
    previous: darray[u8]
    value: RecordValue

struct RecordReplacementResult:
    released: u64
    position: u64
    reference: darray[u8]

struct EvictionSummary:
    processed: usize
    removed: usize
    released: u64

struct EvictionCandidate:
    reference: view[u8]
    protected: bool

struct EvictionRequest:
    reference: darray[u8]
    protected: bool

struct RecordChange:
    name: view[u8]
    reference: view[u8]
    encoded: view[u8]
    remove: u64

extend IndexedPages:
    private:
        # A replacement must name its predecessor among its parents. Resolve
        # that position during the parent walk, including repeated references.
        def check_links(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, body: view[u8], forbidden: view[u8], budget: usize) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            fields: RecordFields = try RecordLayout::read(body)
            previous: darray[u8] = |stream|
                predecessor: u64 = |stream|
                    while offset < fields.parents_end |stream, offset: mutable usize = fields.parents, found: mutable u64 = 0| -> found:
                        raise RootError.MissingParent if fields.parents_end - offset < 73 or body[offset] != 34 or body[offset + 72] != 34
                        found <- |stream|
                            parent: view[u8] = body[offset + 1:offset + 72]
                            raise RootError.RetainedParent if same_bytes(parent, forbidden)
                            if forbidden.len == 0:
                                position: u64 = try reference_position(stream, directory, channel, parent)
                                raise RootError.MissingParent if position == 0
                                position if fields.supersedes != 0 and same_bytes(parent, body[fields.supersedes:fields.supersedes + 71]) else found
                            else:
                                found
                        offset += 73
                        if offset < fields.parents_end:
                            raise RootError.Corrupt if body[offset] != 44 or offset + 1 == fields.parents_end
                            offset += 1
                return if forbidden.len != 0 or fields.supersedes == 0
                raise RootError.Corrupt if channel.number == 0
                raise RootError.MissingParent if predecessor == 0
                try verified_body(stream, try record_extent(directory, channel, predecessor), body[fields.supersedes:fields.supersedes + 71], budget)
            prior: RecordFields = try RecordLayout::read(previous[0:previous.count])
            raise RootError.SupersessionType if not same_bytes(previous[prior.type_start:previous.count - 2], body[fields.type_start:body.len - 2])

        def check_removal(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, change: RecordChange, budget: usize) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires change.reference.len == 71 and channel.number > 0 and change.remove > 0
            # Include the target in the same bounded scan as its possible children.
            affected: view[PageExtent] =
                data: u64 = channel.number * 2 - 1
                directory.entries[upper_bound(&directory.entries, data, change.remove - 1):upper_bound(&directory.entries, data, 0xffffffffffffffff)]
            raise RootError.Corrupt if affected.len == 0 or affected[0].address != change.remove or affected[0].length != change.encoded.len.u64()
            scratch: mutable darray[u8] =
                largest: u64 = (item.length if item.length > size else size for item in affected with size: u64 = 0)
                raise RootError.Exhausted if largest > budget.u64()
                [0 for _ in 0..<largest.usize()]
            for index, item in affected.enumerate() |stream, scratch|:
                try fill_at(stream, item, scratch[0:scratch.count], 0)
                body: view[u8] = scratch[0:item.length.usize()]
                if index == 0:
                    raise RootError.Corrupt if not same_bytes(body, change.encoded)
                else:
                    try check_links(stream, directory, channel, body, change.reference, budget)

        # A caller supplying a receipt requests an exact raw edit. Only the
        # typed append path computes its own reference and accepts duplicates.
        def record_frame(path: cstr, expected: PageReceipt?, change: RecordChange, budget: usize, payload_bytes: usize) -> (frame: ChannelFrame, existing: u64) error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            directory: PageDirectory = |stream|
                empty: LookupIndex = LookupIndex{heads: {}, links: []}
                scan: DirectoryScan = try read_directory(stream, budget, DirectoryMode.Full, &empty)
                scan.directory
            if expected is receipt:
                try check_predecessor(&directory, receipt)
            removed, edits, updated = |stream|
                catalog: ChannelCatalog = try channel_catalog(stream, &directory)
                old: NamedChannel = try record_channel(stream, &directory, catalog, change.name, budget)
                total: usize = catalog.channels + (1 if old.number == 0 else 0)
                raise RootError.Exhausted if budget < 25 or change.name.len > budget - 25 or change.encoded.len > payload_bytes
                if change.reference.len == 71:
                    if expected != null:
                        try verify_identity(change.encoded, change.reference)
                    position: u64 = try reference_position(stream, &directory, old, change.reference)
                    if position != change.remove:
                        raise RootError.Conflict if expected != null
                        raise RootError.Corrupt if old.number == 0
                        raise RootError.Corrupt if position == 0
                        body: darray[u8] = try loaded_extent(stream, try record_extent(&directory, old, position), payload_bytes)
                        return (ChannelFrame{directory: directory, catalog: catalog, edits: [], removed: [], deleted: 0}, position) if same_bytes(body[0:body.count], change.encoded) else raise RootError.DigestMismatch
                    elif position == 0:
                        try check_links(stream, &directory, old, change.encoded, change.reference[0:0], payload_bytes)
                    elif old.number > 0 and change.remove > 0:
                        try check_removal(stream, &directory, old, change, payload_bytes)
                    else:
                        raise RootError.Conflict
                elif change.reference.len != 0 or change.remove != 0 or change.encoded.len != 0:
                    raise RootError.Conflict
                removed, channel, used = |stream|
                    number: u64 = total.u64() if old.number == 0 else old.number
                    charge: u64 = change.encoded.len.u64() + change.reference.len.u64()
                    if change.remove != 0:
                        raise RootError.Conflict if charge > old.used or old.entries == 0
                        mask: darray[bool] = [item.address == change.remove and (item.channel == number * 2 or item.channel == number * 2 - 1) for item in directory.entries]
                        raise RootError.Conflict if (n + 1 for drop in mask if drop with n: usize = 0) != 2
                        (mask, NamedChannel{number: number, kind: 2, position: old.position, used: old.used - charge, entries: old.entries - 1}, catalog.used - charge)
                    else:
                        raise RootError.Capacity if charge > catalog.capacity - catalog.used
                        raise RootError.Exhausted if change.reference.len != 0 and old.position == 0x7fffffffffffffff
                        added: u64 = 0 if change.reference.len == 0 else 1
                        empty: darray[bool] = []
                        (empty, NamedChannel{number: number, kind: 2, position: old.position + added, used: old.used + charge, entries: old.entries + added}, catalog.used + charge)
                edits: darray[ChannelEdit] = [] if change.reference.len == 0 and old.kind == 2 else [ChannelEdit{source: 0, channel: channel, first: 0, replacement: []}]
                (removed, edits, ChannelCatalog{capacity: catalog.capacity, used: used, channels: total, fingerprint: catalog.fingerprint})
            (ChannelFrame{directory: directory, catalog: updated, edits: edits, removed: removed, deleted: 2 if change.remove != 0 else 0}, 0.u64())

        def commit_record(path: cstr, frame: ChannelFrame&, transaction: u64, change: RecordChange, budget: usize) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            result: PageDirectory =
                encoded: PackedFrame =
                    writes: darray[ChannelWrite] =
                        if change.remove != 0 or change.reference.len == 0:
                            []
                        else:
                            [ChannelWrite{address: frame.edits[0].channel.position, bytes: change.encoded, key: change.reference}]
                    batches: darray[ChannelBatch] = [ChannelBatch{name: change.name, writes: writes}]
                    packed_frame(frame, &batches, frame.directory.clock)
                try publish_frame(path, frame, transaction, frame.directory.clock, encoded.rows[0:encoded.rows.count], encoded.data[0:encoded.data.count], budget)
            PageReceipts::of(&result)

        def admit_record(path: cstr, transaction: u64, change: RecordChange, budget: usize, payload_bytes: usize) -> u64 error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            while position == 0 |position: mutable u64 = 0| -> position:
                position <-
                    frame, existing = try record_frame(path, null, change, budget, payload_bytes)
                    return existing if existing != 0
                    raise RootError.Conflict if transaction == frame.directory.root.transaction
                    catch commit_record(path, &frame, transaction, change, budget):
                        _:
                            frame.edits[0].channel.position
                        error failure:
                            raise failure if failure != RootError.Conflict
                            current: PageReceipt = try inspect(path, budget)
                            0.u64() if current.store == frame.directory.root.store and current.generation > frame.directory.root.generation else raise failure

        def validate_record(body: view[u8]) -> void error[RootError] can[Abort.Panic, Memory.Allocate]:
            value: RecordValue = try RecordCodec::decode(body)
            try validate_metadata(&value)

        def validate_metadata(value: RecordValue&) -> void error[RootError] can[Abort.Panic]:
            raise RootError.Corrupt if value.producer.count == 0
            return if value.supersedes.count == 0
            for parent in value.parents:
                return if same_bytes(parent[0:parent.count], value.supersedes[0:value.supersedes.count])
            raise RootError.Corrupt

        effect EvictionSource:
            def candidate(index: usize) -> EvictionCandidate

        handler static StructuredCandidates(requests: darray[EvictionRequest]&) for EvictionSource:
            def candidate(index: usize) -> EvictionCandidate:
                EvictionCandidate{reference: requests[index].reference[:], protected: requests[index].protected}

        handler static TextCandidates(references: darray[sview]&, protection: view[u8]) for EvictionSource:
            def candidate(index: usize) -> EvictionCandidate:
                EvictionCandidate{reference: references[index], protected: protection[index] != 0}

        handler static PackedCandidates(references: view[u8], protection: view[u8]) for EvictionSource:
            def candidate(index: usize) -> EvictionCandidate:
                EvictionCandidate{reference: references[71 * index:71 * index + 71], protected: protection[index] != 0}

        # The two policies share the same parent and integrity checks.
        effect RecordProtection:
            def keep(protected: bool) -> bool

        handler static PreserveEvidence() for RecordProtection:
            def keep(protected: bool) -> bool:
                protected

        handler static WithdrawEvidence() for RecordProtection:
            def keep(protected: bool) -> bool:
                false

        # A zero charge is a kept record. End before a missing reference so
        # the caller can identify it from the length of the processed prefix.
        def evict_prefix(path: cstr, name: view[u8], transaction: u64, count: usize, needed: u64, charges: mutable view[u64], budget: usize, payload_bytes: usize) -> EvictionSummary error[RootError] can[EvictionSource, RecordProtection, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            for index in 0..<count |charges, removed: mutable usize = 0, total: mutable u64 = 0| -> EvictionSummary{processed: count, removed: removed, released: total}:
                return EvictionSummary{processed: index, removed: removed, released: total} if total >= needed
                charges[index] <- |total, removed|
                    request: EvictionCandidate = EvictionSource.candidate(index)
                    charge: u64 =
                        if RecordProtection.keep(request.protected):
                            0
                        else:
                            catch remove_record(path, name, request.reference, transaction + index.u64(), budget, payload_bytes):
                                released:
                                    return EvictionSummary{processed: index, removed: removed, released: total} if released == 0
                                    released
                                error failure:
                                    # Match the backend's recoverable invalid-record outcomes.
                                    raise failure if not (failure == RootError.RetainedParent or failure == RootError.Corrupt or failure == RootError.Unsupported or failure == RootError.MissingParent or failure == RootError.DigestMismatch or failure == RootError.SupersessionType)
                                    0.u64()
                    # A last removal can exceed the target. Saturate only the
                    # summary, leaving every individual charge exact.
                    total <- total + charge if charge <= 0xffffffffffffffff - total else 0xffffffffffffffff
                    removed += 1 if charge != 0 else 0
                    charge

        # A positive charge is written only after publication succeeds.
        # On error the caller can still reconcile earlier committed removals.
        def evict_candidates(path: cstr, name: view[u8], transaction: u64, count: usize, needed: u64, forced: bool, charges: mutable view[u64], budget: usize, payload_bytes: usize) -> EvictionSummary error[RootError] can[EvictionSource, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if transaction == 0 or count.u64() > 0xffffffffffffffff - transaction
            raise RootError.Exhausted if charges.len < count
            for index in 0..<count |charges|:
                charges[index] <- 0
            if forced:
                can RecordProtection with WithdrawEvidence():
                    return try evict_prefix(path, name, transaction, count, needed, charges, budget, payload_bytes)
            can RecordProtection with PreserveEvidence():
                return try evict_prefix(path, name, transaction, count, needed, charges, budget, payload_bytes)

        def validate_protection(protection: view[u8]) -> void error[RootError] can[Abort.Panic]:
            for flag in protection:
                raise RootError.Corrupt if flag > 1

    public:
        def evict_records_into(path: cstr, name: view[u8], transaction: u64, requests: darray[EvictionRequest]&, needed: u64, forced: bool, charges: mutable view[u64], budget: usize, payload_bytes: usize) -> usize error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can EvictionSource with StructuredCandidates(requests):
                return (try evict_candidates(path, name, transaction, requests.count, needed, forced, charges, budget, payload_bytes)).processed

        def evict_text_into(path: cstr, name: view[u8], transaction: u64, references: darray[sview]&, protection: view[u8], needed: u64, forced: bool, charges: mutable view[u64], budget: usize, payload_bytes: usize) -> usize error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            (try evict_text_summary(path, name, transaction, references, protection, needed, forced, charges, budget, payload_bytes)).processed

        def evict_text_summary(path: cstr, name: view[u8], transaction: u64, references: darray[sview]&, protection: view[u8], needed: u64, forced: bool, charges: mutable view[u64], budget: usize, payload_bytes: usize) -> EvictionSummary error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Corrupt if references.count != protection.len
            try validate_protection(protection)
            can EvictionSource with TextCandidates(references, protection):
                return try evict_candidates(path, name, transaction, protection.len, needed, forced, charges, budget, payload_bytes)

        def evict_encoded_into(path: cstr, name: view[u8], transaction: u64, references: view[u8], protection: view[u8], needed: u64, forced: bool, charges: mutable view[u64], budget: usize, payload_bytes: usize) -> usize error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Corrupt if references.len % 71 != 0 or references.len / 71 != protection.len
            try validate_protection(protection)
            can EvictionSource with PackedCandidates(references, protection):
                return (try evict_candidates(path, name, transaction, protection.len, needed, forced, charges, budget, payload_bytes)).processed

        def evict_records(path: cstr, name: view[u8], transaction: u64, requests: darray[EvictionRequest]&, needed: u64, forced: bool, budget: usize, payload_bytes: usize) -> darray[u64] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            charges: mutable darray[u64] = [0 for _ in requests[:]]
            processed: usize = try evict_records_into(path, name, transaction, requests, needed, forced, charges[:], budget, payload_bytes)
            charges <- charges.resize(processed)
            charges

        # Zero means absent. Every removed record also releases its 71-byte key.
        def remove_record(path: cstr, name: view[u8], reference: view[u8], transaction: u64, budget: usize, payload_bytes: usize) -> u64 error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if transaction == 0
            return 0 if reference.len != 71
            query: RecordQuery = RecordQuery{name: name, reference: reference, after: 0, limit: 1}
            while released == 0 |released: mutable u64 = 0| -> released:
                released <-
                    snapshot: RecordResult = try read_records(path, query, budget, payload_bytes)
                    return 0 if snapshot.rows.count == 0
                    row: RecordRow& = &snapshot.rows[0]
                    body: view[u8] = row.encoded[:]
                    try validate_record(body)
                    change: RecordChange = RecordChange{name: name, reference: reference, encoded: body, remove: row.position}
                    raise RootError.Conflict if transaction == snapshot.receipt.transaction
                    catch change_record(path, snapshot.receipt, transaction, change, budget, payload_bytes):
                        _:
                            body.len.u64() + reference.len.u64()
                        error failure:
                            raise failure if failure != RootError.Conflict
                            current: PageReceipt = try inspect(path, budget)
                            0.u64() if current.store == snapshot.receipt.store and current.generation > snapshot.receipt.generation else raise failure

    private:
        effect AppendSource:
            def encode(index: usize, limit: usize) -> dstr error[RootError]

        handler static OwnedRecords(values: darray[RecordValue]&) for AppendSource:
            def encode(index: usize, limit: usize) -> dstr error[RootError]:
                try RecordCodec::encode(&values[index], limit)

        handler static BorrowedRecords(values: darray[RecordInput]&) for AppendSource:
            def encode(index: usize, limit: usize) -> dstr error[RootError]:
                try RecordCodec::encode_input(&values[index], limit)

        # Validate the transaction span once. Encode and publish one record
        # at a time so later errors leave the same durable prefix.
        def append_batch(path: cstr, name: view[u8], transaction: u64, count: usize, budget: usize, payload_bytes: usize) -> darray[RecordAppend] error[RootError] can[AppendSource, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if transaction == 0 or count.u64() > 0xffffffffffffffff - transaction
            [try append_encoded_record(path, name, transaction + index.u64(), (try AppendSource.encode(index, payload_bytes))[:], budget, payload_bytes) for index in 0..<count]

        def append_encoded_record(path: cstr, name: view[u8], transaction: u64, encoded: view[u8], budget: usize, payload_bytes: usize) -> RecordAppend error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            position, reference =
                digest: darray[u8] = try record_reference(encoded)
                change: RecordChange = RecordChange{name: name, reference: digest[0:digest.count], encoded: encoded, remove: 0}
                (try admit_record(path, transaction, change, budget, payload_bytes), digest)
            RecordAppend{position: position, reference: reference}

    public:
        def append_record(path: cstr, name: view[u8], transaction: u64, value: RecordValue&, budget: usize, payload_bytes: usize) -> RecordAppend error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if transaction == 0
            encoded = try RecordCodec::encode(value, payload_bytes)
            try append_encoded_record(path, name, transaction, encoded[:], budget, payload_bytes)

        def append_records(path: cstr, name: view[u8], transaction: u64, values: darray[RecordValue]&, budget: usize, payload_bytes: usize) -> darray[RecordAppend] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can AppendSource with OwnedRecords(values):
                return try append_batch(path, name, transaction, values.count, budget, payload_bytes)

        def append_inputs(path: cstr, name: view[u8], transaction: u64, values: darray[RecordInput]&, budget: usize, payload_bytes: usize) -> darray[RecordAppend] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can AppendSource with BorrowedRecords(values):
                return try append_batch(path, name, transaction, values.count, budget, payload_bytes)

        def bind_records(values: darray[RecordValue]&, payload_bytes: usize) -> EncodedRecords error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.Exhausted if values.count > 0x7fffffffffffffff / 71
            ends, references, payload =
                for value in values[:] |ends: mutable darray[u64] = [], references: mutable darray[u8] = [], payload: mutable darray[u8] = []| -> (ends, references, payload):
                    _ =
                        encoded: darray[u8] = try RecordCodec::encode(&value, payload_bytes)
                        raise RootError.Exhausted if encoded.count > 0x7fffffffffffffff - payload.count
                        digest: darray[u8] = try record_reference(encoded[:])
                        references.extend(digest[:])
                        payload.extend(encoded[:])
                    ends <- ends.push(payload.count.u64())
            EncodedRecords{ends: ends, references: references, payload: payload}

        # Validate the entire framing before the first publication. Contents
        # and dependencies are checked at the individual admission boundary.
        def append_bound_records(path: cstr, name: view[u8], transaction: u64, ends: view[u64], references: view[u8], payload: view[u8], budget: usize, payload_bytes: usize) -> darray[u64] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if transaction == 0 or ends.len.u64() > 0xffffffffffffffff - transaction
            raise RootError.Corrupt if references.len % 71 != 0 or references.len / 71 != ends.len
            final: u64 =
                for boundary in ends |previous: mutable u64 = 0| -> previous:
                    raise RootError.Corrupt if boundary <= previous or boundary > payload.len.u64()
                    raise RootError.Exhausted if boundary - previous > payload_bytes.u64()
                    previous <- boundary
            raise RootError.Corrupt if final != payload.len.u64()
            for index, boundary in ends.enumerate() |start: mutable usize = 0, positions: mutable darray[u64] = []| -> positions:
                positions <-
                    body: view[u8] = payload[start:boundary.usize()]
                    reference: view[u8] = references[71 * index:71 * index + 71]
                    try verify_identity(body, reference)
                    try validate_record(body)
                    change: RecordChange = RecordChange{name: name, reference: reference, encoded: body, remove: 0}
                    positions.push(try admit_record(path, transaction + index.u64(), change, budget, payload_bytes))
                start <- boundary.usize()

        # Preserve the publication and failure boundary of every individual
        # remove and append. A short result identifies the first absent key.
        def replace_records(path: cstr, name: view[u8], transaction: u64, requests: darray[RecordReplacement]&, budget: usize, payload_bytes: usize) -> darray[RecordReplacementResult] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if transaction == 0 or requests.count.u64() > (0xffffffffffffffff - transaction) / 2
            for index, request in requests[:].enumerate() |results: mutable darray[RecordReplacementResult] = []| -> results:
                results <-
                    sequence: u64 = transaction + 2 * index.u64()
                    released: u64 = try remove_record(path, name, request.previous[:], sequence, budget, payload_bytes)
                    return results if released == 0
                    added: RecordAppend = try append_record(path, name, sequence + 1, &request.value, budget, payload_bytes)
                    results.push(RecordReplacementResult{released: released, position: added.position, reference: added.reference})

        def change_record(path: cstr, expected: PageReceipt, transaction: u64, change: RecordChange, budget: usize, payload_bytes: usize) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if transaction == 0 or transaction == expected.transaction
            frame, _ = try record_frame(path, expected, change, budget, payload_bytes)
            return expected if frame.edits.count == 0
            try commit_record(path, &frame, transaction, change, budget)
