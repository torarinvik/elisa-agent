include "std:elisacore_parse_float.elisa"
include "std:elisacore_fmt_float.elisa"

# Numeric tokens preserve integer precision and the precise spelling of
# floating-point values, including signed zero, across host interfaces.
struct RecordValue:
    type_id: darray[u8]
    payload: darray[u8]
    producer: darray[u8]
    observed_at: darray[u8]
    parents: darray[darray[u8]]
    confidence: darray[u8]
    supersedes: darray[u8]

# A run covers consecutive payloads with exactly the same verified metadata.
struct RecordMetadataRun:
    length: mutable usize
    type_id: darray[u8]
    producer: darray[u8]
    observed_at: darray[u8]
    parents: darray[darray[u8]]
    confidence: darray[u8]
    supersedes: darray[u8]

# Batch ingestion borrows UTF-8 and payload bytes for the duration of the call.
struct RecordInput:
    type_id: sview
    payload: view[u8]
    producer: sview
    observed_at: sview
    parents: darray[darray[u8]]
    confidence: sview
    supersedes: view[u8]

# A skipped row advances the cursor without copying a reference or payload.
struct ReplayPayload:
    position: u64
    matched: bool
    reference: darray[u8]
    payload: darray[u8]

module RecordCodec:
    private:
        # Preserve integers exactly. Only 309-digit magnitudes can straddle
        # the finite binary64 boundary. The optional sign adds one byte.
        def canonical_number(text: sview, confidence: bool) -> bool can[Abort.Panic, Memory.Allocate]:
            return true if text == "true" or text == "false" or text == "0" or text == "1"
            return confidence if text == "null"
            integer: bool =
                start: i64 = 1 if text[0].u8() == '-' else 0
                return false if start == text.len
                if any index in start..<text.len where text[index].u8() < '0' or text[index].u8() > '9':
                    false
                else:
                    return false if confidence or text[start].u8() == '0' or text.len - start > 309
                    return true if text.len - start < 309
                    true
            parsed: F64Parse = f64_parse(text)
            return false if not parsed.ok or ((f64_to_bits(parsed.value) >> 52) & 2047) == 2047
            if integer:
                true
            else:
                return false if confidence and (parsed.value < 0.0 or parsed.value > 1.0)
                matches_decimal(text, parsed.value)

        def matches_decimal(text: sview, value: f64) -> bool can[Abort.Panic, Memory.Allocate]:
            spelling: darray[u8] = decimal(value)
            spelling.as_sview() == text

    public:
        # Record references hash the shortest decimal spelling, including
        # signed zero and scientific notation outside exponents -4..15.
        def decimal(value: f64) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            spelling: darray[u8] =
                output: mutable darray[u8] = []
                scientific: bool =
                    magnitude: f64 = -value if value < 0.0 else value
                    magnitude >= 1e16 or (magnitude != 0.0 and magnitude < 0.0001)
                if scientific:
                    f64_push_shortest_g(&output, value)
                    output
                else:
                    f64_push_shortest_json(&output, value)
                    output
            spelling

    private:

        def check_number(body: view[u8], span: RecordSpan, confidence: bool) -> void error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.Corrupt if:
                span.start >= span.end or span.end > body.len
                span.end - span.start > 310
            token: sview = body[span.start:span.end].sview()
            raise RootError.Corrupt if:
                any byte in token where byte == 0
                not canonical_number(token, confidence)

        def append_text(data: mutable dstr, text: sview, budget: usize) -> dstr error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.Exhausted if data.count > budget or text.len.usize() > budget - data.count
            data <- data.extend(text)
            data

        def quoted_reference(data: mutable dstr, reference: view[u8], budget: usize) -> dstr error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.MissingParent if not valid_reference(reference)
            raise RootError.Exhausted if data.count > budget or budget - data.count < 73
            data <- data.push(34)
            data.extend(reference)
            data <- data.push(34)
            data

        def escaped(data: mutable dstr, text: view[u8], budget: usize) -> dstr error[RootError] can[Abort.Panic, Memory.Allocate]:
            for byte in text |data| -> data:
                data <-
                    code: u8 = escape(byte)
                    raise RootError.Exhausted if data.count >= budget
                    if code != 0:
                        raise RootError.Exhausted if budget - data.count < 2
                        data.push(92).push(code)
                    elif byte < 32:
                        raise RootError.Exhausted if budget - data.count < 6
                        data.push(92).push(117).push(48).push(48).push(hex_digit(byte >> 4)).push(hex_digit(byte & 15))
                    else:
                        data.push(byte)

        def hex_byte(byte: u8) -> bool:
            (byte >= '0' and byte <= '9') or (byte >= 'a' and byte <= 'f')

        def lowercase_hex(text: view[u8]) -> bool can[Abort.Panic]:
            (invalid | (0 if hex_byte(byte) else 1) for byte in text with invalid: u8 = 0) == 0

    public:
        def valid_reference(reference: view[u8]) -> bool can[Abort.Panic]:
            return false if reference.len != 71
            prefix: u8[7] = [115, 104, 97, 50, 53, 54, 58]
            not (any index in 0..<7 where reference[index] != prefix[index]) and lowercase_hex(reference[7:71])

        # The letter that stands behind a backslash for a byte in JSON, or nought where there is none.
        def escape(byte: u8) -> u8:
            when byte:
                8 -> 98
                9 -> 116
                10 -> 110
                12 -> 102
                13 -> 114
                34 | 92 -> byte
                _ -> 0

        def hex_digit(nibble: u8) -> u8:
            requires nibble < 16
            nibble + 48 if nibble < 10 else nibble + 87

        # Two lowercase digits a byte.
        def hexadecimal(bytes: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            [hex_digit(bytes[place / 2] >> 4 if place % 2 == 0 else bytes[place / 2] & 15) for place in 0..<(2 * bytes.len)]

        # The bytes that `hexadecimal` writes so, or nothing for any other text.
        def from_hexadecimal(text: view[u8]) -> darray[u8]? can[Abort.Panic, Memory.Allocate]:
            return null if text.len % 2 != 0 or not lowercase_hex(text)
            [pair(text[2 * place], text[2 * place + 1]) for place in 0..<(text.len / 2)]

        def encode(value: RecordValue&, budget: usize) -> dstr error[RootError] can[Abort.Panic, Memory.Allocate]:
            try encode_fields(value.type_id.as_sview(), value.payload[:], value.producer.as_sview(), value.observed_at.as_sview(), &value.parents, value.confidence.as_sview(), value.supersedes[:], budget)

        def encode_input(value: RecordInput&, budget: usize) -> dstr error[RootError] can[Abort.Panic, Memory.Allocate]:
            try encode_fields(value.type_id, value.payload, value.producer, value.observed_at, &value.parents, value.confidence, value.supersedes, budget)

    private:
        def encode_fields(type_id: sview, payload: view[u8], producer: sview, observed_at: sview, parents: darray[darray[u8]]&, confidence: sview, supersedes: view[u8], budget: usize) -> dstr error[RootError] can[Abort.Panic, Memory.Allocate]:
            encoded: mutable dstr =
                prefix: dstr =
                    header: dstr =
                        numbers: dstr =
                            data: mutable dstr = ""
                            data <- try append_text(data, "{\"confidence\":", budget)
                            data <- try append_text(data, confidence, budget)
                            data <- try append_text(data, ",\"observed_at\":", budget)
                            data <- try append_text(data, observed_at, budget)
                            try append_text(data, ",\"parents\":[", budget)
                        for index, parent in parents[0:parents.count].enumerate() |data: mutable dstr = numbers| -> data:
                            if index > 0:
                                data <- try append_text(data, ",", budget)
                            data <- try quoted_reference(data, parent[:], budget)
                    try append_text(header, "],\"payload\":\"", budget)
                raise RootError.Exhausted if payload.len > (budget - prefix.count) / 2
                for byte in payload |data: mutable dstr = prefix| -> data:
                    data <- data.push(hex_digit(byte >> 4)).push(hex_digit(byte & 15))
            encoded <- try append_text(encoded, "\",\"producer\":\"", budget)
            encoded <- try escaped(encoded, producer, budget)
            encoded <- try append_text(encoded, "\",\"supersedes\":", budget)
            encoded <-
                if supersedes.len == 0:
                    try append_text(encoded, "null", budget)
                else:
                    try quoted_reference(encoded, supersedes, budget)
            encoded <- try append_text(encoded, ",\"type\":\"", budget)
            encoded <- try append_text(encoded, type_id, budget)
            try append_text(encoded, "\"}", budget)

        # For validated ASCII hex, the low four bits encode 0..9 or
        # 1..6 for a..f. Shift the latter range to 10..15.
        def nibble(byte: u8) -> u8:
            (byte & 15) + (9 if byte >= 'a' else 0)

        def pair(high: u8, low: u8) -> u8:
            (nibble(high) << 4) | nibble(low)

        def unescaped(text: view[u8], first_escape: usize) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            requires first_escape < text.len
            # Each escape consumes more bytes than it produces.
            result: mutable darray[u8] = []
            result <- result.reserve(text.len)
            result <- result.extend(text[:first_escape])
            while index < text.len |index: mutable usize = first_escape, result| -> result:
                byte, width =
                    if text[index] != 92:
                        (text[index], 1.usize())
                    else:
                        raise RootError.Corrupt if text.len - index < 2
                        if text[index + 1] == 117:
                            raise RootError.Corrupt if:
                                text.len - index < 6 or text[index + 2] != 48 or text[index + 3] != 48
                                not hex_byte(text[index + 4]) or not hex_byte(text[index + 5])
                            control: u8 = pair(text[index + 4], text[index + 5])
                            raise RootError.Corrupt if control >= 32 or escape(control) != 0
                            (control, 6.usize())
                        else:
                            short: u8 =
                                when text[index + 1]:
                                    98 -> 8
                                    116 -> 9
                                    110 -> 10
                                    102 -> 12
                                    114 -> 13
                                    34 | 92 -> text[index + 1]
                                    _ -> raise RootError.Corrupt
                            (short, 2.usize())
                result <- result.push(byte)
                index += width

        # Each quoted reference occupies 73 bytes plus the separating comma.
        def parent_count(bytes: view[u8]) -> usize:
            0 if bytes.len == 0 else bytes.len / 74 + 1

        def check_parents(bytes: view[u8], supersedes: view[u8]) -> void error[RootError] can[Abort.Panic]:
            raise RootError.Corrupt if bytes.len != 0 and bytes.len % 74 != 73
            found: bool =
                for index in 0..<parent_count(bytes) |matched: mutable bool = supersedes.len == 0| -> matched:
                    parent: view[u8] =
                        start: usize = index * 74
                        raise RootError.Corrupt if bytes[start] != 34 or bytes[start + 72] != 34 or (index > 0 and bytes[start - 1] != 44)
                        bytes[start + 1:start + 72]
                    raise RootError.Corrupt if not valid_reference(parent)
                    matched <- matched or parent.sview() == supersedes.sview()
            raise RootError.Corrupt if not found

        def decode_payload(text: view[u8]) -> darray[u8] can[Abort.Panic, Memory.Allocate]:
            [pair(text[index * 2], text[index * 2 + 1]) for index in 0..<(text.len / 2)]

        def owned_parents(references: view[u8]) -> darray[darray[u8]] can[Abort.Panic, Memory.Allocate]:
            [darray[u8](references[index * 74 + 1:index * 74 + 72]) for index in 0..<parent_count(references)]

        def same_metadata(run: RecordMetadataRun&, body: view[u8], fields: RecordFields, producer: view[u8], references: view[u8], supersedes: view[u8]) -> bool can[Abort.Panic]:
            return false if:
                run.type_id[:].sview() != body[fields.type_start:body.len - 2].sview()
                run.producer[:].sview() != producer.sview()
                run.observed_at[:].sview() != body[fields.observed.start:fields.observed.end].sview()
                run.confidence[:].sview() != body[fields.confidence.start:fields.confidence.end].sview()
                run.supersedes[:].sview() != supersedes.sview() or run.parents.count != parent_count(references)
            all index in 0..<run.parents.count where run.parents[index][:].sview() == references[index * 74 + 1:index * 74 + 72].sview()

        def append_run[@owner](runs: mutable darray[RecordMetadataRun]& @owner, body: view[u8], fields: RecordFields, producer: view[u8], references: view[u8], supersedes: view[u8]) -> void can[Abort.Panic, Memory.Allocate]:
            runs.push(RecordMetadataRun{
                length: 1,
                type_id: darray[u8](body[fields.type_start:body.len - 2]),
                producer: darray[u8](producer),
                observed_at: darray[u8](body[fields.observed.start:fields.observed.end]),
                parents: owned_parents(references),
                confidence: darray[u8](body[fields.confidence.start:fields.confidence.end]),
                supersedes: darray[u8](supersedes)
            })

    public:
        effect Projection[Value]:
            def project(body: view[u8], fields: RecordFields, text: view[u8], producer: view[u8], references: view[u8], supersedes: view[u8]) -> Value error[RootError]

        handler static FullRecord() for Projection[RecordValue]:
            def project(body: view[u8], fields: RecordFields, text: view[u8], producer: view[u8], references: view[u8], supersedes: view[u8]) -> RecordValue error[RootError]:
                RecordValue{
                    type_id: darray[u8](body[fields.type_start:body.len - 2]),
                    payload: decode_payload(text),
                    producer: darray[u8](producer),
                    observed_at: darray[u8](body[fields.observed.start:fields.observed.end]),
                    parents: owned_parents(references),
                    confidence: darray[u8](body[fields.confidence.start:fields.confidence.end]),
                    supersedes: darray[u8](supersedes)
                }

        # Compare verified fields in place. Only the first item of each run
        # needs owned metadata, even when its producer required unescaping.
        handler static GroupedPayloads(runs: mutable darray[RecordMetadataRun]&) for Projection[darray[u8]]:
            def project(body: view[u8], fields: RecordFields, text: view[u8], producer: view[u8], references: view[u8], supersedes: view[u8]) -> darray[u8] error[RootError]:
                _ = |runs|
                    count = runs.count
                    if count > 0 and same_metadata(&runs[count - 1], body, fields, producer, references, supersedes):
                        runs[count - 1].length <- runs[count - 1].length + 1
                    else:
                        append_run(runs, body, fields, producer, references, supersedes)
                decode_payload(text)

        handler static SelectedPayload(position: u64, reference: view[u8], type_id: sview, source: sview) for Projection[ReplayPayload]:
            def project(body: view[u8], fields: RecordFields, text: view[u8], producer: view[u8], references: view[u8], supersedes: view[u8]) -> ReplayPayload error[RootError]:
                if body[fields.type_start:body.len - 2].sview() == type_id and producer.sview() == source:
                    ReplayPayload{position: position, matched: true, reference: darray[u8](reference), payload: decode_payload(text)}
                else:
                    ReplayPayload{position: position, matched: false, reference: [], payload: []}

        handler static PayloadOnly() for Projection[darray[u8]]:
            def project(body: view[u8], fields: RecordFields, text: view[u8], producer: view[u8], references: view[u8], supersedes: view[u8]) -> darray[u8] error[RootError]:
                decode_payload(text)

        handler static PayloadSpan(first: usize, stop: usize) for Projection[darray[u8]]:
            def project(body: view[u8], fields: RecordFields, text: view[u8], producer: view[u8], references: view[u8], supersedes: view[u8]) -> darray[u8] error[RootError]:
                # Clip before converting byte positions to hex offsets.
                end: usize =
                    limit: usize = text.len / 2
                    return [] if first >= limit or first >= stop
                    stop if stop < limit else limit
                decode_payload(text[first * 2:end * 2])

        handler static ValidateOnly() for Projection[void]:
            def project(body: view[u8], fields: RecordFields, text: view[u8], producer: view[u8], references: view[u8], supersedes: view[u8]) -> void error[RootError]:
                return

        def validate(body: view[u8]) -> void error[RootError] can[Abort.Panic, Memory.Allocate]:
            can Projection[void] with ValidateOnly():
                try projected[void](body) can[Abort.Panic, Memory.Allocate]

        def decode(body: view[u8]) -> RecordValue error[RootError] can[Abort.Panic, Memory.Allocate]:
            can Projection[RecordValue] with FullRecord():
                return try projected[RecordValue](body) can[Abort.Panic, Memory.Allocate]

        def projected[Value](body: view[u8]) -> Value error[RootError] can[Projection[Value], Abort.Panic, Memory.Allocate]:
            fields: RecordFields = try RecordLayout::read(body)
            try check_number(body, fields.confidence, true)
            try check_number(body, fields.observed, false)
            text: view[u8] = body[fields.payload.start:fields.payload.end]
            raise RootError.Corrupt if text.len % 2 != 0 or not lowercase_hex(text)
            supersedes: view[u8] = body[:0] if fields.supersedes == 0 else body[fields.supersedes:fields.supersedes + 71]
            raise RootError.Corrupt if supersedes.len != 0 and not valid_reference(supersedes)
            producer: view[u8] = body[fields.producer.start:fields.producer.end]
            raise RootError.Corrupt if producer.len == 0
            references: view[u8] = body[fields.parents:fields.parents_end]
            try check_parents(references, supersedes)
            first_escape: usize = fields.producer.plain
            if first_escape < producer.len:
                decoded = try unescaped(producer, first_escape)
                try Projection[Value].project(body, fields, text, decoded[:], references, supersedes)
            else:
                try Projection[Value].project(body, fields, text, producer, references, supersedes)
