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

module RecordCodec:
    private:
        # Preserve integers exactly. Only 309-digit magnitudes can straddle
        # the finite binary64 boundary. The optional sign adds one byte.
        def canonical_number(text: sview, confidence: bool) -> bool can[Abort.Panic, Memory.Allocate]:
            return true if text == "true" or text == "false" or text == "0" or text == "1"
            return confidence if text == "null"
            value: f64 =
                integer: bool =
                    start: i64 = 1 if text[0].u8() == '-' else 0
                    return false if start == text.len
                    digits: bool =
                        for index in start..<text.len |valid: bool = true| -> valid:
                            byte: u8 = text[index].u8()
                            valid <- valid and byte >= '0' and byte <= '9'
                    if digits:
                        return false if confidence or text[start].u8() == '0' or text.len - start > 309
                        return true if text.len - start < 309
                        true
                    else:
                        false
                parsed: F64Parse = f64_parse(text)
                return false if not parsed.ok or ((f64_to_bits(parsed.value) >> 52) & 2047) == 2047
                return true if integer
                parsed.value
            return false if confidence and (value < 0.0 or value > 1.0)
            matches_decimal(text, value)

        def matches_decimal(text: sview, value: f64) -> bool can[Abort.Panic, Memory.Allocate]:
            # Record references hash the shortest decimal spelling, including
            # signed zero and scientific notation outside exponents -4..15.
            spelling: darray[u8] =
                output: mutable darray[u8] = []
                _ =
                    magnitude: f64 = -value if value < 0.0 else value
                    if magnitude >= 1e16 or (magnitude != 0.0 and magnitude < 0.0001):
                        f64_push_shortest_g(&output, value)
                    else:
                        f64_push_shortest_json(&output, value)
                output
            return false if spelling.count != text.len.usize()
            for index, byte in text.enumerate() |same: bool = true| -> same:
                same <- same and spelling[index.usize()] == byte.u8()

        def check_number(body: view[u8], span: RecordSpan, confidence: bool) -> void error[RootError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            raise RootError.Corrupt if span.start >= span.end or span.end > body.len
            raise RootError.Corrupt if span.end - span.start > 310
            # A cstr-backed view may stop at NUL before the record delimiter.
            for byte in body[span.start:span.end]:
                raise RootError.Corrupt if byte == 0
            token: sview = sview((&body[span.start]).cast[cstr], 0, (span.end - span.start).i64())
            raise RootError.Corrupt if not canonical_number(token, confidence)

        def literal(data: mutable darray[u8], text: sview, budget: usize) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.Exhausted if data.count > budget or text.len.usize() > budget - data.count
            for byte in text |data| -> data:
                data.push(byte)

        def raw(data: mutable darray[u8], bytes: darray[u8]&, budget: usize) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.Exhausted if data.count > budget or bytes.count > budget - data.count
            data.extend(bytes[0:bytes.count])
            data

        def quoted_reference(data: mutable darray[u8], reference: darray[u8]&, budget: usize) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.MissingParent if not valid_reference(reference[0:reference.count])
            raise RootError.Exhausted if data.count > budget or budget - data.count < 73
            data <- data.push(34)
            data.extend(reference[0:reference.count])
            data <- data.push(34)
            data

        def escape(byte: u8) -> u8:
            when byte:
                8 -> 98
                9 -> 116
                10 -> 110
                12 -> 102
                13 -> 114
                34 | 92 -> byte
                _ -> 0

        def escaped(data: mutable darray[u8], text: darray[u8]&, budget: usize) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            for byte in text[0:text.count] |data| -> data:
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

    public:
        def valid_reference(reference: view[u8]) -> bool can[Abort.Panic]:
            return false if reference.len != 71
            prefix: u8[7] = [115, 104, 97, 50, 53, 54, 58]
            not (any index in 0..<7 where reference[index] != prefix[index]) and not (any byte in reference[7:71] where not ((byte >= 48 and byte <= 57) or (byte >= 97 and byte <= 102)))

        def hex_digit(nibble: u8) -> u8:
            requires nibble < 16
            nibble + 48 if nibble < 10 else nibble + 87

        def encode(value: RecordValue&, budget: usize) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            encoded: mutable darray[u8] =
                prefix: darray[u8] =
                    header: darray[u8] =
                        numbers: darray[u8] =
                            data: mutable darray[u8] = try literal([], "{\"confidence\":", budget)
                            data <- try raw(data, &value.confidence, budget)
                            data <- try literal(data, ",\"observed_at\":", budget)
                            data <- try raw(data, &value.observed_at, budget)
                            try literal(data, ",\"parents\":[", budget)
                        for index, parent in value.parents[0:value.parents.count].enumerate() |data: mutable darray[u8] = numbers| -> data:
                            if index > 0:
                                data <- try literal(data, ",", budget)
                            data <- try quoted_reference(data, &parent, budget)
                    try literal(header, "],\"payload\":\"", budget)
                raise RootError.Exhausted if value.payload.count > (budget - prefix.count) / 2
                for byte in value.payload[0:value.payload.count] |data: mutable darray[u8] = prefix| -> data:
                    data <- data.push(hex_digit(byte >> 4)).push(hex_digit(byte & 15))
            encoded <- try literal(encoded, "\",\"producer\":\"", budget)
            encoded <- try escaped(encoded, &value.producer, budget)
            encoded <- try literal(encoded, "\",\"supersedes\":", budget)
            encoded <-
                if value.supersedes.count == 0:
                    try literal(encoded, "null", budget)
                else:
                    try quoted_reference(encoded, &value.supersedes, budget)
            encoded <- try literal(encoded, ",\"type\":\"", budget)
            encoded <- try raw(encoded, &value.type_id, budget)
            try literal(encoded, "\"}", budget)

    private:
        def nibble(byte: u8) -> u8 error[RootError]:
            return byte - 48 if byte >= 48 and byte <= 57
            byte - 87 if byte >= 97 and byte <= 102 else raise RootError.Corrupt

        def pair(high: u8, low: u8) -> u8 error[RootError]:
            ((try nibble(high)) << 4) | (try nibble(low))

        def unescaped(text: view[u8]) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            while index < text.len |index: mutable usize = 0, result: mutable darray[u8] = []| -> result:
                byte, width =
                    if text[index] != 92:
                        (text[index], 1.usize())
                    else:
                        raise RootError.Corrupt if text.len - index < 2
                        if text[index + 1] == 117:
                            raise RootError.Corrupt if text.len - index < 6 or text[index + 2] != 48 or text[index + 3] != 48
                            control: u8 = try pair(text[index + 4], text[index + 5])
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

        def reference(bytes: view[u8]) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            raise RootError.Corrupt if not valid_reference(bytes)
            [byte for byte in bytes]

        def parents(bytes: view[u8]) -> darray[darray[u8]] error[RootError] can[Abort.Panic, Memory.Allocate]:
            return [] if bytes.len == 0
            raise RootError.Corrupt if bytes.len % 74 != 73
            for index in 0..<(bytes.len / 74 + 1) |result: mutable darray[darray[u8]] = []| -> result:
                result <-
                    start: usize = index * 74
                    raise RootError.Corrupt if bytes[start] != 34 or bytes[start + 72] != 34 or (index > 0 and bytes[start - 1] != 44)
                    result.push(try reference(bytes[start + 1:start + 72]))

    public:
        def decode(body: view[u8]) -> RecordValue error[RootError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            fields: RecordFields = try RecordLayout::read(body)
            try check_number(body, fields.confidence, true)
            try check_number(body, fields.observed, false)
            payload: darray[u8] =
                text: view[u8] = body[fields.payload.start:fields.payload.end]
                raise RootError.Corrupt if text.len % 2 != 0
                [try pair(text[index * 2], text[index * 2 + 1]) for index in 0..<(text.len / 2)]
            supersedes: darray[u8] = [] if fields.supersedes == 0 else try reference(body[fields.supersedes:fields.supersedes + 71])
            RecordValue{
                type_id: [byte for byte in body[fields.type_start:body.len - 2]],
                payload: payload,
                producer: try unescaped(body[fields.producer.start:fields.producer.end]),
                observed_at: [byte for byte in body[fields.observed.start:fields.observed.end]],
                parents: try parents(body[fields.parents:fields.parents_end]),
                confidence: [byte for byte in body[fields.confidence.start:fields.confidence.end]],
                supersedes: supersedes
            }
