include "std:sha256.elisa"

extend IndexedPages:
    public:
        def record_reference(encoded: view[u8]) -> darray[u8] error[RootError] can[Abort.Panic, Memory.Allocate]:
            owned: mutable darray[u8] = []
            owned <- owned.extend((try reference_bytes(encoded))[:])
            owned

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
        # Only callers returning an owned reference need a dynamic buffer.
        def reference_bytes(encoded: view[u8]) -> u8[71] error[RootError] can[Abort.Panic]:
            raise RootError.Exhausted if encoded.len.u64() > 0x1fffffffffffffff
            header: u8[71] =
                prefix: sview = "sha256:"
                for position, code in prefix.enumerate() |bytes: mutable u8[71] = []| -> bytes:
                    bytes[position] <- code
            digest: u8[32] = Sha256::digest(encoded)
            for index, byte in digest[:].enumerate() |reference: mutable u8[71] = header| -> reference:
                reference[7 + 2 * index] <- RecordCodec::hex_digit(byte >> 4)
                reference[8 + 2 * index] <- RecordCodec::hex_digit(byte & 15)

        effect EvidenceSource:
            def framed_size() -> usize error[RootError]
            def append_key(message: mutable dstr, index: usize) -> dstr

        handler static PackedEvidence(references: view[u8]) for EvidenceSource:
            def framed_size() -> usize error[RootError]:
                (references.len / 71) * 75

            def append_key(message: mutable dstr, index: usize) -> dstr:
                message <- reference_header(message)
                message <- message.extend(references[71 * index:71 * index + 71])
                message

        handler static TextEvidence(references: darray[sview]&) for EvidenceSource:
            def framed_size() -> usize error[RootError]:
                for key in references |size: usize = 0| -> size:
                    header: usize = 2 + f64_fmt_digit_count(key.len.u64())
                    raise RootError.Exhausted if header > 0x1fffffffffffffff - size or key.len > 0x1fffffffffffffff - size - header
                    size += header + key.len

            def append_key(message: mutable dstr, index: usize) -> dstr:
                message <-
                    if references[index].len == 71:
                        reference_header(message)
                    else:
                        frame_header(message, 's', references[index].len)
                message <- message.extend(references[index])
                message

        def reference_header(message: mutable dstr) -> dstr can[Memory.Allocate, Abort.Panic]:
            message += "s71:"
            message

        def frame_header(message: mutable dstr, tag: u8, length: usize) -> dstr can[Memory.Allocate, Abort.Panic]:
            message <- message.push(tag)
            message <- f64_fmt_push_digit_run(&message, length.u64(), f64_fmt_digit_count(length.u64()), 0)
            message <- message.push(':')
            message

        # value_digest frames each UTF-8 string by its byte length. Outcomes
        # constrain the evidence but do not contribute to the benchmark identity.
        def check_evidence(outcomes: view[u8], expected: view[u8]) -> bool error[RootError] can[EvidenceSource, Abort.Panic, Memory.Allocate]:
            return false if outcomes.len == 0 or expected.len != 71
            return false if any bit in outcomes where bit != '0' and bit != '1'
            actual: u8[71] =
                encoded: dstr =
                    header: mutable dstr = ""
                    header <- |header|
                        size = try EvidenceSource.framed_size()
                        prefix = 2 + f64_fmt_digit_count(outcomes.len.u64())
                        raise RootError.Exhausted if size > 0x1fffffffffffffff - prefix
                        header.reserve(size + prefix)
                    header <- frame_header(header, 'l', outcomes.len)
                    for index, _ in outcomes.enumerate() |message: mutable dstr = header| -> message:
                        message <- EvidenceSource.append_key(message, index)
                try reference_bytes(encoded[:])
            same_bytes(actual[:], expected)

        def verify_identity(encoded: view[u8], reference: view[u8]) -> void error[RootError] can[Abort.Panic]:
            actual: u8[71] = try reference_bytes(encoded)
            raise RootError.DigestMismatch if not same_bytes(actual[:], reference)
