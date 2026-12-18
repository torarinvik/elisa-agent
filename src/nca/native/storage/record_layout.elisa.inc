include "std:utf8.elisa"
include "../abi/manifest.elisa"

struct RecordSpan:
    start: usize
    end: usize

# Offsets into a canonical record. A zero supersession offset means null.
struct RecordFields:
    confidence: RecordSpan
    observed: RecordSpan
    payload: RecordSpan
    producer: (start: usize, end: usize, plain: usize)
    parents: usize
    parents_end: usize
    supersedes: usize
    type_start: usize

module RecordLayout:
    private:
        def after(body: view[u8], offset: usize, marker: sview) -> usize error[RootError] can[Abort.Panic]:
            raise RootError.Corrupt if offset > body.len or marker.len.usize() > body.len - offset
            for index, byte in marker.enumerate():
                raise RootError.Corrupt if byte != body[offset + index.usize()]
            offset + marker.len.usize()

        def delimiter(body: view[u8], start: usize, expected: u8) -> usize error[RootError] can[Abort.Panic]:
            position: usize =
                while offset < body.len and body[offset] != expected |offset: mutable usize = start| -> offset:
                    offset += 1
            position if position < body.len else raise RootError.Corrupt

        # Only the producer may contain escaped quotes and arbitrary UTF-8.
        def producer_span(body: view[u8], start: usize) -> (start: usize, end: usize, plain: usize) error[RootError] can[Abort.Panic]:
            # Capture the plain prefix while locating the closing quote.
            end, first_escape =
                while offset < body.len |offset: mutable usize = start, first: mutable usize = body.len| -> (offset, first):
                    break if body[offset] == 34
                    raise RootError.Corrupt if body[offset] < 32
                    if body[offset] == 92:
                        raise RootError.Corrupt if body.len - offset < 2
                        first <- offset if first == body.len else first
                        offset += 2
                    else:
                        offset += 1
            raise RootError.Corrupt if end == start or end == body.len
            (start: start, end: end, plain: (first_escape if first_escape < end else end) - start)

    public:
        def read(body: view[u8]) -> RecordFields error[RootError] can[Abort.Panic]:
            confidence: RecordSpan =
                first: usize = try after(body, 0, "{\"confidence\":")
                RecordSpan{start: first, end: try delimiter(body, first, 44)}
            observed: RecordSpan =
                first: usize = try after(body, confidence.end, ",\"observed_at\":")
                RecordSpan{start: first, end: try delimiter(body, first, 44)}
            parents: usize = try after(body, observed.end, ",\"parents\":[")
            end: usize = try delimiter(body, parents, 93)
            payload: RecordSpan =
                first: usize = try after(body, end, "],\"payload\":\"")
                RecordSpan{start: first, end: try delimiter(body, first, 34)}
            producer: (start: usize, end: usize, plain: usize) =
                first: usize = try after(body, payload.end, "\",\"producer\":\"")
                try producer_span(body, first)
            supersedes, type_start =
                value: usize = try after(body, producer.end, "\",\"supersedes\":")
                if value < body.len and body[value] == 34:
                    raise RootError.MissingParent if body.len - value < 73
                    (value + 1, try after(body, value + 72, "\",\"type\":\""))
                else:
                    (0.usize(), try after(body, value, "null,\"type\":\""))
            raise RootError.Corrupt if body.len - type_start < 3 or body[body.len - 2] != 34 or body[body.len - 1] != 125
            raise RootError.Corrupt if not Utf8::valid(body[producer.start:producer.end])
            raise RootError.Corrupt if any byte in body[type_start:body.len - 2] where byte == 0
            raise RootError.Corrupt if not Manifests::canonical_type(body[type_start:body.len - 2].sview())
            RecordFields{confidence: confidence, observed: observed, payload: payload, producer: producer, parents: parents, parents_end: end, supersedes: supersedes, type_start: type_start}
