include "std:elisacore_json.elisa"

struct HistoryEvent:
    position: u64
    reference: darray[u8]
    value: darray[u8]
    needs_decode: bool

struct HistoryRefresh:
    events: darray[HistoryEvent]
    retained: bool

extend RecordCodec:
    private:
        # The compatibility reader accepts additional JSON encodings and
        # reports malformed entries only when the cursor reaches them.
        def original_event(row: ReplayPayload&) -> HistoryEvent:
            HistoryEvent{position: row.position, reference: row.reference, value: row.payload, needs_decode: true}

        def skipped_event(position: u64) -> HistoryEvent:
            HistoryEvent{position: position, reference: [], value: [], needs_decode: false}

        # JSON object names may repeat. History readers use the last occurrence.
        def last_member[@r](root: JsonValueHandle[r], name: sview) -> JsonValueHandle[r]:
            for offset in 0..<count |count = json_handle_object_len(root)|:
                index = count - 1 - offset
                candidate: sview = try json_handle_key_at(root, index) else ""
                return (try json_handle_value_at(root, index) else json_handle_null(root)) if candidate == name
            json_handle_null(root)

        def refusal_event[@r](root: JsonValueHandle[r], row: ReplayPayload&) -> HistoryEvent can[Memory.Allocate, Abort.Panic]:
            return original_event(row) if not json_handle_is_object(root)
            _ =
                label: sview = try json_handle_as_string(last_member(root, "kind")) else ""
                return skipped_event(row.position) if label != "refusal"
            decoded: darray[u8] =
                text: sview =
                    field = last_member(root, "key")
                    return original_event(row) if not json_handle_is_string(field)
                    try json_handle_as_string(field) else ""
                return original_event(row) if text.len % 2 != 0 or any byte in text where not hex_byte(byte.u8())
                [pair(text[i * 2].u8(), text[i * 2 + 1].u8()) for i in 0..<(text.len / 2)]
            HistoryEvent{position: row.position, reference: row.reference, value: decoded, needs_decode: false}

        def history_event[@r](arena: mutable Arena& @r, row: ReplayPayload&) -> HistoryEvent can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Unsafe.PointerCast, Memory.Allocate, Abort.Panic]:
            return skipped_event(row.position) if not row.matched
            # History writers use hex keys and ASCII tags. Preserve other encodings.
            return original_event(row) if any byte in row.payload where byte >= 128
            document: JsonParseResult[r] = json_parse_checked(arena, row.payload.as_sview()) can Global{Read,Write}
            return original_event(row) if document.code != JsonErrorCode.OK
            refusal_event(json_handle_from_result(document), row)

    public:
        def history_events(rows: darray[ReplayPayload]&) -> darray[HistoryEvent] can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Unsafe.PointerCast, Memory.Allocate, Memory.Release, Abort.Panic]:
            scratch: mutable Arena = zeroed
            defer block:
                _ = arena_free(&scratch) can Global{Read,Write}
            for index, row in rows.enumerate() |scratch, events: mutable darray[HistoryEvent] = []| -> events:
                event: HistoryEvent = history_event(&scratch, &row) can Global{Read,Write}
                arena_reset(&scratch) can Global{Read,Write}
                events <- events.push(event) if event.reference.count != 0 or index + 1 == rows.count
