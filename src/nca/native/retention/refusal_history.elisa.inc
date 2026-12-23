# Known refusals kept in step with the channel of records they are written to (THEORY §43.8). Needs `storage/history`.
include "./refusals.elisa.inc"

# Keys one after another, and where each ends.
struct RefusalKeys:
    data: view[u8]
    ends: view[i64]

struct HistoryStep:
    # The last record that was read.
    position: u64
    # Whether a record of this page is written in a way that only the caller reads. Then nothing was taken from the page.
    foreign: bool
    # Whether every key has its answer. Otherwise there are more records.
    answered: bool

module RefusalHistory:
    private:
        def key(asked: RefusalKeys, place: usize) -> view[u8] can[Abort.Panic]:
            asked.data[(asked.ends[place - 1] if place != 0 else 0).usize():asked.ends[place].usize()]

        def references(index: RefusalIndex&, asked: RefusalKeys) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
            [RefusalIndexes::reference(index, key(asked, place)) for place in 0..<asked.ends.len]

        # Count the refusals that stand as used, and forget those whose records are gone.
        def settled(index: mutable RefusalIndex&, asked: RefusalKeys, answers: view[u8]) -> void can[Memory.Allocate, Abort.Panic]:
            for place, answer in answers.enumerate() |index|:
                _ = RefusalIndexes::used(index, key(asked, place)) if answer != 0 else RefusalIndexes::dropped(index, key(asked, place))

        # What the next records say, or nothing and which refusals stand if there are no more.
        def page(index: RefusalIndex&, path: cstr, query: RecordQuery, type_id: sview, source: sview, asked: RefusalKeys, answers: mutable view[u8], budget: usize, payload_bytes: usize) -> darray[HistoryEvent] error[RootError] can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            rows: darray[ReplayPayload] = |answers|
                names: darray[sview] =
                    known: darray[darray[u8]] = references(index, asked)
                    [reference[:].sview() for reference in known]
                try IndexedPages::refresh_payload_batch(path, query, type_id, source, names[:], answers, budget, payload_bytes)
            return [] if rows.count == 0
            RecordCodec::history_events(&rows) can Global{Read,Write}

    public:
        def fits(asked: RefusalKeys, answers: usize) -> bool can[Abort.Panic]:
            answers == asked.ends.len and (all place in 0..<asked.ends.len where asked.ends[place] >= (asked.ends[place - 1] if place != 0 else 0) and asked.ends[place] <= asked.data.len.i64())

        # Say of each key whether its refusal stands, if AFTER is still the channel's last record.
        def standing(index: mutable RefusalIndex&, path: cstr, name: view[u8], after: u64, asked: RefusalKeys, answers: mutable view[u8], budget: usize, payload_bytes: usize) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region asked_memory(4096):
                unchanged: bool = |answers|
                    names: darray[sview] =
                        known: darray[darray[u8]] = references(index, asked)
                        [reference[:].sview() for reference in known]
                    try IndexedPages::retained_at_cursor(path, name, after, names[:], answers, budget, payload_bytes)
                return false if not unchanged
            settled(index, asked, answers)
            true

        # Take the refusals of the next page, and answer the keys if it was the last one.
        def read(index: mutable RefusalIndex&, path: cstr, query: RecordQuery, type_id: sview, source: sview, asked: RefusalKeys, answers: mutable view[u8], budget: usize, payload_bytes: usize) -> HistoryStep error[RootError] can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            position: u64 =
                region page_memory(4096)
                events: darray[HistoryEvent] = try page(index, path, query, type_id, source, asked, answers, budget, payload_bytes) can Global{Read,Write}
                if events.count == 0:
                    settled(index, asked, answers)
                    return HistoryStep{position: query.after, foreign: false, answered: true}
                return HistoryStep{position: query.after, foreign: true, answered: false} if any event in events where event.needs_decode
                for event in events |index|:
                    if event.reference.count != 0:
                        RefusalIndexes::noted(index, event.value[:], event.reference[:])
                events[events.count - 1].position
            # A single key that is not known needs no other look at the records, whether there are more or not.
            if asked.ends.len == 1 and not RefusalIndexes::knows(index, key(asked, 0)):
                answers[0] <- 0
                return HistoryStep{position: position, foreign: false, answered: true}
            HistoryStep{position: position, foreign: false, answered: try standing(index, path, query.name, position, asked, answers, budget, payload_bytes)}
