"""
The history of an acquirer (THEORY §20.17, §43.8): a channel of records with its attempts and the contracts that a screen
refused. An attempt is on disk before a case is drawn for it, so a crash spends its level and never gives it out again. The
refusals that were used last are known. Forgetting one costs another screen and no more. Needs `storage/records`.
"""
include "../storage/transactions.elisa.inc"
include "./refusals.elisa.inc"
include "./history_entries.elisa.inc"
include "./attempt_keys.elisa.inc"

# The channel a history is written to, and whose records of it are the history's.
struct HistoryPlace:
    # Ends with a zero byte.
    path: darray[u8]
    channel: darray[u8]
    type_id: darray[u8]
    producer: darray[u8]
    # The most bytes that a directory and that the records of a page may take.
    directory_bytes: usize
    page_bytes: usize

struct AcquisitionHistory:
    place: HistoryPlace
    refusals: mutable RefusalIndex
    # The position of the last record that was read.
    position: mutable u64

struct Attempt:
    # How many records the channel had taken before, which no two attempts share.
    decision: u64
    reference: darray[u8]

# Keys one after another, and where each ends.
module HistoryKeys:
    public:
        def fit(keys: view[u8], ends: view[i64]) -> bool can[Abort.Panic]:
            all place in 0..<ends.len where ends[place] >= (ends[place - 1] if place != 0 else 0) and ends[place] <= keys.len.i64()

        def each(keys: view[u8], ends: view[i64]) -> darray[view[u8]] can[Memory.Allocate, Abort.Panic]:
            requires fit(keys, ends)
            [keys[(ends[place - 1] if place != 0 else 0).usize():ends[place].usize()] for place in 0..<ends.len]

module AcquisitionHistories:
    public:
        # A history that reads up to `entries` records at once and knows as many refusals.
        def opened(path: cstr, channel: sview, type_id: sview, producer: sview, entries: i64, directory_bytes: usize, page_bytes: usize) -> AcquisitionHistory can[Memory.Allocate, Abort.Panic]:
            requires entries > 0 and producer.len != 0 and Manifests::canonical_type(type_id)
            place: HistoryPlace =
                spelling: mutable darray[u8] = path[:].clone()
                spelling <- spelling.push(0)
                HistoryPlace{path: spelling, channel: channel[:].clone(), type_id: type_id[:].clone(), producer: producer[:].clone(), directory_bytes: directory_bytes, page_bytes: page_bytes}
            AcquisitionHistory{place: place, refusals: RefusalIndexes::empty(entries), position: 0}

        # Say of each key whether its refusal stands, 1 or 0. Reads new records first, at most one page for each key: a
        # history that is further behind can miss a refusal. After `Unreadable` the next call goes on behind that record.
        def refused(history: mutable AcquisitionHistory&, keys: view[view[u8]], answers: mutable view[u8]) -> void error[RootError] can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            requires keys.len == answers.len
            _ = |history, answers|
                current: bool =
                    for _ in keys |history, answers, current: bool = false| -> current:
                        break if current
                        current <- not (try read_page(history, keys, answers) can Global{Read,Write})
                if not current:
                    try look_up(history, keys, answers)
            for place, key in keys.enumerate() |history|:
                _ = RefusalIndexes::used(&history.refusals, key) if answers[place] != 0 else RefusalIndexes::dropped(&history.refusals, key)

        def refuses(history: mutable AcquisitionHistory&, key: view[u8]) -> bool error[RootError] can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            answers: mutable u8[1] = []
            _ = |history, answers|
                keys: view[u8][1] = [key]
                try refused(history, keys[:], answers[:]) can Global{Read,Write}
            answers[0] != 0

        # Write down an attempt at the contract of a key.
        def attempted(history: AcquisitionHistory&, key: view[u8]) -> Attempt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            added: RecordAppend =
                nonce: darray[u8] =
                    words: u64[2] = [try Transactions::drawn(0), try Transactions::drawn(0)]
                    [(words[place / 8] >> (8 * (place % 8)).u64() & 255).u8() for place in 0..<16]
                try written(history, HistoryEntries::attempt(key, nonce[:])[:], [])
            Attempt{decision: added.position - 1, reference: added.reference}

        # Write down that a screen refused the contract of a key, as the outcome of an attempt.
        def remembered(history: mutable AcquisitionHistory&, key: view[u8], attempt: view[u8], finding: ScreenFinding) -> darray[u8] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if not HistoryEntries::refuses(finding)
            added: RecordAppend = try written(history, HistoryEntries::refusal(key, finding)[:], [attempt.clone()])
            RefusalIndexes::noted(&history.refusals, key, added.reference[:])
            added.reference

    private:
        # Behind every record.
        const Behind: u64 = 0xffffffffffffffff

        def written(history: AcquisitionHistory&, entry: view[u8], parents: darray[darray[u8]]) -> RecordAppend error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            added: darray[RecordAppend] =
                inputs: darray[RecordInput] = [RecordInput{type_id: history.place.type_id.as_sview(), payload: entry, producer: history.place.producer.as_sview(), observed_at: "0.0", parents: parents, confidence: "null", supersedes: entry[:0]}]
                try IndexedPages::append_inputs(path_of(history), history.place.channel[:], try Transactions::drawn(0), &inputs, history.place.directory_bytes, history.place.page_bytes)
            added[0]

        def path_of(history: AcquisitionHistory&) -> cstr can[Abort.Panic, Unsafe.PointerCast]:
            (&history.place.path[0]).cast[cstr]

        # The records that say so, nothing where no refusal of a key is known.
        def references(history: AcquisitionHistory&, keys: view[view[u8]]) -> darray[sview] can[Memory.Allocate, Abort.Panic]:
            [RefusalIndexes::record(&history.refusals, key).sview() for key in keys]

        # Take what the next page of records says. If there is none, answer the keys from the same snapshot and say so.
        def read_page(history: mutable AcquisitionHistory&, keys: view[view[u8]], answers: mutable view[u8]) -> bool error[RootError] can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            more, position, readable =
                region page_memory(4096)
                events: darray[HistoryEvent] = try next_events(history, keys, answers) can Global{Read,Write}
                for event in events |history|:
                    if event.word is HistoryWord.Refused(key):
                        RefusalIndexes::noted(&history.refusals, key[:], event.reference[:])
                last: usize = events.count - 1 if events.count != 0 else 0
                (events.count != 0, events[last].position if events.count != 0 else history.position, events.count == 0 or not (events[last].word is HistoryWord.Unreadable))
            history.position <- position
            raise RootError.Unreadable if not readable
            more

        def next_events(history: AcquisitionHistory&, keys: view[view[u8]], answers: mutable view[u8]) -> darray[HistoryEvent] error[RootError] can[Global.Read, Global.Write, Atomics.Exchange, Atomics.Load, Atomics.Store, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            rows: darray[ReplayPayload] = |answers|
                known: darray[sview] = references(history, keys)
                query: RecordQuery = RecordQuery{name: history.place.channel[:], reference: history.place.channel[:0], after: history.position, limit: history.refusals.most.usize()}
                try IndexedPages::refresh_payload_batch(path_of(history), query, history.place.type_id.as_sview(), history.place.producer.as_sview(), known[:], answers, history.place.directory_bytes, history.place.page_bytes)
            HistoryEntries::events(&rows) can Global{Read,Write}

        # Answer the keys whether there are more records or not.
        def look_up(history: AcquisitionHistory&, keys: view[view[u8]], answers: mutable view[u8]) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            known: darray[sview] = references(history, keys)
            if any reference in known where reference.len != 0:
                _ = try IndexedPages::retained_at_cursor(path_of(history), history.place.channel[:], Behind, known[:], answers, history.place.directory_bytes, history.place.page_bytes)
            else:
                for place in 0..<answers.len |answers|:
                    answers[place] <- 0
