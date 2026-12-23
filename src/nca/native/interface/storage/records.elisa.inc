"""
The C interface of a store's records, and of finding out what a damaged store still holds.

A record is a value with what it rests on: its type, its bytes, who made it, when, which records it follows from, how
sure its maker was and which record of the same type it takes the place of. Its reference is `sha256:` and the 64
hexadecimal digits of the digest of all that, 71 bytes, and a record is refused if its bytes have another digest. Record
channels lie in the same file as an agent's memory. `records_open` makes the channel if there is none of that name.

`record_append` writes a record and gives its place in the channel, counted from 1, and its reference. The same record
again gives the place it has. `parents` holds references one after another, which must be in the channel, and
`supersedes` one of them, or nothing. `confidence` lies from 0 to 1, or is below 0 where the maker gave none. The record
is on disk when the call answers 0, and else is not in the store, except that after status 5 the store has to be asked.

`record_read` gives a record's canonical JSON, `record_payload` its bytes, and `records_page` up to as many records as
`places` has room for after a place, oldest first: `ends` tells where the JSON of each ends in `data`, and `counts`
receives how many records and bytes there are. `record_remove` lets a record go, and gives the bytes this freed or 0 where
the channel has no such record; 8 is the answer while another record rests on it. Where an array is too small these
calls answer 162, and `record_read` and `record_payload` tell the size.

`store_check` reads every page of a store and answers 1 if any is damaged; `counts` receives how many pages there are and
their bytes. A store needs no repair after a crash: opening it finds the last transaction that was finished.
`store_recover` is for a file whose bytes were damaged later. It writes the newest snapshot that is whole, which is the
last or the one before it, to a new file and leaves the damaged one alone. Compare the receipt's generation with the one
you had to learn whether a transaction was lost.
"""
include "../store_statuses.elisa.inc"
include "../../storage/records.elisa.inc"
include "../../storage/session_writes.elisa.inc"

module RecordInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Absent: i32 = 161
        const Small: i32 = 162
        const Budget: usize = 0x7fffffffffffffff
        const Room: usize = 0x7fffffffffffffff
        const ReferenceBytes: usize = 71

        def finite(value: f64) -> bool:
            value - value == 0.0

        def given(value: view[u8], size: mutable view[i64], data: mutable view[u8]) -> i32 can[Abort.Panic]:
            size[0] <- value.len.i64()
            return Small if value.len > data.len
            for place, byte in value.enumerate() |data|:
                data[place] <- byte
            Success

        # The record of a reference, or no row.
        def rows_of(path: cstr, name: view[u8], reference: view[u8]) -> darray[RecordRow] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            found: RecordResult = try IndexedPages::read_records(path, RecordQuery{name: name, reference: reference, after: 0, limit: 1}, Budget, Room)
            found.rows

        def claimed(path: cstr, name: view[u8]) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            receipt: PageReceipt = try IndexedPages::inspect(path, Budget)
            none: view[u8] = name[0:0]
            _ = try IndexedPages::change_record(path, receipt, try Transactions::drawn(receipt.transaction), RecordChange{name: name, reference: none, encoded: none, remove: 0}, Budget, Room)

    public:
        def open(path: cstr, name: view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if name.len == 0
            for turn in 0..<64 |status: i32 = 3| -> status:
                break if status != 3
                status <-
                    catch claimed(path, name):
                        _: Success
                        error reason: StoreStatuses::of(reason)

        def append(path: cstr, name: view[u8], kind: view[u8], payload: view[u8], producer: view[u8], observed: f64, parents: view[u8], confidence: f64, supersedes: view[u8], place: mutable view[u64], reference: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if place.len != 1 or reference.len != ReferenceBytes or parents.len % ReferenceBytes != 0 or not finite(observed) or not (confidence <= 1.0)
            catch appended(path, name, kind, payload, producer, observed, parents, confidence, supersedes):
                added:
                    place[0] <- added.position
                    for index, byte in added.reference.enumerate() |reference|:
                        reference[index] <- byte
                    Success
                error reason:
                    StoreStatuses::of(reason)

        def read(path: cstr, name: view[u8], reference: view[u8], size: mutable view[i64], data: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if size.len != 1 or reference.len != ReferenceBytes
            catch rows_of(path, name, reference):
                rows: given(rows[0].encoded[:], size, data) if rows.count > 0 else Absent
                error reason: StoreStatuses::of(reason)

        def payload(path: cstr, name: view[u8], reference: view[u8], size: mutable view[i64], data: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if size.len != 1 or reference.len != ReferenceBytes
            catch (payload_of(path, name, reference) can Global{Read,Write}):
                bytes:
                    value: darray[u8] = get bytes else return Absent
                    given(value[:], size, data)
                error reason:
                    StoreStatuses::of(reason)

        def page(path: cstr, name: view[u8], after: u64, places: mutable view[u64], references: mutable view[u8], ends: mutable view[i64], data: mutable view[u8], counts: mutable view[i64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if counts.len != 2 or references.len != ReferenceBytes * places.len or ends.len != places.len
            rows: mutable darray[u64] = [0 for _ in 0..<(2 * places.len)]
            catch IndexedPages::replay_records_into(path, RecordQuery{name: name, reference: name[0:0], after: after, limit: places.len}, rows[:], references, data, Budget, Room):
                count:
                    for index in 0..<count |places, ends|:
                        places[index] <- rows[2 * index]
                        ends[index] <- rows[2 * index + 1].i64()
                    counts[0] <- count.i64()
                    counts[1] <- ends[count - 1] if count > 0 else 0
                    Success
                error reason:
                    Small if reason == RootError.Exhausted else StoreStatuses::of(reason)

        def remove(path: cstr, name: view[u8], reference: view[u8], freed: mutable view[u64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if freed.len != 1 or reference.len != ReferenceBytes
            catch removed(path, name, reference):
                bytes:
                    freed[0] <- bytes
                    Success
                error reason:
                    StoreStatuses::of(reason)

        def check(path: cstr, receipt: mutable view[u64], counts: mutable view[u64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if receipt.len != 5 or counts.len != 2
            catch IndexedPages::checked(path, Budget):
                found:
                    counts[0] <- found.receipt.entries.u64()
                    counts[1] <- found.bytes
                    received(found.receipt, receipt)
                error reason:
                    StoreStatuses::of(reason)

        def recover(path: cstr, destination: cstr, receipt: mutable view[u64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if receipt.len != 5
            catch IndexedPages::recovered_to(path, destination, Budget):
                kept: received(kept, receipt)
                error reason: StoreStatuses::of(reason)

    private:
        def received(found: PageReceipt, receipt: mutable view[u64]) -> i32 can[Abort.Panic]:
            for place, word in [found.store, found.generation, found.transaction, found.clock, found.entries.u64()].enumerate() |receipt|:
                receipt[place] <- word
            Success

        def appended(path: cstr, name: view[u8], kind: view[u8], payload: view[u8], producer: view[u8], observed: f64, parents: view[u8], confidence: f64, supersedes: view[u8]) -> RecordAppend error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            value: RecordValue =
                sources: darray[darray[u8]] = [parents[ReferenceBytes * index:ReferenceBytes * index + ReferenceBytes].clone() for index in 0..<(parents.len / ReferenceBytes)]
                certainty: darray[u8] = RecordCodec::decimal(confidence) if confidence >= 0.0 else "null"[:].clone()
                RecordValue{type_id: kind.clone(), payload: payload.clone(), producer: producer.clone(), observed_at: RecordCodec::decimal(observed), parents: sources, confidence: certainty, supersedes: supersedes.clone()}
            transaction: u64 = try Transactions::drawn(0)
            try IndexedPages::append_record(path, name, transaction, &value, Budget, Room)

        def payload_of(path: cstr, name: view[u8], reference: view[u8]) -> darray[u8]? error[RootError] can[Global.Read, Global.Write, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            found: RecordPayloadBatch =
                references: darray[darray[u8]] = [darray[u8](reference)]
                try IndexedPages::lookup_payloads(path, name, &references, Budget, Room) can Global{Read,Write}
            return null if found.missing or found.values.count == 0
            found.values[0].clone()

        def removed(path: cstr, name: view[u8], reference: view[u8]) -> u64 error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try IndexedPages::remove_record(path, name, reference, try Transactions::drawn(0), Budget, Room)

export fn elisa_agent_records_open(path: cstr, channel: view[u8]) -> i32 = RecordInterface::open
export fn elisa_agent_record_append(path: cstr, channel: view[u8], kind: view[u8], payload: view[u8], producer: view[u8], observed: f64, parents: view[u8], confidence: f64, supersedes: view[u8], place: mutable view[u64], reference: mutable view[u8]) -> i32 = RecordInterface::append
export fn elisa_agent_record_read(path: cstr, channel: view[u8], reference: view[u8], size: mutable view[i64], data: mutable view[u8]) -> i32 = RecordInterface::read
export fn elisa_agent_record_payload(path: cstr, channel: view[u8], reference: view[u8], size: mutable view[i64], data: mutable view[u8]) -> i32 = RecordInterface::payload
export fn elisa_agent_records_page(path: cstr, channel: view[u8], after: u64, places: mutable view[u64], references: mutable view[u8], ends: mutable view[i64], data: mutable view[u8], counts: mutable view[i64]) -> i32 = RecordInterface::page
export fn elisa_agent_record_remove(path: cstr, channel: view[u8], reference: view[u8], freed: mutable view[u64]) -> i32 = RecordInterface::remove
export fn elisa_agent_store_check(path: cstr, receipt: mutable view[u64], counts: mutable view[u64]) -> i32 = RecordInterface::check
export fn elisa_agent_store_recover(path: cstr, destination: cstr, receipt: mutable view[u64]) -> i32 = RecordInterface::recover
