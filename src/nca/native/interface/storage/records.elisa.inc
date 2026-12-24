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
include "../written.elisa.inc"
include "../../public/memory/records.elisa"
include "../../storage/session_writes.elisa.inc"

module RecordStatuses:
    public:
        def of(reason: RecordError) -> i32:
            match reason:
                RecordError.Corrupt: 1
                RecordError.Unsupported: 2
                RecordError.Conflict: 3
                RecordError.Storage: 4
                RecordError.Uncertain: 5
                RecordError.Exhausted: 6
                RecordError.Capacity: 7
                RecordError.RetainedParent: 8
                RecordError.MissingParent: 9
                RecordError.OtherKind: 11
                RecordError.Malformed(_): 20
                RecordError.Refused: 160
                RecordError.EarlierFormat: 249
                # Only a program that has experts of its own hears this.
                RecordError.Denied(_): 160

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

        def rows_of(path: cstr, name: view[u8], reference: view[u8]) -> darray[RecordRow] error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            found: RecordResult = try IndexedPages::read_records(path, RecordQuery{name: name, reference: reference, after: 0, limit: 1}, Budget, Room)
            found.rows

        def store_of(path: cstr, name: view[u8]) -> RecordStore can[Memory.Allocate, Abort.Panic]:
            RecordStores::named(path, name.sview(), Budget, Room)

    public:
        def open(path: cstr, name: view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if name.len == 0
            can StoreAccess with StoreAccesses::Unrestricted():
                catch RecordStores::opened(path, name.sview(), Budget, Room):
                    _: Success
                    error reason: RecordStatuses::of(reason)

        def append(path: cstr, name: view[u8], kind: view[u8], payload: view[u8], producer: view[u8], observed: f64, parents: view[u8], confidence: f64, supersedes: view[u8], place: mutable view[u64], reference: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if place.len != 1 or reference.len != ReferenceBytes or parents.len % ReferenceBytes != 0 or not finite(observed) or not (confidence <= 1.0)
            sources: darray[sview] = [parents[ReferenceBytes * index:ReferenceBytes * (index + 1)].sview() for index in 0..<(parents.len / ReferenceBytes)]
            records: Record[1] = [Record{kind: kind.sview(), bytes: payload, producer: producer.sview(), observed_at: RecordNumber.Real(observed), parents: sources, confidence: null if confidence < 0.0 else RecordNumber.Real(confidence), supersedes: null if supersedes.len == 0 else supersedes.sview()}]
            store: RecordStore = store_of(path, name)
            can StoreAccess with StoreAccesses::Unrestricted():
                catch RecordStores::appended(&store, records[:]):
                    added:
                        place[0] <- added[0].place
                        for index, byte in added[0].reference.enumerate() |reference|:
                            reference[index] <- byte
                        Success
                    error reason:
                        RecordStatuses::of(reason)

        def read(path: cstr, name: view[u8], reference: view[u8], size: mutable view[i64], data: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if size.len != 1 or reference.len != ReferenceBytes
            catch rows_of(path, name, reference):
                rows: Written::given(rows[0].encoded[:], size, data) if rows.count > 0 else Absent
                error reason: StoreStatuses::of(reason)

        def payload(path: cstr, name: view[u8], reference: view[u8], size: mutable view[i64], data: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if size.len != 1 or reference.len != ReferenceBytes
            store: RecordStore = store_of(path, name)
            references: sview[1] = [reference.sview()]
            can StoreAccess with StoreAccesses::Unrestricted():
                catch RecordStores::bytes(&store, references[:], RecordStores::first(1)):
                    page: Absent if page.missing else Written::given(page.values[0][:], size, data)
                    error reason: RecordStatuses::of(reason)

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
            store: RecordStore = store_of(path, name)
            can StoreAccess with StoreAccesses::Unrestricted():
                catch RecordStores::removed(&store, reference.sview()):
                    bytes:
                        freed[0] <- get bytes else 0
                        Success
                    error reason:
                        RecordStatuses::of(reason)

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
            receipt[0:5] <- [found.store, found.generation, found.transaction, found.clock, found.entries.u64()]
            Success

export fn elisa_agent_records_open(path: cstr, channel: view[u8]) -> i32 = RecordInterface::open
export fn elisa_agent_record_append(path: cstr, channel: view[u8], kind: view[u8], payload: view[u8], producer: view[u8], observed: f64, parents: view[u8], confidence: f64, supersedes: view[u8], place: mutable view[u64], reference: mutable view[u8]) -> i32 = RecordInterface::append
export fn elisa_agent_record_read(path: cstr, channel: view[u8], reference: view[u8], size: mutable view[i64], data: mutable view[u8]) -> i32 = RecordInterface::read
export fn elisa_agent_record_payload(path: cstr, channel: view[u8], reference: view[u8], size: mutable view[i64], data: mutable view[u8]) -> i32 = RecordInterface::payload
export fn elisa_agent_records_page(path: cstr, channel: view[u8], after: u64, places: mutable view[u64], references: mutable view[u8], ends: mutable view[i64], data: mutable view[u8], counts: mutable view[i64]) -> i32 = RecordInterface::page
export fn elisa_agent_record_remove(path: cstr, channel: view[u8], reference: view[u8], freed: mutable view[u64]) -> i32 = RecordInterface::remove
export fn elisa_agent_store_check(path: cstr, receipt: mutable view[u64], counts: mutable view[u64]) -> i32 = RecordInterface::check
export fn elisa_agent_store_recover(path: cstr, destination: cstr, receipt: mutable view[u64]) -> i32 = RecordInterface::recover
