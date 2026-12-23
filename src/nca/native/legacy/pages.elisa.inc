"""
Memory stores of the earlier format, SQLite databases of version 4, as the pages that the present stores hold. An odd
channel has a named channel's values and the even one after it their flags and keys or references; channel 0 describes the
named channels, and its page 0 the store with a digest of everything else.

A runner's store has four channels of its own, which keep their numbers from 1 to 4.
"""
include "std:sha256.elisa"
include "./rows.elisa.inc"
include "../storage/directory.elisa.inc"
include "../storage/channel_writes.elisa.inc"
include "../storage/channel_points.elisa.inc"
include "../storage/records.elisa.inc"

struct OldChannel:
    name: darray[u8]
    # 1 for pages, 2 for records and 0 for a channel without a kind.
    kind: u8
    position: i64
    used: i64
    entries: i64

struct OldTotals:
    capacity: i64
    used: i64
    clock: i64
    entries: i64

struct OldStore:
    database: JournalDatabase
    channels: darray[OldChannel]
    totals: OldTotals
    # The store's own page, and how many pages there are with it.
    header: mutable darray[u8]
    pages: mutable i64

effect PageSink:
    def take(channel: u64, address: u64, bytes: view[u8]) -> void error[RootError]

struct OldEntry:
    address: i64
    pinned: bool
    keyed: bool
    data: darray[u8]
    # A record's reference or a page's key.
    extra: darray[u8]

# What a walk has met.
struct OldCount:
    entries: i64
    bytes: i64
    parents: i64

module OldPages:
    private:
        const Magic: sview = "NCAIMP01"
        const Entries: cstr = "SELECT address, encoded, ref, key, pinned FROM entries WHERE channel=?1 ORDER BY address"

        def with_word(data: mutable darray[u8], number: u64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<8 |data| -> data:
                data.push((number >> (8 * place).u64()).u8())

        handler static Digesting(progress: mutable Sha256Progress&) for PageSink:
            def take(channel: u64, address: u64, bytes: view[u8]) -> void error[RootError]:
                region scratch(4096):
                    frame: darray[u8] = with_word(with_word(with_word([], channel), address), bytes.len.u64())
                    progress <- Sha256::update(progress, frame[:])
                progress <- Sha256::update(progress, bytes)

        # A record's parents have to come before it, and what it replaces to be of its type. How many there are.
        def checked_record(database: JournalDatabase, channel: view[u8], entry: OldEntry&) -> i64 error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.DigestMismatch if entry.address == 0 or (try IndexedPages::record_reference(entry.data[:]))[:].sview() != entry.extra[:].sview()
            try checked_parents(database, channel, entry, try RecordCodec::decode(entry.data[:]))

        def checked_parents(database: JournalDatabase, channel: view[u8], entry: OldEntry&, value: RecordValue) -> i64 error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            statement: JournalStatement = try OldRows::prepared(database, "SELECT e.address, e.encoded FROM parents p JOIN entries e ON e.channel=p.channel AND e.ref=p.parent WHERE p.channel=?1 AND p.parent=?2 AND p.child=?3")
            defer function:
                _ = sqlite3_finalize(statement)
            try OldRows::bound(statement, 1, channel)
            try OldRows::bound(statement, 3, entry.extra[:])
            for place in 0..<value.parents.count |distinct: i64 = 0| -> distinct:
                if not (any earlier in 0..<place where value.parents[earlier][:].sview() == value.parents[place][:].sview()):
                    _ = sqlite3_reset(statement)
                    try check_parent(statement, entry.address, value.parents[place][:], &value)
                    distinct <- distinct + 1

        def check_parent(statement: JournalStatement, address: i64, parent: view[u8], value: RecordValue&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try OldRows::bound(statement, 2, parent)
            raise RootError.MissingParent if not (try OldRows::next(statement)) or (try OldRows::natural(statement, 0)) >= address
            if parent.sview() == value.supersedes[:].sview():
                raise RootError.SupersessionType if (try RecordCodec::decode(OldRows::bytes(statement, 1)[:])).type_id[:].sview() != value.type_id[:].sview()

        def read_entry(statement: JournalStatement, channel: OldChannel&) -> OldEntry error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            referred: bool = channel.kind == 2
            keyed: bool = sqlite3_column_type(statement, 3) != OldRows::Null
            raise RootError.Corrupt if:
                (try OldRows::natural(statement, 0)) > channel.position or (try OldRows::natural(statement, 4)) > 1
                sqlite3_column_type(statement, 1) != OldRows::Blob or channel.kind == 0
                sqlite3_column_type(statement, 2) != (OldRows::Text if referred else OldRows::Null)
                keyed and (referred or sqlite3_column_type(statement, 3) != OldRows::Blob)
                referred and sqlite3_column_int64(statement, 4) != 0
            OldEntry{address: sqlite3_column_int64(statement, 0), pinned: sqlite3_column_int64(statement, 4) != 0, keyed: keyed, data: OldRows::bytes(statement, 1), extra: OldRows::bytes(statement, 2 if referred else 3)}

        def flagged(entry: OldEntry&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            page: mutable darray[u8] = [((1 if entry.pinned else 0) + (2 if entry.keyed else 0)).u8()]
            page.extend(entry.extra[:])
            page

        # One entry as its two pages. What it counts for. What it reads stays in the caller's region.
        def taken(database: JournalDatabase, statement: JournalStatement, channel: OldChannel&, number: u64) -> OldCount error[RootError] can[PageSink, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            entry: OldEntry = try read_entry(statement, channel)
            try PageSink.take(2 * number - 1, entry.address.u64(), entry.data[:])
            try PageSink.take(2 * number, entry.address.u64(), flagged(&entry)[:])
            OldCount{entries: 1, bytes: (entry.data.count + entry.extra.count).i64(), parents: try checked_record(database, channel.name[:], &entry) if channel.kind == 2 else 0}

        def catalog(channel: OldChannel&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            page: mutable darray[u8] = with_word(with_word(with_word([channel.kind], channel.position.u64()), channel.used.u64()), channel.entries.u64())
            page.extend(channel.name[:])
            page

        def channel_pages(database: JournalDatabase, channel: OldChannel&, number: u64) -> OldCount error[RootError] can[PageSink, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            statement: JournalStatement = try OldRows::prepared(database, Entries)
            defer function:
                _ = sqlite3_finalize(statement)
            try OldRows::bound(statement, 1, channel.name[:])
            counted: OldCount =
                while try OldRows::next(statement) |entries: i64 = 0, bytes: i64 = 0, parents: i64 = 0| -> OldCount{entries: entries, bytes: bytes, parents: parents}:
                    region scratch(4096):
                        one: OldCount = try taken(database, statement, channel, number)
                        entries <- entries + one.entries
                        bytes <- bytes + one.bytes
                        parents <- parents + one.parents
            raise RootError.Corrupt if counted.bytes != channel.used or counted.entries != channel.entries
            counted

        def described(database: JournalDatabase) -> darray[OldChannel] error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            statement: JournalStatement = try OldRows::prepared(database, "SELECT name, position, used, entries, CASE WHEN kind IS NULL THEN 0 WHEN kind='pages' THEN 1 WHEN kind='records' THEN 2 ELSE 3 END FROM channels ORDER BY name")
            defer function:
                _ = sqlite3_finalize(statement)
            while try OldRows::next(statement) |channels: darray[OldChannel] = []| -> channels:
                raise RootError.Corrupt if sqlite3_column_type(statement, 0) != OldRows::Text or sqlite3_column_int64(statement, 4) == 3
                channels.push(OldChannel{name: OldRows::bytes(statement, 0), kind: sqlite3_column_int64(statement, 4).u8(), position: try OldRows::natural(statement, 1), used: try OldRows::natural(statement, 2), entries: try OldRows::natural(statement, 3)})

        def totals(database: JournalDatabase) -> OldTotals error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Unsupported if:
                (try OldRows::number(database, "SELECT count(*) FROM sqlite_schema WHERE type='table' AND substr(name,1,7)<>'sqlite_'")) != 4
                (try OldRows::number(database, "SELECT count(*) FROM sqlite_schema WHERE type='table' AND name IN ('store_meta','channels','entries','parents')")) != 4
            raise RootError.Corrupt if not (try sound(database))
            raise RootError.Unsupported if (try OldRows::number(database, "SELECT count(*) FROM store_meta")) != 1
            statement: JournalStatement = try OldRows::prepared(database, "SELECT capacity, used, clock, id, version FROM store_meta")
            defer function:
                _ = sqlite3_finalize(statement)
            raise RootError.Corrupt if not (try OldRows::next(statement))
            raise RootError.Unsupported if (try OldRows::natural(statement, 3)) != 1 or (try OldRows::natural(statement, 4)) != 4
            raise RootError.Corrupt if (try OldRows::natural(statement, 1)) > (try OldRows::natural(statement, 0))
            OldTotals{capacity: try OldRows::natural(statement, 0), used: try OldRows::natural(statement, 1), clock: try OldRows::natural(statement, 2), entries: try OldRows::number(database, "SELECT count(*) FROM entries")}

        def digested(database: JournalDatabase, channels: view[OldChannel], used: i64, progress: mutable Sha256Progress&) -> i64 error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can PageSink with Digesting(progress):
                return try walked(database, channels, used)

        # What SQLite itself finds wrong with the file.
        def sound(database: JournalDatabase) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            statement: JournalStatement = try OldRows::prepared(database, "PRAGMA integrity_check")
            defer function:
                _ = sqlite3_finalize(statement)
            (try OldRows::next(statement)) and OldRows::bytes(statement, 0)[:].sview() == "ok"

    public:
        # Every page, the store's own first.
        def all(store: OldStore&) -> void error[RootError] can[PageSink, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try PageSink.take(0, 0, store.header[:])
            _ = try walked(store.database, store.channels[:], store.totals.used)

        # Every page but the store's own, in the order of their channels' names. Checks the store as it goes.
        def walked(database: JournalDatabase, channels: view[OldChannel], used: i64) -> i64 error[RootError] can[PageSink, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            met: OldCount =
                for place in 0..<channels.len |entries: i64 = 0, bytes: i64 = 0, parents: i64 = 0| -> OldCount{entries: entries, bytes: bytes, parents: parents}:
                    region scratch(4096):
                        try PageSink.take(0, place.u64() + 1, catalog(&channels[place])[:])
                    one: OldCount = try channel_pages(database, &channels[place], place.u64() + 1)
                    entries <- entries + one.entries
                    bytes <- bytes + one.bytes
                    parents <- parents + one.parents
            raise RootError.Corrupt if:
                met.bytes != used
                met.entries != (try OldRows::number(database, "SELECT count(*) FROM entries"))
                met.parents != (try OldRows::number(database, "SELECT count(*) FROM parents"))
            channels.len.i64() + 2 * met.entries

        # Read what a store says of itself as it is now. Later changes to the file stay out of sight.
        def begun(database: JournalDatabase) -> OldStore error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try OldRows::command(database, "PRAGMA trusted_schema=OFF")
            try OldRows::command(database, "BEGIN")
            found: OldTotals = try totals(database)
            channels: darray[OldChannel] = try described(database)
            header: darray[u8] =
                name: view[u8] = Magic
                with_word(with_word(with_word(with_word(name.clone(), found.capacity.u64()), found.used.u64()), found.clock.u64()), channels.count.u64())
            OldStore{database: database, channels: channels, totals: found, header: header, pages: 0}

        # Read every page, and put the digest of them all behind the header.
        def sealed(store: mutable OldStore&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            digest: u8[32] = |store|
                progress: mutable Sha256Progress = Sha256::update(Sha256::begin(), store.header[:])
                store.pages <- 1 + try digested(store.database, store.channels[:], store.totals.used, &progress)
                Sha256::finish(progress)
            store.header.extend(digest[:])
