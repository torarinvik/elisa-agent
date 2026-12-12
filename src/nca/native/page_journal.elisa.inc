include "std:collections.elisa"
include "./resident_pages.elisa.inc"

extern JournalDatabase
extern JournalStatement
extern sqlite3_open_v2(path: cstr, slot: mutable JournalDatabase?&, flags: i32, vfs: u8&?) -> i32
extern sqlite3_close(database: JournalDatabase) -> i32
extern sqlite3_busy_timeout(database: JournalDatabase, milliseconds: i32) -> i32
extern sqlite3_exec(database: JournalDatabase, sql: cstr, callback: void&?, context: void&?, message: void&?) -> i32
extern sqlite3_prepare_v2(database: JournalDatabase, sql: cstr, length: i32, slot: mutable JournalStatement?&, remainder: void&?) -> i32
extern sqlite3_step(statement: JournalStatement) -> i32
extern sqlite3_reset(statement: JournalStatement) -> i32
extern sqlite3_finalize(statement: JournalStatement) -> i32
extern sqlite3_column_int64(statement: JournalStatement, column: i32) -> i64
extern sqlite3_column_type(statement: JournalStatement, column: i32) -> i32
extern sqlite3_column_blob(statement: JournalStatement, column: i32) -> u8&?
extern sqlite3_column_bytes(statement: JournalStatement, column: i32) -> i32
extern sqlite3_errcode(database: JournalDatabase) -> i32
extern sqlite3_bind_int64(statement: JournalStatement, parameter: i32, value: i64) -> i32
extern sqlite3_bind_text64(statement: JournalStatement, parameter: i32, data: u8&, length: u64, destroy: isize, encoding: u8) -> i32
extern sqlite3_bind_blob64(statement: JournalStatement, parameter: i32, data: u8&, length: u64, destroy: isize) -> i32
extern sqlite3_bind_zeroblob64(statement: JournalStatement, parameter: i32, length: u64) -> i32
extern sqlite3_bind_null(statement: JournalStatement, parameter: i32) -> i32
extern sqlite3_changes(database: JournalDatabase) -> i32
extern sqlite3_get_autocommit(database: JournalDatabase) -> i32

error PageJournalError:
    Database(code: i32)
    IncompatibleStore
    InvalidFrame
    Rewind
    Capacity
    ChannelKind
    InconsistentCharge
    OutputCapacity
    ClockChanged

struct JournalPage:
    address: i64
    encoded: view[u8]
    keyed: bool
    key: view[u8]

struct JournalChannel:
    name: sview
    expires: bool
    cutoff: i64
    pages: darray[JournalPage]

struct JournalFrame:
    clock: i64
    channels: darray[JournalChannel]

struct ChannelState:
    retention: i64
    pending: bool
    encoded: view[u8]

struct WorkingRead:
    clock: i64
    channels: darray[ChannelState]

struct PageReadResult:
    clock: i64
    rows: i64
    bytes: i64

struct CachedPageReadResult:
    clock: i64
    rows: i64
    bytes: i64
    hits: i64
    fetches: i64

module PageJournal:
    private:
        const SqliteOk: i32 = 0
        const SqliteRow: i32 = 100
        const SqliteDone: i32 = 101
        const SqliteReadWrite: i32 = 2
        const SqliteOpenUri: i32 = 64
        const SqliteTransient: isize = -1
        const SqliteUtf8: u8 = 1
        const SqliteBlob: i32 = 4
        const SqliteNoMemory: i32 = 7

        struct Balance:
            bytes: i64
            entries: i64

        struct Snapshot:
            clock: i64
            used: i64
            capacity: i64

        struct FetchedPages:
            rows: darray[i64]
            payload: darray[u8]
            hits: i64
            fetches: i64

        enum JournalInput:
            Frames(values: darray[JournalFrame])
            Packed(names: darray[sview]&, frames: view[i64], groups: view[i64], pages: view[i64], payload: view[u8])
            Steps(names: darray[sview]&, limits: view[i64], sizes: view[i64], payload: view[u8])

        struct Statements:
            expired: JournalStatement
            delete_pages: JournalStatement
            claim: JournalStatement
            count: JournalStatement
            insert_page: JournalStatement

        def checked(status: i32) -> void error[PageJournalError]:
            raise PageJournalError.Database(status) if status != SqliteOk

        def command(database: JournalDatabase, sql: cstr) -> void error[PageJournalError]:
            try checked(sqlite3_exec(database, sql, null, null, null))

        def prepare(database: JournalDatabase, sql: cstr) -> JournalStatement error[PageJournalError]:
            slot: mutable JournalStatement? = null
            try checked(sqlite3_prepare_v2(database, sql, -1, &slot, null))
            get slot else raise PageJournalError.IncompatibleStore

        def done(statement: JournalStatement) -> void error[PageJournalError]:
            status: i32 = sqlite3_step(statement)
            _ = sqlite3_reset(statement)
            raise PageJournalError.Database(status) if status != SqliteDone

        def next_row(statement: JournalStatement) -> bool error[PageJournalError]:
            status: i32 = sqlite3_step(statement)
            raise PageJournalError.Database(status) if status != SqliteRow and status != SqliteDone
            status == SqliteRow

        def row(statement: JournalStatement) -> void error[PageJournalError]:
            raise PageJournalError.IncompatibleStore if not (try next_row(statement))

        def bind_name(statement: JournalStatement, name: sview) -> void error[PageJournalError]:
            try checked(sqlite3_bind_text64(statement, 1, name.data, name.len.u64(), SqliteTransient, SqliteUtf8))

        def bind_bytes(statement: JournalStatement, parameter: i32, bytes: view[u8]) -> void error[PageJournalError] can[Abort.Panic]:
            status: i32 =
                if bytes.len == 0:
                    sqlite3_bind_zeroblob64(statement, parameter, 0)
                else:
                    sqlite3_bind_blob64(statement, parameter, &bytes[0], bytes.len.u64(), SqliteTransient)
            try checked(status)

        def snapshot(database: JournalDatabase) -> Snapshot error[PageJournalError]:
            read: JournalStatement = try prepare(database, "SELECT clock, used, capacity FROM store_meta WHERE id=1 AND version=4 AND typeof(clock)='integer' AND typeof(used)='integer' AND typeof(capacity)='integer' AND clock>=0 AND used>=0 AND used<=capacity")
            defer function:
                _ = sqlite3_finalize(read)
            try row(read)
            Snapshot{clock: sqlite3_column_int64(read, 0), used: sqlite3_column_int64(read, 1), capacity: sqlite3_column_int64(read, 2)}

        def count(statement: JournalStatement, name: sview, bytes: i64, entries: i64, position: i64) -> void error[PageJournalError]:
            try bind_name(statement, name)
            try checked(sqlite3_bind_int64(statement, 2, bytes))
            try checked(sqlite3_bind_int64(statement, 3, entries))
            try checked(sqlite3_bind_int64(statement, 4, position))
            try done(statement)

        def forget(database: JournalDatabase, statements: Statements, name: sview, cutoff: i64, used: i64) -> i64 error[PageJournalError]:
            freed: Balance =
                query: JournalStatement = statements.expired
                defer block:
                    _ = sqlite3_reset(query)
                try bind_name(query, name)
                try checked(sqlite3_bind_int64(query, 2, cutoff))
                try row(query)
                Balance{bytes: sqlite3_column_int64(query, 0), entries: sqlite3_column_int64(query, 1)}
            return used if freed.entries == 0
            raise PageJournalError.InconsistentCharge if freed.bytes < 0 or freed.bytes > used
            try bind_name(statements.delete_pages, name)
            try checked(sqlite3_bind_int64(statements.delete_pages, 2, cutoff))
            try done(statements.delete_pages)
            try count(statements.count, name, -freed.bytes, -freed.entries, 0)
            raise PageJournalError.InconsistentCharge if sqlite3_changes(database) != 1
            used - freed.bytes

        def insert(statement: JournalStatement, name: sview, page: JournalPage) -> void error[PageJournalError] can[Abort.Panic]:
            try bind_name(statement, name)
            try checked(sqlite3_bind_int64(statement, 2, page.address))
            try bind_bytes(statement, 3, page.encoded)
            if page.keyed:
                try bind_bytes(statement, 4, page.key)
            else:
                try checked(sqlite3_bind_null(statement, 4))
            try done(statement)

        def admit(database: JournalDatabase, statements: Statements, channel: JournalChannel, room: i64) -> i64 error[PageJournalError] can[Abort.Panic]:
            return 0 if channel.pages.count == 0
            try bind_name(statements.claim, channel.name)
            try done(statements.claim)
            raise PageJournalError.ChannelKind if sqlite3_changes(database) != 1
            charged, entries, position =
                for page in channel.pages |charged: mutable i64 = 0, entries: mutable i64 = 0, position: mutable i64 = channel.pages[0].address| -> (charged, entries, position):
                    if not channel.expires or page.address >= channel.cutoff:
                        charged <- |entries, position|
                            key_size: i64 = page.key.len.i64() if page.keyed else 0
                            raise PageJournalError.Capacity if page.encoded.len.i64() > room - charged or key_size > room - charged - page.encoded.len.i64()
                            try insert(statements.insert_page, channel.name, page)
                            entries += 1
                            position <- page.address if page.address > position
                            charged + page.encoded.len.i64() + key_size
            try count(statements.count, channel.name, charged, entries, position)
            raise PageJournalError.InconsistentCharge if sqlite3_changes(database) != 1
            charged

        def advance(database: JournalDatabase, statements: Statements, frame: JournalFrame, current: Snapshot) -> Snapshot error[PageJournalError] can[Abort.Panic, Memory.Allocate]:
            raise PageJournalError.Rewind if frame.clock < current.clock
            used: i64 =
                expired: i64 =
                    for channel in frame.channels |used: mutable i64 = current.used, names: mutable set[sview] = {}| -> used:
                        raise PageJournalError.InvalidFrame if channel.name in names
                        names <- names.add(channel.name)
                        used <- try forget(database, statements, channel.name, channel.cutoff, used) if channel.expires
                for channel in frame.channels |used: mutable i64 = expired| -> used:
                    used += try admit(database, statements, channel, current.capacity - used)
            Snapshot{clock: frame.clock, used: used, capacity: current.capacity}

        def apply_frames(database: JournalDatabase, source: JournalInput, initial: Snapshot) -> i64 error[PageJournalError] can[Abort.Panic, Memory.Allocate]:
            final: Snapshot =
                expired: JournalStatement = try prepare(database, "SELECT COALESCE(SUM(LENGTH(encoded) + COALESCE(LENGTH(key), 0)), 0), COUNT(*) FROM entries WHERE channel=?1 AND address<?2 AND pinned=0 AND ref IS NULL")
                defer block:
                    _ = sqlite3_finalize(expired)
                delete_pages: JournalStatement = try prepare(database, "DELETE FROM entries WHERE channel=?1 AND address<?2 AND pinned=0 AND ref IS NULL")
                defer block:
                    _ = sqlite3_finalize(delete_pages)
                claim: JournalStatement = try prepare(database, "INSERT INTO channels VALUES (?1, 0, 0, 0, 'pages') ON CONFLICT(name) DO UPDATE SET kind='pages' WHERE kind IS NULL OR kind='pages'")
                defer block:
                    _ = sqlite3_finalize(claim)
                change: JournalStatement = try prepare(database, "UPDATE channels SET used=used+?2, entries=entries+?3, position=MAX(position, ?4) WHERE name=?1 AND used+?2>=0 AND entries+?3>=0")
                defer block:
                    _ = sqlite3_finalize(change)
                add_page: JournalStatement = try prepare(database, "INSERT INTO entries (channel, address, encoded, key) VALUES (?1, ?2, ?3, ?4)")
                defer block:
                    _ = sqlite3_finalize(add_page)
                statements: Statements = Statements{expired: expired, delete_pages: delete_pages, claim: claim, count: change, insert_page: add_page}
                match source:
                    JournalInput.Frames(values):
                        for frame in values |current: mutable Snapshot = initial| -> current:
                            region frame_storage:
                                current <- try advance(database, statements, frame, current)
                    JournalInput.Packed(names, frames, groups, pages, payload):
                        try apply_packed(database, statements, initial, names, frames, groups, pages, payload)
                    JournalInput.Steps(names, limits, sizes, payload):
                        try apply_steps(database, statements, initial, names, limits, sizes, payload)
            _ =
                update: JournalStatement = try prepare(database, "UPDATE store_meta SET clock=?1, used=?2 WHERE id=1")
                defer block:
                    _ = sqlite3_finalize(update)
                try checked(sqlite3_bind_int64(update, 1, final.clock))
                try checked(sqlite3_bind_int64(update, 2, final.used))
                try done(update)
            final.clock

        def open_database(path: cstr) -> JournalDatabase error[PageJournalError]:
            slot: mutable JournalDatabase? = null
            status: i32 = sqlite3_open_v2(path, &slot, SqliteReadWrite | SqliteOpenUri, null)
            if status == SqliteOk:
                get slot else raise PageJournalError.IncompatibleStore
            else:
                if slot is failed:
                    _ = sqlite3_close(failed)
                raise PageJournalError.Database(status)

        # One pair of byte sizes per paged channel per step. A negative
        # one denotes absence, so zero is a present empty value or key.
        def validate_steps(start: i64, names: darray[sview]&, limits: view[i64], sizes: view[i64], payload: view[u8]) -> void error[PageJournalError] can[Abort.Panic]:
            raise PageJournalError.InvalidFrame if start < 0 or names.count == 0 or names.count != limits.len
            raise PageJournalError.InvalidFrame if sizes.len % 2 != 0 or sizes.len / 2 % names.count != 0
            raise PageJournalError.InvalidFrame if sizes.len.i64() / 2 / names.count.i64() > 9223372036854775807 - start
            raise PageJournalError.InvalidFrame if any limit in limits where limit < 0
            remaining: i64 =
                for index in 0..<(sizes.len.i64() / 2) |room: mutable i64 = payload.len.i64()| -> room:
                    room <-
                        size: i64 = sizes[2 * index]
                        key: i64 = sizes[2 * index + 1]
                        raise PageJournalError.InvalidFrame if size < -1 or key < -1 or (size == -1 and key != -1)
                        if size == -1:
                            room
                        else:
                            raise PageJournalError.InvalidFrame if size > room or key > room - size
                            room - size - (key if key >= 0 else 0)
            raise PageJournalError.InvalidFrame if remaining != 0

        def apply_steps(database: JournalDatabase, statements: Statements, initial: Snapshot, names: darray[sview]&, limits: view[i64], sizes: view[i64], payload: view[u8]) -> Snapshot error[PageJournalError] can[Abort.Panic, Memory.Allocate]:
            for step in 0..<(sizes.len.i64() / 2 / names.count.i64()) |current: mutable Snapshot = initial, cursor: mutable i64 = 0| -> current:
                region step_storage:
                    frame: JournalFrame = |cursor|
                        clock: i64 = current.clock + 1
                        channels: darray[JournalChannel] = |cursor|
                            for index, limit in limits.enumerate() |changes: mutable darray[JournalChannel] = [], cursor| -> changes:
                                pages: darray[JournalPage] = |cursor|
                                    size, key =
                                        pair: i64 = 2 * (step * names.count.i64() + index.i64())
                                        (sizes[pair], sizes[pair + 1])
                                    if size == -1:
                                        []
                                    else:
                                        first: i64 = cursor
                                        cursor += size + (key if key >= 0 else 0)
                                        [JournalPage{address: clock - 1, encoded: payload[first:first + size], keyed: key >= 0, key: payload[first + size:cursor]}]
                                changes.push(JournalChannel{name: names[index], expires: limit > 0, cutoff: clock - limit + 1 if limit > 0 else 0, pages: pages})
                        JournalFrame{clock: clock, channels: channels}
                    current <- try advance(database, statements, frame, current)

        def byte_end(pages: view[i64], page: i64) -> i64 can[Abort.Panic]:
            requires page >= 0 and page < pages.len.i64() / 3
            stop: i64 = pages[3 * page + 2]
            pages[3 * page + 1] if stop == -1 else stop

        # validate_packed has established monotone offsets and valid channel
        # indices for the borrowed input before any transaction starts.
        def decode_pages(pages: view[i64], payload: view[u8], start: i64, end: i64) -> darray[JournalPage] can[Abort.Panic, Memory.Allocate]:
            for page in start..<end |writes: mutable darray[JournalPage] = []| -> writes:
                value: JournalPage =
                    first: i64 = byte_end(pages, page - 1) if page > 0 else 0
                    encoded_end: i64 = pages[3 * page + 1]
                    stop: i64 = byte_end(pages, page)
                    JournalPage{address: pages[3 * page], encoded: payload[first:encoded_end], keyed: pages[3 * page + 2] != -1, key: payload[encoded_end:stop]}
                writes.push(value)

        def decode_channels(names: darray[sview]&, groups: view[i64], pages: view[i64], payload: view[u8], start: i64, end: i64) -> darray[JournalChannel] can[Abort.Panic, Memory.Allocate]:
            for group in start..<end |changes: mutable darray[JournalChannel] = []| -> changes:
                channel: JournalChannel =
                    name: i64 = groups[4 * group]
                    expires: i64 = groups[4 * group + 1]
                    writes: darray[JournalPage] =
                        first: i64 = groups[4 * group - 1] if group > 0 else 0
                        decode_pages(pages, payload, first, groups[4 * group + 3])
                    JournalChannel{name: names[name], expires: expires == 1, cutoff: groups[4 * group + 2], pages: writes}
                changes.push(channel)

        # Frame rows carry (clock, group end). Group rows carry (name index,
        # expiry flag, cutoff, page end). Page rows carry (address, encoded
        # end, key end). A key end of -1 encodes SQL NULL. The other ends are
        # exclusive, in a single contiguous payload. Input views are borrowed.
        def validate_packed(names: darray[sview]&, frames: view[i64], groups: view[i64], pages: view[i64], payload: view[u8]) -> void error[PageJournalError] can[Abort.Panic]:
            raise PageJournalError.InvalidFrame if frames.len % 2 != 0 or groups.len % 4 != 0 or pages.len % 3 != 0
            raise PageJournalError.InvalidFrame if (frames[frames.len - 1] if frames.len > 0 else 0) != groups.len.i64() / 4
            raise PageJournalError.InvalidFrame if (groups[groups.len - 1] if groups.len > 0 else 0) != pages.len.i64() / 3
            for index in 0..<(frames.len.i64() / 2):
                raise PageJournalError.InvalidFrame if frames[2 * index + 1] < (frames[2 * index - 1] if index > 0 else 0)
            for index in 0..<(groups.len.i64() / 4):
                raise PageJournalError.InvalidFrame if groups[4 * index] < 0 or groups[4 * index] >= names.count
                raise PageJournalError.InvalidFrame if groups[4 * index + 1] != 0 and groups[4 * index + 1] != 1
                raise PageJournalError.InvalidFrame if groups[4 * index + 3] < (groups[4 * index - 1] if index > 0 else 0)
            consumed: i64 =
                for page in 0..<(pages.len.i64() / 3) |previous: mutable i64 = 0| -> previous:
                    previous <-
                        stop: i64 = byte_end(pages, page)
                        raise PageJournalError.InvalidFrame if pages[3 * page + 1] < previous or stop < pages[3 * page + 1]
                        stop
            raise PageJournalError.InvalidFrame if consumed != payload.len.i64()

        def apply_packed(database: JournalDatabase, statements: Statements, initial: Snapshot, names: darray[sview]&, frames: view[i64], groups: view[i64], pages: view[i64], payload: view[u8]) -> Snapshot error[PageJournalError] can[Abort.Panic, Memory.Allocate]:
            for frame in 0..<(frames.len.i64() / 2) |current: mutable Snapshot = initial| -> current:
                region frame_storage:
                    changes: darray[JournalChannel] =
                        first: i64 = frames[2 * frame - 1] if frame > 0 else 0
                        decode_channels(names, groups, pages, payload, first, frames[2 * frame + 1])
                    current <- try advance(database, statements, JournalFrame{clock: frames[2 * frame], channels: changes}, current)

        def find_range(statement: JournalStatement, name: sview, first: i64, last: i64) -> void error[PageJournalError]:
            try bind_name(statement, name)
            try checked(sqlite3_bind_int64(statement, 2, first))
            try checked(sqlite3_bind_int64(statement, 3, last))

        def append_blob(database: JournalDatabase, statement: JournalStatement, payload: mutable darray[u8], byte_capacity: usize) -> darray[u8] error[PageJournalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise PageJournalError.IncompatibleStore if sqlite3_column_type(statement, 1) != SqliteBlob
            size: usize = sqlite3_column_bytes(statement, 1).usize()
            raise PageJournalError.OutputCapacity if size > byte_capacity - payload.count
            if size == 0:
                raise PageJournalError.Database(SqliteNoMemory) if sqlite3_errcode(database) == SqliteNoMemory
                payload
            else:
                _ = |payload|
                    bytes: u8& = get sqlite3_column_blob(statement, 1) else raise PageJournalError.Database(SqliteNoMemory)
                    first: usize = payload.count
                    payload.resize(first + size)
                    # SQLite owns this borrow until the next step or reset.
                    memcpy((&payload[first]).cast[mutable void&], bytes.cast[void&], size)
                payload

        def reuse_bytes(payload: mutable darray[u8], span: PageSpan, capacity: usize) -> darray[u8] error[PageJournalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires span.end >= span.first and span.end <= payload.count
            length: usize = span.end - span.first
            raise PageJournalError.OutputCapacity if length > capacity - payload.count
            if length == 0:
                payload
            else:
                _ = |payload|
                    first: usize = payload.count
                    payload.resize(first + length)
                    memcpy((&payload[first]).cast[mutable void&], (&payload[span.first]).cast[void&], length)
                payload

        def range_cursor(database: JournalDatabase) -> JournalStatement error[PageJournalError]:
            try prepare(database, "SELECT address, encoded FROM entries WHERE channel=?1 AND ref IS NULL AND address BETWEEN ?2 AND ?3 ORDER BY address")

        def fetch(database: JournalDatabase, names: darray[sview]&, ranges: view[i64], row_cells: usize, byte_capacity: usize) -> FetchedPages error[PageJournalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            statement: JournalStatement = try range_cursor(database)
            defer function:
                _ = sqlite3_finalize(statement)
            for request in 0..<(ranges.len.i64() / 3) |rows: mutable darray[i64] = [], payload: mutable darray[u8] = []| -> FetchedPages{rows: rows, payload: payload, hits: 0, fetches: ranges.len.i64() / 3}:
                _ =
                    index: i64 = ranges[3 * request]
                    raise PageJournalError.InvalidFrame if index < 0 or index >= names.count
                    try find_range(statement, names[index], ranges[3 * request + 1], ranges[3 * request + 2])
                while try next_row(statement) |rows, payload|:
                    raise PageJournalError.OutputCapacity if row_cells - rows.count < 3
                    payload <- try append_blob(database, statement, payload, byte_capacity)
                    rows.push(request)
                    rows.push(sqlite3_column_int64(statement, 0))
                    rows.push(payload.count.i64())
                try checked(sqlite3_reset(statement))

        def visible(memory: WorkingRead&, page: PageAddress, statement: JournalStatement) -> bool can[Abort.Panic]:
            return true if memory.clock < 0
            limit: i64 = memory.channels[page.channel].retention
            (page.address <= memory.clock and (limit == 0 or page.address > memory.clock - limit)) or sqlite3_column_int64(statement, 2) == 1

        def fetch_points(database: JournalDatabase, memory: WorkingRead&, names: darray[sview]&, points: view[i64], row_cells: usize, byte_capacity: usize, budget: ResidentBudget) -> FetchedPages error[PageJournalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            statement: JournalStatement = try prepare(database, "SELECT address, encoded, pinned FROM entries WHERE channel=?1 AND address=?2 AND ref IS NULL")
            defer function:
                _ = sqlite3_finalize(statement)
            for request in 0..<(points.len.i64() / 2) |rows: mutable darray[i64] = [], payload: mutable darray[u8] = [], cache: mutable ResidentPages = PageResidency::empty(), hits: mutable i64 = 0| -> FetchedPages{rows: rows, payload: payload, hits: hits, fetches: points.len.i64() / 2 - hits}:
                page: PageAddress = PageAddress{channel: points[2 * request], address: points[2 * request + 1]}
                raise PageJournalError.InvalidFrame if page.channel < 0 or page.channel >= names.count
                found: bool = |cache, payload, hits|
                    if memory.clock >= 0 and page.address == memory.clock and memory.channels[page.channel].pending:
                        _ = |payload|
                            encoded: view[u8] = memory.channels[page.channel].encoded
                            raise PageJournalError.OutputCapacity if encoded.len > byte_capacity - payload.count
                            payload.extend(encoded)
                        hits += 1
                        true
                    elif PageResidency::touch(cache, page) is span:
                        payload <- try reuse_bytes(payload, span, byte_capacity)
                        hits += 1
                        true
                    else:
                        try bind_name(statement, names[page.channel])
                        try checked(sqlite3_bind_int64(statement, 2, page.address))
                        defer block:
                            _ = sqlite3_reset(statement)
                        if (try next_row(statement)) and visible(memory, page, statement):
                            cache <- |payload, cache|
                                first: usize = payload.count
                                payload <- try append_blob(database, statement, payload, byte_capacity)
                                PageResidency::remember(cache, page, PageSpan{first: first, end: payload.count}, budget) can Global{Read,Write}
                            true
                        else:
                            false
                if found:
                    raise PageJournalError.OutputCapacity if row_cells - rows.count < 3
                    rows.push(request)
                    rows.push(page.address)
                    rows.push(payload.count.i64())

        def open_reader(path: cstr) -> JournalDatabase error[PageJournalError]:
            database: JournalDatabase = try open_database(path)
            status: i32 =
                timeout: i32 = sqlite3_busy_timeout(database, 5000)
                # Reopening a WAL file can require recreating its companion files.
                sqlite3_exec(database, "PRAGMA query_only=ON; BEGIN", null, null, null) if timeout == SqliteOk else timeout
            if status == SqliteOk:
                database
            else:
                _ = sqlite3_close(database)
                raise PageJournalError.Database(status)

        def publish(result: FetchedPages, rows: mutable view[i64], payload: mutable view[u8]) -> void can[Abort.Panic, Unsafe.PointerCast]:
            for index, cell in result.rows[0:result.rows.count].enumerate() |rows|:
                rows[index] <- cell
            if result.payload.count > 0:
                _ = memcpy((&payload[0]).cast[mutable void&], (&result.payload[0]).cast[void&], result.payload.count)

        def commit(path: cstr, source: JournalInput, expected: i64) -> i64 error[PageJournalError] can[Abort.Panic, Memory.Allocate]:
            database: JournalDatabase = try open_database(path)
            defer function:
                _ = sqlite3_close(database)
            try checked(sqlite3_busy_timeout(database, 5000))
            try command(database, "PRAGMA synchronous=FULL")
            try command(database, "BEGIN IMMEDIATE")
            defer function:
                if sqlite3_get_autocommit(database) == 0:
                    _ = sqlite3_exec(database, "ROLLBACK", null, null, null)
            clock: i64 =
                initial: Snapshot = try snapshot(database)
                raise PageJournalError.ClockChanged if expected >= 0 and expected != initial.clock
                try apply_frames(database, source, initial)
            try command(database, "COMMIT")
            clock

        def read_points(path: cstr, memory: WorkingRead&, names: darray[sview]&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8], budget: ResidentBudget) -> CachedPageReadResult error[PageJournalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            raise PageJournalError.InvalidFrame if rows.len % 3 != 0 or points.len % 2 != 0 or budget.bytes < 0 or budget.entries < 0
            _ =
                for name in names[0:names.count] |seen: mutable set[sview] = {}| -> seen:
                    raise PageJournalError.InvalidFrame if name in seen
                    seen <- seen.add(name)
            result, clock =
                database: JournalDatabase = try open_reader(path)
                defer block:
                    _ = sqlite3_close(database)
                clock: i64 = (try snapshot(database)).clock
                raise PageJournalError.ClockChanged if memory.clock >= 0 and memory.clock != clock
                fetched: FetchedPages = try fetch_points(database, memory, names, points, rows.len, payload.len, budget) can Global{Read,Write}
                try command(database, "COMMIT")
                (fetched, clock)
            publish(result, rows, payload)
            CachedPageReadResult{clock: clock, rows: result.rows.count.i64() / 3, bytes: result.payload.count.i64(), hits: result.hits, fetches: result.fetches}

    public:
        # Disjoint outputs receive (request index, address, payload end)
        # triples and concatenated BLOBs from one SQLite snapshot.
        def read_into(path: cstr, names: darray[sview]&, ranges: view[i64], rows: mutable view[i64], payload: mutable view[u8]) -> PageReadResult error[PageJournalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise PageJournalError.InvalidFrame if rows.len % 3 != 0 or ranges.len % 3 != 0
            result, clock =
                database: JournalDatabase = try open_reader(path)
                defer block:
                    _ = sqlite3_close(database)
                clock: i64 = (try snapshot(database)).clock
                fetched: FetchedPages = try fetch(database, names, ranges, rows.len, payload.len)
                try command(database, "COMMIT")
                (fetched, clock)
            publish(result, rows, payload)
            PageReadResult{clock: clock, rows: result.rows.count.i64() / 3, bytes: result.payload.count.i64()}

        # Point reads use (channel index, address) pairs. Residency starts
        # empty and belongs to this snapshot alone.
        def read_cached_into(path: cstr, names: darray[sview]&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8], budget: ResidentBudget) -> CachedPageReadResult error[PageJournalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            memory: WorkingRead = WorkingRead{clock: -1, channels: []}
            try read_points(path, &memory, names, points, rows, payload, budget) can Global{Read,Write}

        def read_working_into(path: cstr, memory: WorkingRead&, names: darray[sview]&, points: view[i64], rows: mutable view[i64], payload: mutable view[u8], budget: ResidentBudget) -> CachedPageReadResult error[PageJournalError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Global.Read, Global.Write]:
            raise PageJournalError.InvalidFrame if memory.clock < 0 or memory.channels.count != names.count
            raise PageJournalError.InvalidFrame if any channel in memory.channels where channel.retention < 0
            try read_points(path, memory, names, points, rows, payload, budget) can Global{Read,Write}

        def write_encoded(path: cstr, names: darray[sview]&, frames: view[i64], groups: view[i64], pages: view[i64], payload: view[u8]) -> i64 error[PageJournalError] can[Abort.Panic, Memory.Allocate]:
            try validate_packed(names, frames, groups, pages, payload)
            try commit(path, JournalInput.Packed(names, frames, groups, pages, payload), -1)

        # Apply all frames to an existing store in one writer transaction.
        def write(path: cstr, frames: darray[JournalFrame]) -> i64 error[PageJournalError] can[Abort.Panic, Memory.Allocate]:
            try commit(path, JournalInput.Frames(frames), -1)

        def advance_encoded(path: cstr, start: i64, names: darray[sview]&, limits: view[i64], sizes: view[i64], payload: view[u8]) -> i64 error[PageJournalError] can[Abort.Panic, Memory.Allocate]:
            try validate_steps(start, names, limits, sizes, payload)
            try commit(path, JournalInput.Steps(names, limits, sizes, payload), start)
