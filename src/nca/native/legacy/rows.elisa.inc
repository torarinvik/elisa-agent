include "../storage/sqlite.elisa.inc"
include "../storage/roots.elisa.inc"

# A database that is only read. Whatever keeps it from being read as it should is damage.
module OldRows:
    private:
        const Ok: i32 = 0
        const Row: i32 = 100
        const Done: i32 = 101
        const ReadOnly: i32 = 1
        const Uri: i32 = 64
        const Transient: isize = -1
        const Utf8: u8 = 1

    public:
        const Integer: i32 = 1
        const Text: i32 = 3
        const Blob: i32 = 4
        const Null: i32 = 5

        # Open the database that a URI names.
        def opened(uri: cstr) -> JournalDatabase error[RootError] can[Blocking.IO]:
            slot: mutable JournalDatabase? = null
            if sqlite3_open_v2(uri, &slot, ReadOnly | Uri, null) != Ok:
                if slot is failed:
                    _ = sqlite3_close(failed)
                raise RootError.Storage
            get slot else raise RootError.Storage

        def command(database: JournalDatabase, sql: cstr) -> void error[RootError] can[Blocking.IO]:
            raise RootError.Corrupt if sqlite3_exec(database, sql, null, null, null) != Ok

        def prepared(database: JournalDatabase, sql: cstr) -> JournalStatement error[RootError] can[Blocking.IO]:
            slot: mutable JournalStatement? = null
            raise RootError.Corrupt if sqlite3_prepare_v2(database, sql, -1, &slot, null) != Ok
            get slot else raise RootError.Corrupt

        def bound(statement: JournalStatement, parameter: i32, text: view[u8]) -> void error[RootError] can[Abort.Panic]:
            empty: sview = ""
            raise RootError.Corrupt if sqlite3_bind_text64(statement, parameter, (&text[0] if text.len != 0 else empty.data), text.len.u64(), Transient, Utf8) != Ok

        def next(statement: JournalStatement) -> bool error[RootError] can[Blocking.IO]:
            status: i32 = sqlite3_step(statement)
            raise RootError.Corrupt if status != Row and status != Done
            status == Row

        # A number that counts or numbers something, and so is not negative.
        def natural(statement: JournalStatement, column: i32) -> i64 error[RootError]:
            raise RootError.Corrupt if sqlite3_column_type(statement, column) != Integer or sqlite3_column_int64(statement, column) < 0
            sqlite3_column_int64(statement, column)

        # The bytes of a text or a blob.
        def bytes(statement: JournalStatement, column: i32) -> darray[u8] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            result: mutable darray[u8] = [0 for _ in 0..<sqlite3_column_bytes(statement, column)]
            if sqlite3_column_blob(statement, column) is present:
                # SQLite owns these bytes until the next step.
                memcpy((&result[0]).cast[mutable void&], present.cast[void&], result.count) if result.count != 0
            result

        # The one number that a question has for its answer.
        def number(database: JournalDatabase, sql: cstr) -> i64 error[RootError] can[Blocking.IO]:
            statement: JournalStatement = try prepared(database, sql)
            defer function:
                _ = sqlite3_finalize(statement)
            raise RootError.Corrupt if not (try next(statement))
            sqlite3_column_int64(statement, 0)
