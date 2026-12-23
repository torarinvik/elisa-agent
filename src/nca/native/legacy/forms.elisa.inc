include "./rows.elisa.inc"

# What a file from before channels does not say itself.
struct OldTerms:
    # The channel that its records get.
    channel: view[u8]
    # The highest position that it has ever given a record, also one that is gone since. Its first version did not keep it.
    cursor: i64?

struct OldSource:
    database: JournalDatabase
    # Whether the file lists which record names which as a parent. Otherwise only the records say so.
    indexed: bool

"""
The four versions of the earlier format. Versions 3 and 4 have channels, and version 3 does not say what kind they are.
Versions 1 and 2 have records alone, and only version 2 says how far their positions had come. Each is read as version 4:
what an older file has in other tables, views in memory show in those of version 4. The file stays as it is.
"""
module OldForms:
    private:
        const Latest: i64 = 4
        const Adopted: cstr = "CREATE TEMP TABLE adopted (name TEXT, position INTEGER)"
        const Store: cstr = "CREATE TEMP VIEW store_meta AS SELECT id, capacity, used, 0 AS clock FROM main.memory_meta"
        const Channels: cstr = "CREATE TEMP VIEW channels AS SELECT a.name AS name, a.position AS position, m.used AS used, m.records AS entries, 'records' AS kind FROM temp.adopted a, main.memory_meta m"
        const Entries: cstr = "CREATE TEMP VIEW entries AS SELECT (SELECT name FROM temp.adopted) AS channel, position AS address, encoded, ref, NULL AS key, 0 AS pinned FROM main.memory_records"
        # A channel is of the kind of its entries, and of none while it has none.
        const Kinds: cstr = "CREATE TEMP VIEW channels AS SELECT c.name AS name, c.position AS position, c.used AS used, c.entries AS entries, CASE WHEN e.pages>0 AND e.records>0 THEN 'both' WHEN e.records>0 THEN 'records' WHEN e.pages>0 THEN 'pages' END AS kind FROM main.channels c LEFT JOIN (SELECT channel, count(*)-count(ref) AS pages, count(ref) AS records FROM main.entries GROUP BY channel) e ON e.channel=c.name"

        # What SQLite itself finds wrong with the file.
        def sound(database: JournalDatabase) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            statement: JournalStatement = try OldRows::prepared(database, "PRAGMA integrity_check")
            defer function:
                _ = sqlite3_finalize(statement)
            (try OldRows::next(statement)) and OldRows::bytes(statement, 0)[:].sview() == "ok"

        def adopt(database: JournalDatabase, name: view[u8], position: i64) -> void error[RootError] can[Blocking.IO, Abort.Panic]:
            try OldRows::command(database, Adopted)
            statement: JournalStatement = try OldRows::prepared(database, "INSERT INTO temp.adopted VALUES (?1, ?2)")
            defer function:
                _ = sqlite3_finalize(statement)
            try OldRows::bound(statement, 1, name)
            raise RootError.Corrupt if sqlite3_bind_int64(statement, 2, position) != 0
            _ = try OldRows::next(statement)

        # Whether a file from before channels is of the version that says how far its positions had come.
        def tells_cursor(database: JournalDatabase) -> bool error[RootError] can[Blocking.IO]:
            version: i64 = try OldRows::number(database, "SELECT CASE WHEN count(*)=1 AND max(id)=1 THEN max(version) ELSE -1 END FROM main.memory_meta")
            raise RootError.Unsupported if version != 1 and version != 2
            version == 2

        # The highest position that a file from before channels has given a record.
        def cursor(database: JournalDatabase, given: i64?) -> i64 error[RootError] can[Blocking.IO]:
            if try tells_cursor(database):
                return try OldRows::number(database, "SELECT position FROM main.memory_meta")
            known: i64 = get given else raise RootError.NeedsCursor
            raise RootError.NeedsCursor if known < (try OldRows::number(database, "SELECT coalesce(max(position), 0) FROM main.memory_records"))
            known

        def show_records(database: JournalDatabase, terms: OldTerms) -> void error[RootError] can[Blocking.IO, Abort.Panic]:
            try adopt(database, terms.channel, try cursor(database, terms.cursor))
            try OldRows::command(database, Store)
            try OldRows::command(database, Channels)
            try OldRows::command(database, Entries)

        def show_channels(database: JournalDatabase) -> void error[RootError] can[Blocking.IO]:
            kinds: bool =
                version: i64 = try OldRows::number(database, "SELECT CASE WHEN count(*)=1 AND max(id)=1 THEN max(version) ELSE -1 END FROM main.store_meta")
                raise RootError.Unsupported if version != Latest and version != Latest - 1
                version == Latest
            if not kinds:
                try OldRows::command(database, Kinds)

    public:
        # Show the file in the tables of version 4. A file with other tables than those of its version is refused.
        def shown(database: JournalDatabase, terms: OldTerms) -> OldSource error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            early: bool = (try OldRows::number(database, "SELECT count(*) FROM main.sqlite_schema WHERE type='table' AND name IN ('memory_meta','memory_records')")) == 2
            listed: i64 = try OldRows::number(database, ("SELECT count(*) FROM main.sqlite_schema WHERE type='table' AND name='memory_parents'" if early else "SELECT count(*) FROM main.sqlite_schema WHERE type='table' AND name='parents'"))
            raise RootError.Unsupported if:
                (try OldRows::number(database, "SELECT count(*) FROM main.sqlite_schema WHERE type='table' AND substr(name,1,7)<>'sqlite_'")) - listed != (2 if early else 3)
                not early and (try OldRows::number(database, "SELECT count(*) FROM main.sqlite_schema WHERE type='table' AND name IN ('store_meta','channels','entries')")) != 3
            raise RootError.Corrupt if not (try sound(database))
            if early:
                try show_records(database, terms)
            else:
                try show_channels(database)
            OldSource{database: database, indexed: not early and listed == 1}
