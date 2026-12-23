# The functions of the system's SQLite library that the older stores are read and written with. What includes this links
# with that library.

extern JournalDatabase
extern JournalStatement
extern sqlite3_open_v2(path: cstr, slot: mutable (JournalDatabase?)&, flags: i32, vfs: u8&?) -> i32
extern sqlite3_close(database: JournalDatabase) -> i32
extern sqlite3_busy_timeout(database: JournalDatabase, milliseconds: i32) -> i32
extern sqlite3_exec(database: JournalDatabase, sql: cstr, callback: void&?, context: void&?, message: void&?) -> i32
extern sqlite3_prepare_v2(database: JournalDatabase, sql: cstr, length: i32, slot: mutable (JournalStatement?)&, remainder: void&?) -> i32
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
