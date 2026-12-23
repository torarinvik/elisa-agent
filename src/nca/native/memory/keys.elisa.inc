"""
Numbers for byte strings, each string under a space of its own: a channel's keys, a scratchpad's names. A number stands
for its string until the string is removed, and is then used again.
"""
include "./pool.elisa.inc"

struct KeyRow:
    space: i64
    first: mutable usize
    count: usize
    held: mutable bool
    # The next row under the same hash, or the next vacant row.
    next: mutable i64

struct KeyTable:
    rows: mutable darray[KeyRow]
    # The first row under each hash.
    heads: mutable darray[i64]
    vacant: mutable i64
    pool: mutable BytePool
    count: mutable usize

module KeyTables:
    public:
        def empty() -> KeyTable can[Memory.Allocate]:
            KeyTable{rows: [], heads: [], vacant: -1, pool: BytePools::empty(), count: 0}

        # The number of a string, or -1.
        def number(table: KeyTable&, space: i64, key: view[u8]) -> i64 can[Abort.Panic]:
            return -1 if table.heads.count == 0
            while row >= 0 |row: i64 = table.heads[slot_of(table, space, key)]| -> row:
                break if table.rows[row].space == space and same(table, row, key)
                row <- table.rows[row].next

        # The string a number stands for.
        def key(table: KeyTable&, row: i64) -> view[u8] can[Abort.Panic]:
            requires row >= 0 and row < table.rows.count
            table.pool.bytes[table.rows[row].first:table.rows[row].first + table.rows[row].count]

        # A number for a string that has none.
        def added(table: mutable KeyTable&, space: i64, key: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            row: i64 = placed(table, KeyRow{space: space, first: BytePools::stored(&table.pool, key), count: key.len, held: false, next: -1})
            table.count <- table.count + 1
            if table.rows.count > table.heads.count:
                spread(table)
            hashed(table, row)
            row

        def removed(table: mutable KeyTable&, row: i64) -> void can[Memory.Allocate, Abort.Panic]:
            requires row >= 0 and row < table.rows.count
            unhashed(table, row)
            table.rows[row].held <- false
            table.rows[row].next <- table.vacant
            table.vacant <- row
            table.count <- table.count - 1
            BytePools::dropped(&table.pool, table.rows[row].count)
            if BytePools::sparse(&table.pool):
                for place in 0..<table.rows.count |table|:
                    if table.rows[place].held:
                        table.rows[place].first <- BytePools::moved(&table.pool, table.rows[place].first, table.rows[place].count)
                BytePools::settled(&table.pool)

    private:
        const FirstHeads: usize = 16

        # Put a row in a vacant place, or in a new one.
        def placed(table: mutable KeyTable&, fresh: KeyRow) -> i64 can[Memory.Allocate, Abort.Panic]:
            row: i64 = table.vacant if table.vacant >= 0 else table.rows.count.i64()
            if table.vacant >= 0:
                table.vacant <- table.rows[row].next
                table.rows[row] <- fresh
            else:
                table.rows.push(fresh)
            row

        def same(table: KeyTable&, row: i64, key: view[u8]) -> bool can[Abort.Panic]:
            at: KeyRow = table.rows[row]
            at.count == key.len and not (any place, byte in key.enumerate() where table.pool.bytes[at.first + place] != byte)

        def slot_of(table: KeyTable&, space: i64, key: view[u8]) -> usize:
            (ctx_hash_u64(ctx_hash_sview(key.sview()) ^ space.u64()) & (table.heads.count.u64() - 1)).usize()

        def slot_at(table: KeyTable&, row: i64) -> usize can[Abort.Panic]:
            at: KeyRow = table.rows[row]
            slot_of(table, at.space, table.pool.bytes[at.first:at.first + at.count])

        # Twice as many hashes, with every string under its own.
        def spread(table: mutable KeyTable&) -> void can[Memory.Allocate, Abort.Panic]:
            table.heads.extend([-1 for _ in 0..<(table.heads.count if table.heads.count > 0 else FirstHeads)])
            for slot in 0..<table.heads.count |table|:
                table.heads[slot] <- -1
            for row in 0..<table.rows.count |table|:
                if table.rows[row].held:
                    hashed(table, row.i64())

        def hashed(table: mutable KeyTable&, row: i64) -> void can[Abort.Panic]:
            slot: usize = slot_at(table, row)
            table.rows[row].held <- true
            table.rows[row].next <- table.heads[slot]
            table.heads[slot] <- row

        def unhashed(table: mutable KeyTable&, row: i64) -> void can[Abort.Panic]:
            slot: usize = slot_at(table, row)
            if table.heads[slot] == row:
                table.heads[slot] <- table.rows[row].next
            else:
                before: i64 =
                    while table.rows[before].next != row |before: i64 = table.heads[slot]| -> before:
                        before <- table.rows[before].next
                table.rows[before].next <- table.rows[row].next
