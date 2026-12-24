"""
Numbers for byte strings, each string under a space of its own: a channel's keys, a scratchpad's names. A number stands
for its string until the string is removed, and is then used again.
"""
include "./pool.elisa.inc"

struct KeyRow:
    space: i64
    # Of the space and the string, so that neither growing nor most comparisons read the string again.
    hash: u64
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
            searched(table, space, hash_of(space, key), key)

        # The string a number stands for.
        def key[@r](table: KeyTable& @r, row: i64) -> view[u8] @r can[Abort.Panic]:
            requires row >= 0 and row < table.rows.count
            table.pool.bytes[table.rows[row].first:table.rows[row].first + table.rows[row].count]

        # A number for a string that has none.
        def added(table: mutable KeyTable&, space: i64, key: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            put(table, space, hash_of(space, key), key)

        # The number of a string, which gets one if it has none.
        def entered(table: mutable KeyTable&, space: i64, key: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            hash: u64 = hash_of(space, key)
            known: i64 = searched(table, space, hash, key)
            known if known >= 0 else put(table, space, hash, key)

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

        def searched(table: KeyTable&, space: i64, hash: u64, key: view[u8]) -> i64 can[Abort.Panic]:
            return -1 if table.heads.count == 0
            while row >= 0 |row: i64 = table.heads[slot_of(table, hash)]| -> row:
                break if table.rows[row].hash == hash and table.rows[row].space == space and same(table, row, key)
                row <- table.rows[row].next

        def put(table: mutable KeyTable&, space: i64, hash: u64, key: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            row: i64 = placed(table, KeyRow{space: space, hash: hash, first: BytePools::stored(&table.pool, key), count: key.len, held: false, next: -1})
            table.count <- table.count + 1
            if table.rows.count > table.heads.count:
                spread(table)
            hashed(table, row)
            row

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
            table.pool.bytes[at.first:at.first + at.count].sview() == key.sview()

        def hash_of(space: i64, key: view[u8]) -> u64:
            ctx_hash_u64(ctx_hash_sview(key.sview()) ^ space.u64())

        def slot_of(table: KeyTable&, hash: u64) -> usize:
            (hash & (table.heads.count.u64() - 1)).usize()

        # Twice as many hashes, with every string under its own.
        def spread(table: mutable KeyTable&) -> void can[Memory.Allocate, Abort.Panic]:
            table.heads.extend([-1 for _ in 0..<(table.heads.count if table.heads.count > 0 else FirstHeads)])
            table.heads[:] <- [-1 for _ in table.heads]
            for row in 0..<table.rows.count |table|:
                if table.rows[row].held:
                    hashed(table, row.i64())

        def hashed(table: mutable KeyTable&, row: i64) -> void can[Abort.Panic]:
            slot: usize = slot_of(table, table.rows[row].hash)
            table.rows[row].held <- true
            table.rows[row].next <- table.heads[slot]
            table.heads[slot] <- row

        def unhashed(table: mutable KeyTable&, row: i64) -> void can[Abort.Panic]:
            slot: usize = slot_of(table, table.rows[row].hash)
            if table.heads[slot] == row:
                table.heads[slot] <- table.rows[row].next
            else:
                before: i64 =
                    while table.rows[before].next != row |before: i64 = table.heads[slot]| -> before:
                        before <- table.rows[before].next
                table.rows[before].next <- table.rows[row].next
