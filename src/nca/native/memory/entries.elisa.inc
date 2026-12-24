"""
The entries of channels that keep no pages: each by its channel and step, pinned ones past their channel's limit too
(THEORY §64.4), and the newest under each key. An entry has a number, under which its writer keeps the item, and may
have bytes that are kept here.
"""
include "./ledger.elisa.inc"
include "./keys.elisa.inc"

struct EntryDetail:
    # Whether the channel still serves the entry, and whether it is pinned. It is held while either is so.
    served: mutable bool
    pinned: mutable bool
    first: mutable usize
    # The entry's key, or -1, and its neighbours under it.
    key: i64
    older: mutable i64
    newer: mutable i64

struct EntryTable:
    ledger: mutable PageLedger
    details: mutable darray[EntryDetail]
    pool: mutable BytePool
    keys: mutable KeyTable
    # The newest entry under each key.
    newest: mutable darray[i64]

module Entries:
    public:
        def empty() -> EntryTable can[Memory.Allocate]:
            EntryTable{ledger: PageLedgers::empty(), details: [], pool: BytePools::empty(), keys: KeyTables::empty(), newest: []}

        # The number of an entry that is held, or -1.
        def number(table: EntryTable&, channel: i64, step: i64) -> i64 can[Abort.Panic]:
            PageLedgers::held_row(&table.ledger, channel, step)

        def serves(table: EntryTable&, row: i64) -> bool can[Abort.Panic]:
            table.details[row].served

        def item[@r](table: EntryTable& @r, row: i64) -> view[u8] @r can[Abort.Panic]:
            first: usize = table.details[row].first
            table.pool.bytes[first:first + table.ledger.rows[row].size.usize()]

        # Hold an entry that is not held yet, under KEY where it is KEYED.
        def written(table: mutable EntryTable&, channel: i64, step: i64, data: view[u8], keyed: bool, key: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            row: i64 = PageLedgers::hold(&table.ledger, channel, step, data.len.i64())
            if row == table.details.count.i64():
                table.details.push(EntryDetail{served: true, pinned: false, first: 0, key: -1, older: -1, newer: -1})
            table.details[row] <- |table|
                group: i64 = key_of(table, channel, key) if keyed else -1
                EntryDetail{served: true, pinned: false, first: BytePools::stored(&table.pool, data), key: group, older: table.newest[group] if keyed else -1, newer: -1}
            linked(table, row)
            row

        # The step of the newest entry under a key that is still held, or -1.
        def newest(table: EntryTable&, channel: i64, key: view[u8]) -> i64 can[Abort.Panic]:
            group: i64 = KeyTables::number(&table.keys, channel, key)
            table.ledger.rows[table.newest[group]].address if group >= 0 else -1

        def pinned(table: mutable EntryTable&, row: i64) -> void can[Abort.Panic]:
            table.details[row].pinned <- true

        # Stop pinning an entry. Gives whether it is let go.
        def released(table: mutable EntryTable&, row: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if not table.details[row].pinned
            table.details[row].pinned <- false
            gone: bool = not table.details[row].served
            if gone:
                removed(table, row)
            gone

        # The channel no longer serves an entry. Gives whether it is let go.
        def expired(table: mutable EntryTable&, row: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            table.details[row].served <- false
            gone: bool = not table.details[row].pinned
            if gone:
                removed(table, row)
            gone

        # The entries a channel was written from step FIRST to LAST and still serves, oldest first.
        def between(table: EntryTable&, channel: i64, first: i64, last: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            if last - first < table.ledger.held.count:
                for step in first..<(last + 1) |rows: darray[i64] = []| -> rows:
                    row: i64 = number(table, channel, step)
                    if row >= 0 and serves(table, row):
                        rows.push(row)
            else:
                [row for row in PageLedgers::in_order(&table.ledger) if table.ledger.rows[row].channel == channel and serves(table, row) and table.ledger.rows[row].address >= first and table.ledger.rows[row].address <= last]

    private:
        # The number of a channel's key, new if need be.
        def key_of(table: mutable EntryTable&, channel: i64, key: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            known: i64 = KeyTables::number(&table.keys, channel, key)
            known if known >= 0 else new_key(table, channel, key)

        def new_key(table: mutable EntryTable&, channel: i64, key: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            group: i64 = KeyTables::added(&table.keys, channel, key)
            if group == table.newest.count.i64():
                table.newest.push(-1)
            else:
                table.newest[group] <- -1
            group

        # Put an entry after the one that was the newest under its key.
        def linked(table: mutable EntryTable&, row: i64) -> void can[Abort.Panic]:
            detail: EntryDetail = table.details[row]
            if detail.older >= 0:
                table.details[detail.older].newer <- row
            if detail.key >= 0:
                table.newest[detail.key] <- row

        def unlinked(table: mutable EntryTable&, row: i64) -> void can[Memory.Allocate, Abort.Panic]:
            detail: EntryDetail = table.details[row]
            if detail.newer >= 0:
                table.details[detail.newer].older <- detail.older
            if detail.older >= 0:
                table.details[detail.older].newer <- detail.newer
            if detail.key >= 0 and table.newest[detail.key] == row:
                table.newest[detail.key] <- detail.older
                if detail.older < 0:
                    KeyTables::removed(&table.keys, detail.key)

        def removed(table: mutable EntryTable&, row: i64) -> void can[Memory.Allocate, Abort.Panic]:
            unlinked(table, row)
            BytePools::dropped(&table.pool, table.ledger.rows[row].size.usize())
            PageLedgers::leave(&table.ledger, row, 0)
            if BytePools::sparse(&table.pool):
                region scratch(4096):
                    for held in PageLedgers::in_order(&table.ledger) |table|:
                        table.details[held].first <- BytePools::moved(&table.pool, table.details[held].first, table.ledger.rows[held].size.usize())
                BytePools::settled(&table.pool)
