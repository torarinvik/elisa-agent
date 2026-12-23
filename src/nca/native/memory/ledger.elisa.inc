"""
Which pages are held in memory, in the order they were last touched, and how each was used (THEORY §85.3). Of pages let
go, the use of the latest ones is recalled, so a page that comes back goes on from its own past. The rows live in flat
arrays and are used again, so a ledger takes room for the most pages it ever held and no more.
"""
include "./pool.elisa.inc"

# How many of a page's latest reads its use recalls.
const RecalledReads: usize = 4

# A page's own past: the step it was written at, how often it was read, and its latest reads, the newest first.
struct PageUse:
    written: i64
    reads: i64
    recalled: i64
    # `RecalledReads` of them. A Python class can only hold an array whose length is a literal.
    last: i64[4]

# A page by its channel and step.
struct ReadPage:
    channel: i64
    address: i64

# Which order a row is in.
const enum LedgerPlace of u8:
    Vacant = 0
    Held = 1
    Gone = 2

struct LedgerRow:
    channel: i64
    address: i64
    size: mutable i64
    use: mutable PageUse
    place: mutable LedgerPlace
    # Neighbours in the row's order, or the next vacant row.
    earlier: mutable i64
    later: mutable i64
    # The next row under the same hash.
    collision: mutable i64

struct RowOrder:
    first: mutable i64
    last: mutable i64
    count: mutable i64

struct PageLedger:
    rows: mutable darray[LedgerRow]
    # The first row under each hash.
    heads: mutable darray[i64]
    vacant: mutable i64
    held: mutable RowOrder
    gone: mutable RowOrder
    # What the held pages take.
    bytes: mutable i64

# What a cache may hold. -1 is no limit. Each time pages leave, SPARE of the budget is freed beyond it.
struct CacheLimits:
    bytes: i64
    entries: i64
    spare: f64
    # Of how many pages that left the use is recalled.
    history: i64

module PageUses:
    public:
        def written_at(step: i64) -> PageUse:
            PageUse{written: step, reads: 0, recalled: 0, last: []}

        def read_at(use: PageUse, step: i64) -> PageUse can[Abort.Panic]:
            for place in 1..<RecalledReads |last: i64[RecalledReads] = []| -> PageUse{written: use.written, reads: use.reads + 1, recalled: use.recalled + 1 if use.recalled < RecalledReads.i64() else use.recalled, last: last}:
                last[0] <- step
                last[place] <- use.last[place - 1]

        def read_last_at(use: PageUse, step: i64) -> bool can[Abort.Panic]:
            use.recalled > 0 and use.last[0] == step

        # The step of the latest read, or of the writing where there was none.
        def touched(use: PageUse) -> i64 can[Abort.Panic]:
            use.last[0] if use.recalled > 0 else use.written

module PageLedgers:
    public:
        def empty() -> PageLedger can[Memory.Allocate]:
            PageLedger{rows: [], heads: [], vacant: -1, held: RowOrder{first: -1, last: -1, count: 0}, gone: RowOrder{first: -1, last: -1, count: 0}, bytes: 0}

        # Forget every page. The arrays keep their room.
        def cleared(ledger: mutable PageLedger&) -> void can[Abort.Panic]:
            ledger.rows.clear()
            for slot in 0..<ledger.heads.count |ledger|:
                ledger.heads[slot] <- -1
            ledger.vacant <- -1
            ledger.held <- RowOrder{first: -1, last: -1, count: 0}
            ledger.gone <- RowOrder{first: -1, last: -1, count: 0}
            ledger.bytes <- 0

        # The row of a held page, or -1.
        def held_row(ledger: PageLedger&, channel: i64, address: i64) -> i64 can[Abort.Panic]:
            row: i64 = found(ledger, channel, address)
            row if row >= 0 and ledger.rows[row].place == LedgerPlace.Held else -1

        # The row of a page that is held or whose use is recalled, or -1.
        def known_row(ledger: PageLedger&, channel: i64, address: i64) -> i64 can[Abort.Panic]:
            found(ledger, channel, address)

        # Hold a page that is not held, as the one touched last, and give its row. One whose use is recalled goes on
        # from it, and any other was written at its address.
        def hold(ledger: mutable PageLedger&, channel: i64, address: i64, size: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires size >= 0
            row: i64 = |ledger|
                known: i64 = found(ledger, channel, address)
                if known >= 0:
                    unlinked(ledger, known)
                    known
                else:
                    added(ledger, channel, address)
            ledger.rows[row].size <- size
            ledger.bytes <- ledger.bytes + size
            linked(ledger, row, LedgerPlace.Held)
            row

        # Read a held page at a step.
        def read(ledger: mutable PageLedger&, row: i64, step: i64) -> void can[Abort.Panic]:
            requires row >= 0 and row < ledger.rows.count
            if ledger.held.last != row:
                unlinked(ledger, row)
                linked(ledger, row, LedgerPlace.Held)
            ledger.rows[row].use <- PageUses::read_at(ledger.rows[row].use, step)

        # Let a held page go, recalling the use of the latest HISTORY of them.
        def leave(ledger: mutable PageLedger&, row: i64, history: i64) -> void can[Abort.Panic]:
            requires row >= 0 and row < ledger.rows.count
            ledger.bytes <- ledger.bytes - ledger.rows[row].size
            unlinked(ledger, row)
            if history > 0:
                linked(ledger, row, LedgerPlace.Gone)
                if ledger.gone.count > history:
                    oldest: i64 = ledger.gone.first
                    unlinked(ledger, oldest)
                    vacated(ledger, oldest)
            else:
                vacated(ledger, row)

        def exceeds(ledger: PageLedger&, bytes: i64, entries: i64) -> bool:
            (bytes >= 0 and ledger.bytes > bytes) or (entries >= 0 and ledger.held.count > entries)

        # The held rows, the one touched longest ago first.
        def in_order(ledger: PageLedger&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for _ in 0..<ledger.held.count |rows: darray[i64] = [], row: i64 = ledger.held.first| -> rows:
                rows.push(row)
                row <- ledger.rows[row].later

    private:
        const FirstHeads: usize = 64

        def slot_of(ledger: PageLedger&, channel: i64, address: i64) -> usize:
            (ctx_hash_u64(ctx_hash_u64(channel.u64()) ^ address.u64()) & (ledger.heads.count.u64() - 1)).usize()

        def found(ledger: PageLedger&, channel: i64, address: i64) -> i64 can[Abort.Panic]:
            return -1 if ledger.heads.count == 0
            while row >= 0 |row: i64 = ledger.heads[slot_of(ledger, channel, address)]| -> row:
                break if ledger.rows[row].address == address and ledger.rows[row].channel == channel
                row <- ledger.rows[row].collision

        def added(ledger: mutable PageLedger&, channel: i64, address: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            row: i64 = placed(ledger, LedgerRow{channel: channel, address: address, size: 0, use: PageUses::written_at(address), place: LedgerPlace.Vacant, earlier: -1, later: -1, collision: -1})
            if ledger.rows.count > ledger.heads.count:
                spread(ledger)
            hashed(ledger, row)
            row

        # Put a row in a vacant place, or in a new one.
        def placed(ledger: mutable PageLedger&, fresh: LedgerRow) -> i64 can[Memory.Allocate, Abort.Panic]:
            row: i64 = ledger.vacant if ledger.vacant >= 0 else ledger.rows.count.i64()
            if ledger.vacant >= 0:
                ledger.vacant <- ledger.rows[row].later
                ledger.rows[row] <- fresh
            else:
                ledger.rows.push(fresh)
            row

        # Twice as many hashes, with every row in use under its own.
        def spread(ledger: mutable PageLedger&) -> void can[Memory.Allocate, Abort.Panic]:
            ledger.heads.extend([-1 for _ in 0..<(ledger.heads.count if ledger.heads.count > 0 else FirstHeads)])
            for slot in 0..<ledger.heads.count |ledger|:
                ledger.heads[slot] <- -1
            for row in 0..<ledger.rows.count |ledger|:
                if ledger.rows[row].place != LedgerPlace.Vacant:
                    hashed(ledger, row.i64())

        def hashed(ledger: mutable PageLedger&, row: i64) -> void can[Abort.Panic]:
            slot: usize = slot_of(ledger, ledger.rows[row].channel, ledger.rows[row].address)
            ledger.rows[row].collision <- ledger.heads[slot]
            ledger.heads[slot] <- row

        def unhashed(ledger: mutable PageLedger&, row: i64) -> void can[Abort.Panic]:
            slot: usize = slot_of(ledger, ledger.rows[row].channel, ledger.rows[row].address)
            if ledger.heads[slot] == row:
                ledger.heads[slot] <- ledger.rows[row].collision
            else:
                before: i64 =
                    while ledger.rows[before].collision != row |before: i64 = ledger.heads[slot]| -> before:
                        before <- ledger.rows[before].collision
                ledger.rows[before].collision <- ledger.rows[row].collision

        def vacated(ledger: mutable PageLedger&, row: i64) -> void can[Abort.Panic]:
            unhashed(ledger, row)
            ledger.rows[row].place <- LedgerPlace.Vacant
            ledger.rows[row].later <- ledger.vacant
            ledger.vacant <- row

        def order_of(ledger: PageLedger&, place: LedgerPlace) -> RowOrder:
            ledger.held if place == LedgerPlace.Held else ledger.gone

        def ordered(ledger: mutable PageLedger&, place: LedgerPlace, order: RowOrder) -> void:
            if place == LedgerPlace.Held:
                ledger.held <- order
            else:
                ledger.gone <- order

        def linked(ledger: mutable PageLedger&, row: i64, place: LedgerPlace) -> void can[Abort.Panic]:
            order: RowOrder = order_of(ledger, place)
            ledger.rows[row].place <- place
            ledger.rows[row].earlier <- order.last
            ledger.rows[row].later <- -1
            if order.last >= 0:
                ledger.rows[order.last].later <- row
            ordered(ledger, place, RowOrder{first: order.first if order.first >= 0 else row, last: row, count: order.count + 1})

        def unlinked(ledger: mutable PageLedger&, row: i64) -> void can[Abort.Panic]:
            at: LedgerRow = ledger.rows[row]
            order: RowOrder = order_of(ledger, at.place)
            if at.earlier >= 0:
                ledger.rows[at.earlier].later <- at.later
            if at.later >= 0:
                ledger.rows[at.later].earlier <- at.earlier
            ordered(ledger, at.place, RowOrder{first: at.later if order.first == row else order.first, last: at.earlier if order.last == row else order.last, count: order.count - 1})
