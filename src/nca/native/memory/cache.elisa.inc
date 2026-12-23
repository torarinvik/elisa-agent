"""
The pages a working memory holds in RAM, and which of them leave when they take more than they may (THEORY §85). What
is held changes what a read costs and never what it gives (§64.10).

The rule says how long each page will wait for its next read, and the one that waits longest leaves first. Two rules
are known here: the page touched longest ago, and the one read longest ago. Any other is the host's: the memory hands
out the pages with their use, and takes back a score for each. A guard (§85.5) lets the host's rule decide only while
it would have missed less than the fixed one: it follows both on pages of no content, each in its own order.
"""
include "./ledger.elisa.inc"

extern pow(base: f64, exponent: f64) -> f64

const enum KeepingRule of u8:
    # The page touched longest ago leaves.
    Oldest = 0
    # The page read longest ago leaves, or written where it was not read.
    Recent = 1
    # The host scores the pages.
    Asked = 2

struct PageCache:
    ledger: mutable PageLedger
    pool: mutable BytePool
    # Where each row's bytes start.
    starts: mutable darray[usize]

# What one rule would have held, and how often it would have missed since the last step.
struct ShadowCache:
    ledger: mutable PageLedger
    rule: KeepingRule
    missed: mutable i64

struct CacheGuard:
    # The host's rule and the fixed one.
    shadows: mutable darray[ShadowCache]
    misses: mutable f64[2]
    # How many steps back a miss still counts.
    window: i64

struct ScoredRow:
    row: i64
    place: usize
    score: f64

module PageOrders:
    public:
        # The rows that must leave, in this order, for the rest to be within the limits.
        def leaving(ledger: PageLedger&, order: view[i64], limits: CacheLimits) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            room: i64 = freed(limits.bytes, limits.spare)
            seats: i64 = freed(limits.entries, limits.spare)
            for row in order |rows: darray[i64] = [], bytes: i64 = ledger.bytes, count: i64 = ledger.held.count| -> rows:
                break if (room < 0 or bytes <= room) and (seats < 0 or count <= seats)
                rows.push(row)
                bytes -= ledger.rows[row].size
                count -= 1

        # The held rows in the order a rule known here lets them go.
        def known(ledger: PageLedger&, rule: KeepingRule) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires rule != KeepingRule.Asked
            rows: darray[i64] = PageLedgers::in_order(ledger)
            return rows if rule == KeepingRule.Oldest
            sorted([ScoredRow{row: row, place: place, score: -PageUses::touched(ledger.rows[row].use).f64()} for place, row in rows.enumerate()])

        # The held rows, the highest score first and equal ones as they were touched.
        def by_scores(ledger: PageLedger&, scores: view[f64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires scores.len.i64() == ledger.held.count
            sorted([ScoredRow{row: row, place: place, score: scores[place]} for place, row in PageLedgers::in_order(ledger).enumerate()])

    private:
        def freed(limit: i64, spare: f64) -> i64:
            limit if limit < 0 or spare == 0.0 else (limit.f64() * (1.0 - spare)).i64()

        def before(left: ScoredRow, right: ScoredRow) -> bool:
            left.score > right.score or (left.score == right.score and left.place < right.place)

        def sorted(scored: mutable darray[ScoredRow]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            sort[ScoredRow](scored, before)
            [item.row for item in scored]

module PageCaches:
    public:
        def empty() -> PageCache can[Memory.Allocate]:
            PageCache{ledger: PageLedgers::empty(), pool: BytePools::empty(), starts: []}

        def row(cache: PageCache&, channel: i64, address: i64) -> i64 can[Abort.Panic]:
            PageLedgers::held_row(&cache.ledger, channel, address)

        def page(cache: PageCache&, row: i64) -> view[u8] can[Abort.Panic]:
            first: usize = cache.starts[row]
            cache.pool.bytes[first:first + cache.ledger.rows[row].size.usize()]

        # Hold a page that is not held.
        def hold(cache: mutable PageCache&, channel: i64, address: i64, data: view[u8]) -> i64 can[Memory.Allocate, Abort.Panic]:
            row: i64 = PageLedgers::hold(&cache.ledger, channel, address, data.len.i64())
            if row == cache.starts.count.i64():
                cache.starts.push(0)
            cache.starts[row] <- BytePools::stored(&cache.pool, data)
            row

        def leave(cache: mutable PageCache&, row: i64, history: i64) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            BytePools::dropped(&cache.pool, cache.ledger.rows[row].size.usize())
            PageLedgers::leave(&cache.ledger, row, history)
            if BytePools::sparse(&cache.pool):
                region scratch(4096):
                    for held in PageLedgers::in_order(&cache.ledger) |cache|:
                        cache.starts[held] <- BytePools::moved(&cache.pool, cache.starts[held], cache.ledger.rows[held].size.usize())
                BytePools::settled(&cache.pool)

        # Let pages go by a rule known here until the rest is within the limits.
        def let_go_by(cache: mutable PageCache&, rule: KeepingRule, limits: CacheLimits) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                for row in PageOrders::leaving(&cache.ledger, PageOrders::known(&cache.ledger, rule)[:], limits) |cache|:
                    leave(cache, row, limits.history)

        # The same by the host's scores, one for each page held.
        def let_go_scored(cache: mutable PageCache&, scores: view[f64], limits: CacheLimits) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                for row in PageOrders::leaving(&cache.ledger, PageOrders::by_scores(&cache.ledger, scores)[:], limits) |cache|:
                    leave(cache, row, limits.history)

module CacheGuards:
    public:
        def over(rule: KeepingRule, fixed: KeepingRule, window: i64) -> CacheGuard can[Memory.Allocate]:
            requires window >= 1
            CacheGuard{shadows: [ShadowCache{ledger: PageLedgers::empty(), rule: rule, missed: 0}, ShadowCache{ledger: PageLedgers::empty(), rule: fixed, missed: 0}], misses: [0.0, 0.0], window: window}

        # Which rule decides now: 0 for the host's and 1 for the fixed one.
        def trusted(guard: CacheGuard&) -> usize can[Abort.Panic]:
            0 if guard.misses[0] < guard.misses[1] else 1

        # A page was held by the memory at a step, or read where READ is so. Reading one that is not held and not
        # still to be written is a miss.
        def touched(guard: mutable CacheGuard&, page: LedgerRow, step: i64, read: bool, pending: bool) -> void can[Memory.Allocate, Abort.Panic]:
            for place in 0..<guard.shadows.count |guard|:
                row: i64 = |guard|
                    held: i64 = PageLedgers::held_row(&guard.shadows[place].ledger, page.channel, page.address)
                    if held < 0 and read and not pending:
                        guard.shadows[place].missed <- guard.shadows[place].missed + 1
                    held if held >= 0 else PageLedgers::hold(&guard.shadows[place].ledger, page.channel, page.address, page.size)
                if read:
                    PageLedgers::read(&guard.shadows[place].ledger, row, step)

        def expired(guard: mutable CacheGuard&, channel: i64, address: i64, history: i64) -> void can[Abort.Panic]:
            for place in 0..<guard.shadows.count |guard|:
                row: i64 = PageLedgers::held_row(&guard.shadows[place].ledger, channel, address)
                if row >= 0:
                    PageLedgers::leave(&guard.shadows[place].ledger, row, history)

        def let_go_by(shadow: mutable ShadowCache&, rule: KeepingRule, limits: CacheLimits) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                for row in PageOrders::leaving(&shadow.ledger, PageOrders::known(&shadow.ledger, rule)[:], limits) |shadow|:
                    PageLedgers::leave(&shadow.ledger, row, limits.history)

        def let_go_scored(shadow: mutable ShadowCache&, scores: view[f64], limits: CacheLimits) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            region scratch(4096):
                for row in PageOrders::leaving(&shadow.ledger, PageOrders::by_scores(&shadow.ledger, scores)[:], limits) |shadow|:
                    PageLedgers::leave(&shadow.ledger, row, limits.history)

        # ELAPSED steps are over. The misses of the first count with those before it, and all fade with each step.
        def advanced(guard: mutable CacheGuard&, elapsed: i64) -> void can[Abort.Panic]:
            fade: f64 = 1.0 - 1.0 / guard.window.f64()
            for place in 0..<guard.shadows.count |guard|:
                guard.misses[place] <- (fade * guard.misses[place] + guard.shadows[place].missed.f64()) * pow(fade, (elapsed - 1).f64())
                guard.shadows[place].missed <- 0
