"""
Working memory (THEORY §64): channels that hold the past by step, in memory or on disk. A channel has a name and serves
what it was written in its last LIMIT steps, or ever. What it no longer serves is let go, unless it is pinned.

A paged channel is written through to a store when its step ends, and holds in memory the pages touched last, up to a
budget. The other channels hold their entries in memory. A step is on disk, whole or not at all, when `advanced`
returns, and a memory opened on a store goes on from its step.

The memory's region gives nothing back while the memory lasts, and a function that may change the memory takes the room
for new arrays from there. So what a call makes on the way lives in a region of the call, and pages are given out by
functions that only read the memory.
"""
include "std:elisacore_runtime_clock.elisa"
include "../storage/session_writes.elisa.inc"
include "../storage/channel_points.elisa.inc"
include "./entries.elisa.inc"
include "./cache.elisa.inc"

struct ChannelShape:
    # How many steps back the channel serves, or nought for all of them.
    limit: i64
    paged: bool

# A page written at this step, which the store does not have yet. Its key follows its bytes.
struct PendingPage:
    channel: i64
    first: usize
    count: usize
    keyed: bool
    key_count: usize

struct PendingPages:
    rows: mutable darray[PendingPage]
    bytes: mutable darray[u8]

# One read or write of a page: when, of which, by whom, and whether the page was in memory.
struct PageAccess:
    step: i64
    channel: i64
    address: i64
    # The number of the reader's name, or -1.
    reader: i64
    resident: bool
    wrote: bool

# The latest accesses, CAPACITY of them. Once the rows are full the oldest is at `start`.
struct AccessLog:
    capacity: i64
    start: mutable usize
    rows: mutable darray[PageAccess]
    readers: mutable KeyTable
    reader: mutable i64

struct PagingCounts:
    disk_reads: mutable i64
    misses: mutable i64
    fetched_ahead: mutable i64
    disk_microseconds: mutable u64
    bytes_read: mutable i64
    # When the last read of the store began.
    began: mutable u64

struct WorkingState:
    step: mutable i64
    names: mutable KeyTable
    shapes: mutable darray[ChannelShape]
    entries: mutable EntryTable
    cache: mutable PageCache
    limits: mutable CacheLimits
    rule: mutable KeepingRule
    # The guard, or none.
    guards: mutable darray[CacheGuard]
    pending: mutable PendingPages
    log: mutable AccessLog
    # What this step read, each page once, for a host that listens.
    reads: mutable darray[ReadPage]
    listening: mutable bool
    # The numbers of the entries that the last step let go.
    released: mutable darray[i64]
    counts: mutable PagingCounts
    session: mutable StoreSession
    stored: mutable bool

module WorkingStates:
    public:
        const NoCache: i64 = -1
        # The most bytes one read takes from the store.
        const ReadRoom: usize = 67108864
        # The most bytes a run of encoded steps may stage.
        const Staging: usize = 67108864

        # A memory of no channels at step 0, with room for LOG accesses. It has no store.
        def empty(limits: CacheLimits) -> WorkingState can[Memory.Allocate, Abort.Panic]:
            WorkingState{step: 0, names: KeyTables::empty(), shapes: [], entries: Entries::empty(), cache: PageCaches::empty(), limits: limits, rule: KeepingRule.Oldest, guards: [], pending: PendingPages{rows: [], bytes: []}, log: AccessLog{capacity: limits.history, start: 0, rows: [], readers: KeyTables::empty(), reader: -1}, reads: [], listening: false, released: [], counts: PagingCounts{disk_reads: 0, misses: 0, fetched_ahead: 0, disk_microseconds: 0, bytes_read: 0, began: 0}, session: StoreSessions::unread("", true, 0), stored: false}

        # A memory of no channels on the store at PATH, which must exist, at the step of its clock.
        def opened(path: cstr, exact: bool, budget: usize, limits: CacheLimits) -> WorkingState error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            state: mutable WorkingState = empty(limits)
            state.session <- StoreSessions::unread(path, exact, budget)
            state.stored <- true
            _ = |state|
                try IndexedPages::refreshed(&state.session)
            state.step <- state.session.clock.i64()
            state

        # Add a channel, and give its number: how many there were before it.
        def add_channel(state: mutable WorkingState&, name: view[u8], shape: ChannelShape) -> i64 can[Memory.Allocate, Abort.Panic]:
            requires shape.limit >= 0 and (state.stored or not shape.paged)
            state.shapes.push(shape)
            KeyTables::added(&state.names, 0, name)

        # Whether a channel serves what was written AGE steps ago.
        def serves(state: WorkingState&, channel: i64, age: i64) -> bool can[Abort.Panic]:
            limit: i64 = state.shapes[channel].limit
            age >= 0 and (limit == 0 or age < limit)

        def name_of[@r](state: WorkingState& @r, channel: i64) -> view[u8] @r can[Abort.Panic]:
            row: KeyRow = state.names.rows[channel]
            state.names.pool.bytes[row.first:row.first + row.count]

        # Write this step's page of a paged channel. Raises `Refused` where the channel has one.
        def write_page(state: mutable WorkingState&, channel: i64, data: view[u8], keyed: bool, key: view[u8]) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            requires keyed or key.len == 0
            raise RootError.Refused if pending_row(state, channel) >= 0 or (try stored_page(state, channel, state.step))
            state.pending.rows.push(PendingPage{channel: channel, first: state.pending.bytes.count, count: data.len, keyed: keyed, key_count: key.len})
            state.pending.bytes.extend(data)
            state.pending.bytes.extend(key)
            guarded(state, state.cache.ledger.rows[PageCaches::hold(&state.cache, channel, state.step, data)], false, false)
            logged(state, PageAccess{step: state.step, channel: channel, address: state.step, reader: state.log.reader, resident: true, wrote: true})
            settled(state)

        # Read the page a channel was written at a step, where the channel serves it or it is pinned, and give its row, or
        # -1. Where it has to come from the store, those at MORE come with it, if the channel serves them. The page is
        # there until the memory is `settled`, which the caller sees to.
        def page_row(state: mutable WorkingState&, channel: i64, step: i64, more: view[i64]) -> i64 error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return -1 if not (try available(state, channel, step))
            _ = |state|
                resident: bool = held(state, channel, step)
                if not resident:
                    try fetch(state, channel, step, more)
                counted_page(state, channel, step, resident)
            PageCaches::row(&state.cache, channel, step)

        def page(state: WorkingState&, row: i64) -> view[u8] can[Abort.Panic]:
            PageCaches::page(&state.cache, row)

        # Whether a page is there to read, which counts as no read.
        def reachable(state: mutable WorkingState&, channel: i64, step: i64) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            PageCaches::row(&state.cache, channel, step) >= 0 or is_pending(state, channel, step) or (step >= 0 and (try stored_page(state, channel, step)))

        # Whether a read of this page would go to the store.
        def absent(state: mutable WorkingState&, channel: i64, step: i64) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            (try available(state, channel, step)) and PageCaches::row(&state.cache, channel, step) < 0 and not is_pending(state, channel, step)

        # Read the pages a channel was written from step FIRST to this one. Where any is not in memory the whole stretch
        # is read from the store at once. `stretch` has them until the memory is `settled`, which the caller sees to.
        def read_stretch(state: mutable WorkingState&, channel: i64, first: i64) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            requires first >= 0 and first <= state.step
            region scratch(4096):
                try read_missing(state, channel, first, held_from(state, channel, first)[:])

        # A channel's pages in memory from step FIRST to this one, oldest first.
        def stretch(state: WorkingState&, channel: i64, first: i64) -> darray[MemoryEntry] can[Memory.Allocate, Abort.Panic]:
            [MemoryEntry{step: step, bytes: PageCaches::page(&state.cache, PageCaches::row(&state.cache, channel, step)).clone()} for step in held_from(state, channel, first)]

        # Let pages go by the rules known here. Where the host's rule decides, the host does it.
        def settled(state: mutable WorkingState&) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            if not asks(state):
                _ = owed(state)

        # The newest step at which a paged channel was written under a key, or -1.
        def newest_page(state: mutable WorkingState&, channel: i64, key: view[u8]) -> i64 error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            for row in state.pending.rows:
                return state.step if row.channel == channel and row.keyed and IndexedPages::same_text(state.pending.bytes[row.first + row.count:row.first + row.count + row.key_count], key)
            found: u64? = try IndexedPages::session_newest(&state.session, null, name_of(state, channel), key)
            found.i64() if found is address else -1

        # Keep a page that is there past its channel's limit.
        def pin_page(state: mutable WorkingState&, channel: i64, step: i64) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try flushed(state)
            if try stored_page(state, channel, step):
                try IndexedPages::session_pin(&state.session, state.session.clock, name_of(state, channel), step.u64(), true, 0)

        # Stop keeping a page. It goes where its channel no longer serves it.
        def release_page(state: mutable WorkingState&, channel: i64, step: i64) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            _ = |state|
                before: i64 = first_served(state, channel, state.step)
                if step >= 0 and (try stored_page(state, channel, step)):
                    try IndexedPages::session_pin(&state.session, state.session.clock, name_of(state, channel), step.u64(), false, before)
                elif before > 0:
                    try IndexedPages::session_forget(&state.session, state.session.clock, name_of(state, channel), before)
            if not serves(state, channel, state.step - step):
                expired_page(state, channel, step)

        # Write what is pending to the store without ending the step.
        def flushed(state: mutable WorkingState&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try persisted(state, state.step)
            settled(state)

        # End the step. What was written to paged channels is on disk when this returns, and where it raises nothing has
        # changed. The entries that were let go are `released`.
        def advanced(state: mutable WorkingState&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try persisted(state, state.step + 1)
            finished(state, state.step, state.step + 1)

        # Write whole steps of paged channels in one transaction. SIZES has the length of each channel's bytes and key at
        # each step, or -1 where there is none, and PAYLOAD the bytes and keys in that order.
        def advanced_encoded(state: mutable WorkingState&, sizes: view[i64], payload: view[u8]) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Refused if state.pending.rows.count > 0
            passed: i64 = try written_steps(state, sizes, payload)
            state.released.clear()
            if passed > 0:
                finished(state, state.step, state.step + passed)

        # The numbers of the paged channels, in the order they were added.
        def paged_channels(state: WorkingState&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [channel.i64() for channel, shape in state.shapes.enumerate() if shape.paged]

        # Whether the host's rule has to say which pages leave.
        def asks(state: WorkingState&) -> bool can[Abort.Panic]:
            state.rule == KeepingRule.Asked or (state.guards.count > 0 and (any shadow in state.guards[0].shadows where shadow.rule == KeepingRule.Asked))

        # Let pages go until what is held is within the limits. Where the host has to score the pages first, this gives
        # twice the number of the cache to score, 0 for the memory's own and then the guard's two, plus the number of
        # the rule to ask. Otherwise it gives `NoCache`.
        def owed(state: mutable WorkingState&) -> i64 can[Memory.Allocate, Memory.Release, Abort.Panic]:
            if state.guards.count > 0:
                for place in 0..<state.guards[0].shadows.count |state|:
                    if PageLedgers::exceeds(&state.guards[0].shadows[place].ledger, state.limits.bytes, state.limits.entries):
                        rule: KeepingRule = state.guards[0].shadows[place].rule
                        return 2 * (place.i64() + 1) + place.i64() if rule == KeepingRule.Asked
                        CacheGuards::let_go_by(&state.guards[0].shadows[place], rule, state.limits)
            return NoCache if not PageLedgers::exceeds(&state.cache.ledger, state.limits.bytes, state.limits.entries)
            return trusted(state).i64() if deciding(state) == KeepingRule.Asked
            PageCaches::let_go_by(&state.cache, deciding(state), state.limits)
            NoCache

        # The pages a cache holds, the one touched longest ago first.
        def candidates(state: WorkingState&, cache: i64) -> darray[LedgerRow] can[Memory.Allocate, Abort.Panic]:
            requires cache >= 0 and (cache == 0 or state.guards.count > 0)
            if cache == 0:
                [state.cache.ledger.rows[row] for row in PageLedgers::in_order(&state.cache.ledger)]
            else:
                [state.guards[0].shadows[cache - 1].ledger.rows[row] for row in PageLedgers::in_order(&state.guards[0].shadows[cache - 1].ledger)]

        # How many pages a cache holds.
        def held_count(state: WorkingState&, cache: i64) -> i64 can[Abort.Panic]:
            requires cache >= 0 and (cache == 0 or state.guards.count > 0)
            state.cache.ledger.held.count if cache == 0 else state.guards[0].shadows[cache - 1].ledger.held.count

        # Let pages of a cache go by the host's scores, one for each of its candidates, the highest first.
        def let_go_scored(state: mutable WorkingState&, cache: i64, scores: view[f64]) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            requires scores.len.i64() == held_count(state, cache)
            if cache == 0:
                PageCaches::let_go_scored(&state.cache, scores, state.limits)
            else:
                CacheGuards::let_go_scored(&state.guards[0].shadows[cache - 1], scores, state.limits)

        # The access at a place of the log, the oldest at 0.
        def noted(state: WorkingState&, place: usize) -> PageAccess can[Abort.Panic]:
            requires place < state.log.rows.count
            state.log.rows[(state.log.start + place) % state.log.rows.count]

        def reader_name(state: WorkingState&, reader: i64) -> view[u8] can[Abort.Panic]:
            row: KeyRow = state.log.readers.rows[reader]
            state.log.readers.pool.bytes[row.first:row.first + row.count]

        # What a host that listens is told the last step read, each page once and in the order they were first read.
        def step_reads(state: WorkingState&) -> darray[ReadPage] can[Memory.Allocate, Abort.Panic]:
            distinct(state.reads[:])

        def paging(state: WorkingState&) -> MemoryPaging:
            counts: PagingCounts = state.counts
            writes: SessionWrites = state.session.writes
            MemoryPaging{resident_bytes: state.cache.ledger.bytes, resident_entries: state.cache.ledger.held.count, disk_reads: counts.disk_reads, misses: counts.misses, fetched_ahead: counts.fetched_ahead, disk_microseconds: counts.disk_microseconds, bytes_read: counts.bytes_read, disk_writes: writes.count, bytes_written: writes.bytes.i64(), durable_write_microseconds: writes.microseconds}

        # The host was told what the last step read.
        def reads_told(state: mutable WorkingState&) -> void:
            state.reads.clear()

        # Which of a guard's rules decides now, or 0 without a guard.
        def trusted(state: WorkingState&) -> usize can[Abort.Panic]:
            CacheGuards::trusted(&state.guards[0]) if state.guards.count > 0 else 0

        # A paged channel as a batch of reads takes it, with what is still to be written to it.
        def batch_channel(state: WorkingState&, channel: i64) -> ChannelState can[Abort.Panic]:
            for row in state.pending.rows |found: ChannelState = ChannelState{retention: state.shapes[channel].limit, pending: false, encoded: state.pending.bytes[0:0]}| -> found:
                if row.channel == channel:
                    found <- ChannelState{retention: state.shapes[channel].limit, pending: true, encoded: state.pending.bytes[row.first:row.first + row.count]}

    private:
        # The rule by which the memory's own pages leave.
        def deciding(state: WorkingState&) -> KeepingRule can[Abort.Panic]:
            state.guards[0].shadows[trusted(state)].rule if state.guards.count > 0 else state.rule

        # The first step a channel serves when the memory is at STEP, or nought where it serves all.
        def first_served(state: WorkingState&, channel: i64, step: i64) -> i64 can[Abort.Panic]:
            limit: i64 = state.shapes[channel].limit
            step - limit + 1 if limit > 0 else 0

        def pending_row(state: WorkingState&, channel: i64) -> i64 can[Abort.Panic]:
            for place, row in state.pending.rows.enumerate():
                return place.i64() if row.channel == channel
            -1

        def is_pending(state: WorkingState&, channel: i64, step: i64) -> bool can[Abort.Panic]:
            step == state.step and pending_row(state, channel) >= 0

        def available(state: mutable WorkingState&, channel: i64, step: i64) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return true if serves(state, channel, state.step - step)
            return false if step < 0
            pinned: bool? = try IndexedPages::session_pinned(&state.session, null, name_of(state, channel), step.u64())
            kept if pinned is kept else false

        def stored_page(state: mutable WorkingState&, channel: i64, step: i64) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            pinned: bool? = try IndexedPages::session_pinned(&state.session, null, name_of(state, channel), step.u64())
            pinned != null

        # Whether a page is in memory. One that is still to be written always is, if need be from there.
        def held(state: mutable WorkingState&, channel: i64, step: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            return true if PageCaches::row(&state.cache, channel, step) >= 0
            return false if not is_pending(state, channel, step)
            hold_pending(state, channel)
            true

        def hold_pending(state: mutable WorkingState&, channel: i64) -> void can[Memory.Allocate, Abort.Panic]:
            row: PendingPage = state.pending.rows[pending_row(state, channel)]
            _ = PageCaches::hold(&state.cache, channel, state.step, state.pending.bytes[row.first:row.first + row.count])

        # Have every page of a channel from step FIRST on in memory. KNOWN of them are, or are still to be written.
        def held_stretch(state: mutable WorkingState&, channel: i64, first: i64, known: i64) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            if known > state.step - first:
                _ = held(state, channel, state.step)
                return
            state.counts.began <- clock_now()
            try fetch_stretch(state, channel, first)
            counted_read(&state.counts)
            _ = held(state, channel, state.step)

        # The steps from FIRST to this one whose pages are in memory, in order.
        def held_from(state: WorkingState&, channel: i64, first: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            if state.step - first < state.cache.ledger.held.count:
                [step for step in first..<(state.step + 1) if PageCaches::row(&state.cache, channel, step) >= 0]
            else:
                steps: mutable darray[i64] = [state.cache.ledger.rows[row].address for row in PageLedgers::in_order(&state.cache.ledger) if state.cache.ledger.rows[row].channel == channel and state.cache.ledger.rows[row].address >= first and state.cache.ledger.rows[row].address <= state.step]
                sort[i64](steps, earlier_step)
                steps

        def earlier_step(left: i64, right: i64) -> bool:
            left < right

        # STEP and those of MORE that the channel serves and memory does not hold, in order and each once.
        def missing(state: WorkingState&, channel: i64, step: i64, more: view[i64]) -> darray[u64] can[Memory.Allocate, Abort.Panic]:
            wanted: mutable darray[i64] = [step]
            for other in more |wanted|:
                if other != step and serves(state, channel, state.step - other) and PageCaches::row(&state.cache, channel, other) < 0:
                    wanted <- wanted.push(other)
            sort[i64](wanted, earlier_step)
            [address.u64() for place, address in wanted.enumerate() if place == 0 or wanted[place - 1] != address]

        # Read a page from the store, and with it those at MORE that the channel serves and memory does not hold.
        def fetch(state: mutable WorkingState&, channel: i64, step: i64, more: view[i64]) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            state.counts.misses <- state.counts.misses + 1
            state.counts.began <- clock_now()
            try fetch_selection(state, channel, step, more)
            counted_read(&state.counts)

        def fetch_selection(state: mutable WorkingState&, channel: i64, step: i64, more: view[i64]) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(4096):
                try fetch_wanted(state, channel, step, missing(state, channel, step, more)[:])

        # Hold the pages of a channel at the steps WANTED. All but the one at STEP are fetched ahead.
        def fetch_wanted(state: mutable WorkingState&, channel: i64, step: i64, wanted: view[u64]) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(65536):
                stream: mutable heap void& = get fopen((&state.session.path[0]).cast[u8&], "rb") else raise RootError.Storage
                defer block:
                    _ = fclose(stream)
                try IndexedPages::current(&state.session, stream, null)
                pages: mutable PageRoom = StoreSessions::page_room()
                try IndexedPages::selection_into(stream, &state.session, name_of(state, channel), wanted, ReadRoom, &pages)
                state.counts.bytes_read += pages.bytes.count.i64()
                for place, address in pages.addresses.enumerate() |state|:
                    row: i64 = PageCaches::hold(&state.cache, channel, address.i64(), StoreSessions::page_bytes(&pages, place))
                    if address.i64() != step:
                        state.counts.fetched_ahead <- state.counts.fetched_ahead + 1
                        guarded(state, state.cache.ledger.rows[row], false, false)

        # Hold those pages of a channel from step FIRST on that are not in memory yet.
        def fetch_stretch(state: mutable WorkingState&, channel: i64, first: i64) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(65536):
                stream: mutable heap void& = get fopen((&state.session.path[0]).cast[u8&], "rb") else raise RootError.Storage
                defer block:
                    _ = fclose(stream)
                try IndexedPages::current(&state.session, stream, null)
                pages: mutable PageRoom = StoreSessions::page_room()
                try IndexedPages::range_into(stream, &state.session, name_of(state, channel), first.u64(), state.step.u64(), ReadRoom, &pages)
                state.counts.bytes_read += pages.bytes.count.i64()
                for place, address in pages.addresses.enumerate() |state|:
                    if PageCaches::row(&state.cache, channel, address.i64()) < 0:
                        state.counts.misses <- state.counts.misses + 1
                        _ = PageCaches::hold(&state.cache, channel, address.i64(), StoreSessions::page_bytes(&pages, place))

        def clock_now() -> u64 can[Abort.Panic]:
            monotonic_microseconds() can Time.Read

        def counted_read(counts: mutable PagingCounts&) -> void can[Abort.Panic]:
            counts.disk_reads <- counts.disk_reads + 1
            counts.disk_microseconds <- counts.disk_microseconds + (clock_now() - counts.began)

        # A page is read, if it is in memory. RESIDENT says whether it was there before this read.
        def counted_page(state: mutable WorkingState&, channel: i64, step: i64, resident: bool) -> void can[Memory.Allocate, Abort.Panic]:
            _ = |state|
                row: i64 = PageCaches::row(&state.cache, channel, step)
                return if row < 0
                guarded(state, state.cache.ledger.rows[row], true, is_pending(state, channel, step))
                if state.listening and not PageUses::read_last_at(state.cache.ledger.rows[row].use, state.step):
                    state.reads.push(ReadPage{channel: channel, address: step})
                PageLedgers::read(&state.cache.ledger, row, state.step)
            logged(state, PageAccess{step: state.step, channel: channel, address: step, reader: state.log.reader, resident: resident, wrote: false})

        # Read a channel's pages from step FIRST on, of which those at HITS are in memory.
        def read_missing(state: mutable WorkingState&, channel: i64, first: i64, hits: view[i64]) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            waiting: bool = pending_row(state, channel) >= 0 and PageCaches::row(&state.cache, channel, state.step) < 0
            try held_stretch(state, channel, first, hits.len.i64() + (1 if waiting else 0))
            region scratch(4096):
                counted_stretch(state, channel, held_from(state, channel, first)[:], hits, waiting)

        # The pages at STEPS are read. Those at HITS were in memory before, and where one was WAITING to be written so was
        # this step's.
        def counted_stretch(state: mutable WorkingState&, channel: i64, steps: view[i64], hits: view[i64], waiting: bool) -> void can[Memory.Allocate, Abort.Panic]:
            for step in steps |state, hit: usize = 0|:
                if hit < hits.len and hits[hit] == step:
                    hit += 1
                counted_page(state, channel, step, (hit > 0 and hits[hit - 1] == step) or (waiting and step == state.step))

        def guarded(state: mutable WorkingState&, page: LedgerRow, read: bool, pending: bool) -> void can[Memory.Allocate, Abort.Panic]:
            if state.guards.count > 0:
                CacheGuards::touched(&state.guards[0], page, state.step, read, pending)

        def logged(state: mutable WorkingState&, access: PageAccess) -> void can[Memory.Allocate, Abort.Panic]:
            if state.log.rows.count.i64() < state.log.capacity:
                state.log.rows.push(access)
            elif state.log.capacity > 0:
                state.log.rows[state.log.start] <- access
                state.log.start <- (state.log.start + 1) % state.log.rows.count

        # Write whole steps to the store and give how many there were. What is staged on the way goes with the call: the
        # memory's own region gives nothing back while the memory lasts.
        def written_steps(state: mutable WorkingState&, sizes: view[i64], payload: view[u8]) -> i64 error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(65536):
                steps: darray[ChannelStep] =
                    names: darray[sview] = [name_of(state, channel).sview() for channel in paged_channels(state)]
                    limits: darray[i64] = [shape.limit for shape in state.shapes if shape.paged]
                    try IndexedPages::encoded_steps(state.step.u64(), &names, limits[:], sizes, payload, Staging)
                return 0 if steps.count == 0
                try IndexedPages::session_written(&state.session, state.step.u64(), &steps, Staging)
                return steps.count.i64()

        # Write what is pending and set the store's clock, with what the channels no longer serve then let go.
        def persisted(state: mutable WorkingState&, following: i64) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return if not state.stored
            region scratch(4096):
                batches: darray[ChannelBatch] =
                    for channel, shape in state.shapes.enumerate() |batches: darray[ChannelBatch] = []| -> batches:
                        writes: darray[ChannelWrite] = [ChannelWrite{address: state.step.u64(), bytes: state.pending.bytes[row.first:row.first + row.count], keyed: row.keyed, key: state.pending.bytes[row.first + row.count:row.first + row.count + row.key_count]} for row in state.pending.rows if row.channel == channel.i64()]
                        before: i64 = first_served(state, channel.i64(), following) if shape.paged and following > state.step else 0
                        if writes.count > 0 or before > 0:
                            batches.push(ChannelBatch{name: name_of(state, channel.i64()), writes: writes, before: before})
                try IndexedPages::session_pages(&state.session, state.step.u64(), following.u64(), &batches)
            state.pending.rows.clear()
            state.pending.bytes.clear()

        # Go from step PREVIOUS to another: let go of what no channel serves any longer.
        def finished(state: mutable WorkingState&, previous: i64, following: i64) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            state.step <- following
            region scratch(4096):
                for page in unserved_pages(state, previous) |state|:
                    expired_page(state, page.channel, page.address)
            state.released.clear()
            for channel in 0..<state.shapes.count |state|:
                shape: ChannelShape = state.shapes[channel]
                if shape.limit > 0 and not shape.paged:
                    for step in (previous - shape.limit + 1 if previous >= shape.limit else 0)..<(following - shape.limit + 1) |state|:
                        row: i64 = Entries::number(&state.entries, channel.i64(), step)
                        if row >= 0 and Entries::expired(&state.entries, row):
                            state.released.push(row)
            if state.guards.count > 0:
                CacheGuards::advanced(&state.guards[0], following - previous)
            settled(state)

        # The pages that the channels served at step PREVIOUS and do not now. After several steps at once only those that
        # some cache holds are given, in the order they were touched.
        def unserved_pages(state: WorkingState&, previous: i64) -> darray[ReadPage] can[Memory.Allocate, Abort.Panic]:
            if state.step == previous + 1:
                return [ReadPage{channel: channel.i64(), address: state.step - shape.limit} for channel, shape in state.shapes.enumerate() if shape.paged and shape.limit > 0]
            for cache in 0..<(3 if state.guards.count > 0 else 1) |pages: darray[ReadPage] = []| -> pages:
                for page in candidates(state, cache) |pages|:
                    limit: i64 = state.shapes[page.channel].limit
                    if limit > 0 and page.address > previous - limit and page.address <= state.step - limit:
                        pages.push(ReadPage{channel: page.channel, address: page.address})

        # A paged channel no longer serves a step.
        def expired_page(state: mutable WorkingState&, channel: i64, step: i64) -> void can[Memory.Allocate, Abort.Panic]:
            if state.guards.count > 0:
                CacheGuards::expired(&state.guards[0], channel, step, state.limits.history)
            row: i64 = PageCaches::row(&state.cache, channel, step)
            if row >= 0:
                PageCaches::leave(&state.cache, row, state.limits.history)

        struct PlacedRead:
            page: ReadPage
            place: usize

        def distinct(reads: view[ReadPage]) -> darray[ReadPage] can[Memory.Allocate, Abort.Panic]:
            first: mutable darray[PlacedRead] =
                ordered: mutable darray[PlacedRead] = [PlacedRead{page: page, place: place} for place, page in reads.enumerate()]
                sort[PlacedRead](ordered, by_page)
                [read for place, read in ordered.enumerate() if place == 0 or ordered[place - 1].page.channel != read.page.channel or ordered[place - 1].page.address != read.page.address]
            sort[PlacedRead](first, by_place)
            [read.page for read in first]

        def by_page(left: PlacedRead, right: PlacedRead) -> bool:
            return left.page.channel < right.page.channel if left.page.channel != right.page.channel
            left.page.address < right.page.address or (left.page.address == right.page.address and left.place < right.place)

        def by_place(left: PlacedRead, right: PlacedRead) -> bool:
            left.place < right.place
