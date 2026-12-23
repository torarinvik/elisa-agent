"""
Working memory for a host that lends and takes bytes: the channels, a scratchpad and what its notes say, under one
handle. Each call answers with a status of the C interface.
"""
include "../interface/store_statuses.elisa.inc"
include "./batches.elisa.inc"
include "./notes.elisa.inc"
include "./together.elisa.inc"

struct HostMemory:
    memory: owned region
    state: mutable WorkingState @memory
    notes: mutable NoteTable @memory
    # What the notes say, each under its number.
    sayings: mutable EntryTable @memory
    # Which pages were read together, and how many of them to fetch with one that is missed: none unless asked for.
    together: mutable TogetherTable @memory
    ahead: mutable TogetherLimits

module HostMemories:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Refused: i32 = 160
        const Absent: i32 = 161
        const Small: i32 = 162
        const FullPad: i32 = 163
        const Budget: usize = 0x7fffffffffffffff

        def made(path: cstr, limits: CacheLimits, notes: i64) -> HostMemory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region memory(4096)
            HostMemory{memory: move memory, state: WorkingMemories::empty(limits) if path[:].len == 0 else try WorkingMemories::opened(path, false, Budget, limits), notes: Notes::empty(notes), sayings: Entries::empty(), together: Together::empty(), ahead: TogetherLimits{partners: 0, share: 0.0, least: 0, items: 0, most: 0}}

        def noted(output: mutable view[i64], value: i64) -> i32 can[Abort.Panic]:
            output[0] <- value
            Success

        def sought(found: i64, written: mutable view[i64]) -> i32 can[Abort.Panic]:
            written[0] <- found
            Success if found >= 0 else Absent

        def channel_there(memory: HostMemory&, channel: i64) -> bool:
            channel >= 0 and channel < memory.state.shapes.count.i64()

        # Give a value to a host that lends DATA for it.
        def copied(value: view[u8], size: mutable view[i64], data: mutable view[u8]) -> i32 can[Abort.Panic]:
            size[0] <- value.len.i64()
            return Small if value.len > data.len
            for place, byte in value.enumerate() |data|:
                data[place] <- byte
            Success

        def pages_given(pages: darray[StepPage]&, written: mutable view[i64], ends: mutable view[i64], data: mutable view[u8], counts: mutable view[i64]) -> i32 can[Abort.Panic]:
            counts[0] <- pages.count.i64()
            counts[1] <- (total + page.bytes.count.i64() for page in pages with total: i64 = 0)
            return Small if pages.count > written.len or counts[1] > data.len.i64()
            for place, page in pages.enumerate() |written, ends, data, start: usize = 0|:
                for offset, byte in page.bytes.enumerate() |data|:
                    data[start + offset] <- byte
                start += page.bytes.count
                written[place] <- page.step
                ends[place] <- start.i64()
            Success

        # An unpaged channel's entries in the last steps, as pages.
        def entries_of(state: WorkingState&, channel: i64, first: i64) -> darray[StepPage] can[Memory.Allocate, Abort.Panic]:
            [StepPage{step: state.entries.ledger.rows[row].address, bytes: Entries::item(&state.entries, row).clone()} for row in Entries::between(&state.entries, channel, first, state.step)]

        # Read a page, and where it is missed also those of its channel that it was read together with. Gives its row.
        def read_with_others(memory: mutable HostMemory&, channel: i64, written: i64) -> i64 error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            others: darray[i64] =
                if memory.ahead.partners > 0 and (try WorkingMemories::absent(&memory.state, channel, written)):
                    [page.address for page in Together::partners_of(&memory.together, channel, written, memory.ahead) if page.channel == channel]
                else:
                    []
            try WorkingMemories::page_row(&memory.state, channel, written, others[:])

        # The steps are over: count what the last one read, and let go of the notes that are as old as their lives.
        def stepped(memory: mutable HostMemory&, output: mutable view[i64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic]:
            if memory.ahead.partners > 0:
                Together::counted(&memory.together, WorkingMemories::step_reads(&memory.state)[:], memory.ahead)
                WorkingMemories::reads_told(&memory.state)
            for number in Notes::ending(&memory.notes, memory.state.step) |memory|:
                unsaid(memory, number)
            Notes::advanced(&memory.notes, memory.state.step, Notes::ending(&memory.notes, memory.state.step)[:])
            noted(output, memory.state.step)

        # Keep what a note says, if there was room for the note.
        def said(memory: mutable HostMemory&, number: i64, value: view[u8]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return FullPad if number == Notes::Full
            unsaid(memory, number)
            _ = Entries::written(&memory.sayings, number, 0, value, false, value[0:0])
            Success

        def unnoted(memory: mutable HostMemory&, number: i64) -> i32 can[Memory.Allocate, Abort.Panic]:
            if number >= 0:
                unsaid(memory, number)
                Notes::dropped(&memory.notes, number)
            Success

        def pinned_entry(entries: mutable EntryTable&, row: i64) -> bool can[Abort.Panic]:
            if row >= 0:
                Entries::pinned(entries, row)
            row >= 0

        def unsaid(memory: mutable HostMemory&, number: i64) -> void can[Memory.Allocate, Abort.Panic]:
            row: i64 = Entries::number(&memory.sayings, number, 0)
            if row >= 0:
                _ = Entries::expired(&memory.sayings, row)

        # Pin a page, if the memory has it.
        def kept_page(working: mutable WorkingState&, channel: i64, written: i64) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return false if not (try WorkingMemories::reachable(working, channel, written))
            try WorkingMemories::pin_page(working, channel, written)
            true

    public:
        # A memory without a store where PATH is empty. Its notes age by the same clock.
        def opened(path: cstr, limits: CacheLimits, notes: i64) -> HostMemory error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            memory: mutable HostMemory = try made(path, limits, notes)
            memory.notes.step <- memory.state.step
            move memory

        def add_channel(memory: mutable HostMemory&, name: view[u8], limit: i64, paged: bool, number: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if number.len != 1 or limit < 0 or (paged and not memory.state.stored) or KeyTables::number(&memory.state.names, 0, name) >= 0
            noted(number, WorkingMemories::add_channel(&memory.state, name, ChannelShape{limit: limit, paged: paged}))

        def step(memory: mutable HostMemory&, step: mutable view[i64]) -> i32 can[Abort.Panic]:
            return Shape if step.len != 1
            noted(step, memory.state.step)

        def write(memory: mutable HostMemory&, channel: i64, value: view[u8], keyed: bool, key: view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if not channel_there(memory, channel) or (not keyed and key.len != 0)
            if not memory.state.shapes[channel].paged:
                return Refused if Entries::number(&memory.state.entries, channel, memory.state.step) >= 0
                _ = Entries::written(&memory.state.entries, channel, memory.state.step, value, keyed, key)
                return Success
            catch WorkingMemories::write_page(&memory.state, channel, value, keyed, key):
                _: Success
                error reason: StoreStatuses::of(reason)

        def read(memory: mutable HostMemory&, channel: i64, written: i64, size: mutable view[i64], data: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if not channel_there(memory, channel) or size.len != 1
            if not memory.state.shapes[channel].paged:
                row: i64 = Entries::number(&memory.state.entries, channel, written)
                return copied(Entries::item(&memory.state.entries, row), size, data) if row >= 0 else Absent
            catch read_with_others(memory, channel, written):
                row:
                    status: i32 = copied(WorkingMemories::page(&memory.state, row), size, data) if row >= 0 else Absent
                    WorkingMemories::settled(&memory.state)
                    status
                error reason:
                    StoreStatuses::of(reason)

        def recent(memory: mutable HostMemory&, channel: i64, steps: i64, written: mutable view[i64], ends: mutable view[i64], data: mutable view[u8], counts: mutable view[i64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if not channel_there(memory, channel) or steps < 1 or written.len != ends.len or counts.len != 2
            return Absent if not WorkingMemories::serves(&memory.state, channel, steps - 1)
            first: i64 = memory.state.step - steps + 1 if memory.state.step >= steps else 0
            if not memory.state.shapes[channel].paged:
                pages: darray[StepPage] = entries_of(&memory.state, channel, first)
                return pages_given(&pages, written, ends, data, counts)
            catch WorkingMemories::read_stretch(&memory.state, channel, first):
                _:
                    status: i32 =
                        pages: darray[StepPage] = WorkingMemories::stretch(&memory.state, channel, first)
                        pages_given(&pages, written, ends, data, counts)
                    WorkingMemories::settled(&memory.state)
                    status
                error reason:
                    StoreStatuses::of(reason)

        def newest(memory: mutable HostMemory&, channel: i64, key: view[u8], written: mutable view[i64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if not channel_there(memory, channel) or written.len != 1
            return sought(Entries::newest(&memory.state.entries, channel, key), written) if not memory.state.shapes[channel].paged
            catch WorkingMemories::newest_page(&memory.state, channel, key):
                found: sought(found, written)
                error reason: StoreStatuses::of(reason)

        def pin(memory: mutable HostMemory&, channel: i64, written: i64) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if not channel_there(memory, channel)
            if not memory.state.shapes[channel].paged:
                return Success if pinned_entry(&memory.state.entries, Entries::number(&memory.state.entries, channel, written)) else Absent
            catch kept_page(&memory.state, channel, written):
                there: Success if there else Absent
                error reason: StoreStatuses::of(reason)

        def release(memory: mutable HostMemory&, channel: i64, written: i64) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if not channel_there(memory, channel)
            if not memory.state.shapes[channel].paged:
                _ = Entries::number(&memory.state.entries, channel, written) >= 0 and Entries::released(&memory.state.entries, Entries::number(&memory.state.entries, channel, written))
                return Success
            catch WorkingMemories::release_page(&memory.state, channel, written):
                _: Success
                error reason: StoreStatuses::of(reason)

        def flush(memory: mutable HostMemory&) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            catch WorkingMemories::flushed(&memory.state):
                _: Success
                error reason: StoreStatuses::of(reason)

        def advance(memory: mutable HostMemory&, step: mutable view[i64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if step.len != 1
            catch WorkingMemories::advanced(&memory.state):
                _: stepped(memory, step)
                error reason: StoreStatuses::of(reason)

        def steps(memory: mutable HostMemory&, sizes: view[i64], payload: view[u8], step: mutable view[i64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if step.len != 1 or not (any shape in memory.state.shapes where shape.paged)
            catch WorkingMemories::advanced_encoded(&memory.state, sizes, payload):
                _: stepped(memory, step)
                error reason: StoreStatuses::of(reason)

        def rule(memory: mutable HostMemory&, rule: u32) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if rule > 2
            memory.state.rule <- KeepingRule.Oldest if rule == 0 else KeepingRule.Recent if rule == 1 else KeepingRule.Asked
            Success

        def fetch_ahead(memory: mutable HostMemory&, limits: TogetherLimits) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if limits.partners < 0 or limits.partners > 1024 or not (limits.share >= 0.0 and limits.share <= 1.0) or limits.least < 0 or limits.items < 0 or limits.most < 0
            memory.ahead <- limits
            memory.state.listening <- limits.partners > 0
            Success

        def owed(memory: mutable HostMemory&, count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if count.len != 1
            asked: i64 = WorkingMemories::owed(&memory.state)
            noted(count, memory.state.cache.ledger.held.count if asked >= 0 else -1)

        def candidates(memory: mutable HostMemory&, pages: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if pages.len.i64() != 9 * memory.state.cache.ledger.held.count
            for place, page in WorkingMemories::candidates(&memory.state, 0).enumerate() |pages|:
                columns: i64[9] = [page.channel, page.address, page.use.written, page.use.reads, page.use.recalled, page.use.last[0], page.use.last[1], page.use.last[2], page.use.last[3]]
                for column in 0..<9 |pages|:
                    pages[9 * place + column] <- columns[column]
            Success

        def score(memory: mutable HostMemory&, scores: view[f64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic]:
            catch WorkingMemories::scored(&memory.state, 0, scores):
                _: Success
                error reason: Shape

        def paging(memory: mutable HostMemory&, counts: mutable view[i64]) -> i32 can[Abort.Panic]:
            return Shape if counts.len != 6
            values: i64[6] =
                found: PagingCounts = memory.state.counts
                [memory.state.cache.ledger.bytes, memory.state.cache.ledger.held.count, found.disk_reads, found.misses, found.fetched_ahead, found.disk_microseconds.i64()]
            for place in 0..<6 |counts|:
                counts[place] <- values[place]
            Success

        def note(memory: mutable HostMemory&, name: view[u8], value: view[u8], life: i64) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if life != -1 and life < 1
            said(memory, Notes::written(&memory.notes, name, life), value)

        def recall(memory: mutable HostMemory&, name: view[u8], age: mutable view[i64], size: mutable view[i64], value: mutable view[u8]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if age.len != 1 or size.len != 1
            number: i64 = Notes::number(&memory.notes, name)
            return Absent if number < 0
            age[0] <- Notes::age(&memory.notes, number)
            copied(Entries::item(&memory.sayings, Entries::number(&memory.sayings, number, 0)), size, value)

        def forget(memory: mutable HostMemory&, name: view[u8]) -> i32 can[Memory.Allocate, Abort.Panic]:
            unnoted(memory, Notes::number(&memory.notes, name))
