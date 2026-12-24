"""
Working memory for a host that lends and takes bytes: `WorkingMemories` with a status of the C interface as each call's
answer.
"""
include "../public/memory/working.elisa"

module MemoryStatuses:
    public:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Absent: i32 = 161
        const Small: i32 = 162
        const FullPad: i32 = 163

        def of(reason: MemoryError) -> i32:
            match reason:
                MemoryError.Corrupt: 1
                MemoryError.Unsupported: 2
                MemoryError.Conflict: 3
                MemoryError.Storage: 4
                MemoryError.Uncertain: 5
                MemoryError.Exhausted: 6
                MemoryError.Capacity: 7
                MemoryError.Refused: 160
                MemoryError.NotServed: Absent
                MemoryError.EarlierFormat: 249
                # Only a program that gives its channels types hears this.
                MemoryError.OtherType: 1
                # And only one that has experts of its own hears this.
                MemoryError.Denied(_): 160

module HostMemories:
    private:
        const Budget: usize = 0x7fffffffffffffff

        def noted(output: mutable view[i64], value: i64) -> i32 can[Abort.Panic]:
            output[0] <- value
            MemoryStatuses::Success

        def channel_there(memory: WorkingMemory&, channel: i64) -> bool:
            channel >= 0 and channel.usize() < WorkingMemories::channels(memory)

        # Give a value to a host that lends DATA for it.
        def copied(value: view[u8], size: mutable view[i64], data: mutable view[u8]) -> i32 can[Abort.Panic]:
            size[0] <- value.len.i64()
            return MemoryStatuses::Small if value.len > data.len
            data[0:value.len] <- value
            MemoryStatuses::Success

        def entries_given(entries: darray[MemoryEntry]&, written: mutable view[i64], ends: mutable view[i64], data: mutable view[u8], counts: mutable view[i64]) -> i32 can[Abort.Panic]:
            counts[0] <- entries.count.i64()
            counts[1] <- (total + entry.bytes.count.i64() for entry in entries with total: i64 = 0)
            return MemoryStatuses::Small if entries.count > written.len or counts[1] > data.len.i64()
            for place, entry in entries.enumerate() |written, ends, data, start: usize = 0|:
                data[start:start + entry.bytes.count] <- entry.bytes[:]
                start += entry.bytes.count
                written[place] <- entry.step
                ends[place] <- start.i64()
            MemoryStatuses::Success

        # A limit of the C interface, which has -1 for none.
        def limit(number: i64) -> i64?:
            null if number < 0 else number

    public:
        # A memory without a store where PATH is empty. Its notes age by the same clock.
        def opened(path: cstr, limits: CacheLimits, notes: i64) -> WorkingMemory error[MemoryError] can[StoreAccess, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            given: MemoryLimits = MemoryLimits{bytes: limit(limits.bytes), entries: limit(limits.entries), spare: limits.spare, recalled: limits.history, notes: limit(notes)}
            return WorkingMemories::empty(given) if path[:].len == 0
            try WorkingMemories::opened(path, given, Budget)

        def add_channel(memory: mutable WorkingMemory&, name: view[u8], serves: i64, paged: bool, number: mutable view[i64]) -> i32 can[StoreAccess, Memory.Allocate, Abort.Panic]:
            return MemoryStatuses::Shape if number.len != 1 or serves < 0 or (paged and not memory.state.stored) or WorkingMemories::named(memory, name.sview())
            catch WorkingMemories::channel(memory, name.sview(), null if serves == 0 else serves, paged):
                added: noted(number, added.i64())
                error reason: MemoryStatuses::of(reason)

        def step(memory: mutable WorkingMemory&, step: mutable view[i64]) -> i32 can[Abort.Panic]:
            return MemoryStatuses::Shape if step.len != 1
            noted(step, WorkingMemories::step(memory))

        def write(memory: mutable WorkingMemory&, channel: i64, value: view[u8], keyed: bool, key: view[u8]) -> i32 can[StoreAccess, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return MemoryStatuses::Shape if not channel_there(memory, channel) or (not keyed and key.len != 0)
            catch WorkingMemories::write(memory, channel.usize(), value, key if keyed else null):
                _: MemoryStatuses::Success
                error reason: MemoryStatuses::of(reason)

        def read(memory: mutable WorkingMemory&, channel: i64, written: i64, size: mutable view[i64], data: mutable view[u8]) -> i32 can[StoreAccess, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return MemoryStatuses::Shape if not channel_there(memory, channel) or size.len != 1
            catch WorkingMemories::read_into(memory, channel.usize(), written, data):
                found:
                    size[0] <- (get found else return MemoryStatuses::Absent).i64()
                    MemoryStatuses::Small if size[0] > data.len.i64() else MemoryStatuses::Success
                error reason:
                    MemoryStatuses::of(reason)

        def recent(memory: mutable WorkingMemory&, channel: i64, steps: i64, written: mutable view[i64], ends: mutable view[i64], data: mutable view[u8], counts: mutable view[i64]) -> i32 can[StoreAccess, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return MemoryStatuses::Shape if not channel_there(memory, channel) or steps < 1 or written.len != ends.len or counts.len != 2
            catch WorkingMemories::recent(memory, channel.usize(), steps):
                entries: entries_given(&entries, written, ends, data, counts)
                error reason: MemoryStatuses::of(reason)

        def newest(memory: mutable WorkingMemory&, channel: i64, key: view[u8], written: mutable view[i64]) -> i32 can[StoreAccess, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return MemoryStatuses::Shape if not channel_there(memory, channel) or written.len != 1
            catch WorkingMemories::newest(memory, channel.usize(), key):
                found:
                    written[0] <- get found else -1
                    MemoryStatuses::Absent if found == null else MemoryStatuses::Success
                error reason:
                    MemoryStatuses::of(reason)

        def pin(memory: mutable WorkingMemory&, channel: i64, written: i64) -> i32 can[StoreAccess, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return MemoryStatuses::Shape if not channel_there(memory, channel)
            catch WorkingMemories::pin(memory, channel.usize(), written):
                there: MemoryStatuses::Success if there else MemoryStatuses::Absent
                error reason: MemoryStatuses::of(reason)

        def release(memory: mutable WorkingMemory&, channel: i64, written: i64) -> i32 can[StoreAccess, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return MemoryStatuses::Shape if not channel_there(memory, channel)
            catch WorkingMemories::release(memory, channel.usize(), written):
                _: MemoryStatuses::Success
                error reason: MemoryStatuses::of(reason)

        def flush(memory: mutable WorkingMemory&) -> i32 can[StoreAccess, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            catch WorkingMemories::flush(memory):
                _: MemoryStatuses::Success
                error reason: MemoryStatuses::of(reason)

        def advance(memory: mutable WorkingMemory&, step: mutable view[i64]) -> i32 can[StoreAccess, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return MemoryStatuses::Shape if step.len != 1
            catch WorkingMemories::advanced(memory):
                following: noted(step, following)
                error reason: MemoryStatuses::of(reason)

        def steps(memory: mutable WorkingMemory&, sizes: view[i64], payload: view[u8], step: mutable view[i64]) -> i32 can[StoreAccess, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return MemoryStatuses::Shape if step.len != 1 or not WorkingMemories::pages_steps(memory)
            catch WorkingMemories::advanced_by(memory, sizes, payload):
                following: noted(step, following)
                error reason: MemoryStatuses::of(reason)

        def rule(memory: mutable WorkingMemory&, rule: u32) -> i32 can[Memory.Allocate, Abort.Panic]:
            return MemoryStatuses::Shape if rule > 2
            WorkingMemories::keep_by(memory, KeepingRule.Oldest if rule == 0 else KeepingRule.Recent if rule == 1 else KeepingRule.Asked)
            MemoryStatuses::Success

        def fetch_ahead(memory: mutable WorkingMemory&, ahead: FetchingAhead) -> i32 can[Memory.Allocate, Abort.Panic]:
            return MemoryStatuses::Shape if not WorkingMemories::fair(ahead)
            WorkingMemories::fetch_ahead(memory, ahead)
            MemoryStatuses::Success

        # A host scores the pages between two calls, so it takes them and gives the scores itself.
        def owed(memory: mutable WorkingMemory&, count: mutable view[i64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic]:
            return MemoryStatuses::Shape if count.len != 1
            noted(count, WorkingMemories::paging(memory).resident_entries if WorkingMemories::over_full(memory) else -1)

        def candidates(memory: mutable WorkingMemory&, pages: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return MemoryStatuses::Shape if pages.len.i64() != 9 * WorkingMemories::paging(memory).resident_entries
            for place, page in WorkingMemories::pages(memory).enumerate() |pages|:
                columns: i64[9] = [page.channel.i64(), page.step, page.use.written, page.use.reads, page.use.recalled, page.use.last[0], page.use.last[1], page.use.last[2], page.use.last[3]]
                pages[9 * place:9 * place + 9] <- columns[:]
            MemoryStatuses::Success

        def score(memory: mutable WorkingMemory&, scores: view[f64]) -> i32 can[Memory.Allocate, Memory.Release, Abort.Panic]:
            return MemoryStatuses::Shape if scores.len.i64() != WorkingMemories::paging(memory).resident_entries
            can PageScores with GivenScores(scores):
                WorkingMemories::make_room(memory)
            MemoryStatuses::Success

        def paging(memory: mutable WorkingMemory&, counts: mutable view[i64]) -> i32 can[Abort.Panic]:
            return MemoryStatuses::Shape if counts.len != 6
            values: i64[6] =
                found: MemoryPaging = WorkingMemories::paging(memory)
                [found.resident_bytes, found.resident_entries, found.disk_reads, found.misses, found.fetched_ahead, found.disk_microseconds.i64()]
            counts[:] <- values[:]
            MemoryStatuses::Success

        def note(memory: mutable WorkingMemory&, name: view[u8], value: view[u8], life: i64) -> i32 can[StoreAccess, Memory.Allocate, Abort.Panic]:
            return MemoryStatuses::Shape if life != -1 and life < 1
            catch WorkingMemories::note(memory, name.sview(), value, limit(life)):
                noted: MemoryStatuses::Success if noted else MemoryStatuses::FullPad
                error reason: MemoryStatuses::of(reason)

        def recall(memory: mutable WorkingMemory&, name: view[u8], age: mutable view[i64], size: mutable view[i64], value: mutable view[u8]) -> i32 can[StoreAccess, Memory.Allocate, Abort.Panic]:
            return MemoryStatuses::Shape if age.len != 1 or size.len != 1
            catch WorkingMemories::recalled(memory, name.sview()):
                found:
                    note: MemoryNote = get found else return MemoryStatuses::Absent
                    age[0] <- note.age
                    copied(note.bytes[:], size, value)
                error reason:
                    MemoryStatuses::of(reason)

        def forget(memory: mutable WorkingMemory&, name: view[u8]) -> i32 can[StoreAccess, Memory.Allocate, Abort.Panic]:
            catch WorkingMemories::forget(memory, name.sview()):
                _: MemoryStatuses::Success
                error reason: MemoryStatuses::of(reason)

# The scores that a host gave for the pages it was told of.
handler static GivenScores(scores: view[f64]) for PageScores:
    def scored(pages: view[MemoryPage], step: i64) -> darray[f64]:
        [score for score in scores]
