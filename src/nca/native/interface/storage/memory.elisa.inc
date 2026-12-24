"""
The C interface of working memory: named channels that hold the past by step, and a scratchpad of notes.

`memory_open` gives a handle to a memory the library holds until `memory_close`. Its path is that of a store made by
`store_create`, or empty for a memory that ends with the handle. A memory on a store goes on from the store's clock.
`bytes` and `entries` are the most that paged channels may hold in memory, or -1 for no limit; what does not fit is
read from the store when it is asked for. The use of the last `history` pages that left is recalled. The scratchpad
holds `notes` notes at most, or any number where that is -1.

`memory_channel` adds a channel, which serves what it was written in its last `limit` steps, or ever where that is
nought. A `paged` one is kept in the store, any other in memory. Name the channels in the same way each time a store is
opened. `memory_write` gives this step's entry to a channel, at most one a step, and with `keyed` a key that
`memory_newest` finds it by. `memory_at` reads the entry of a step, and `memory_recent` those of the last `steps` steps,
the oldest first: `written` and `ends` receive their steps and where their bytes end, and `counts` how many entries and
bytes there are. Where an array is too small the call answers 162, tells the sizes and leaves the rest to a second call.
161 is the answer where a channel holds nothing at that step. `memory_pin` keeps an entry past its channel's limit until
`memory_release`.

`memory_advance` ends the step. What paged channels were written is on disk, all of it, when the call answers 0, and if
the process is killed before that the store holds none of the step. Where it fails nothing has changed, and it may be
called again, except that after status 5 the store has to be opened anew. `memory_flush` writes the step's entries
without ending it. `memory_steps` writes many whole steps in one transaction: `sizes` has the length of each paged
channel's bytes and key at each step, or -1 where there is none. One process may write records to the store meanwhile,
but not another memory: whoever loses the race is answered 3.

`memory_rule` says which pages leave when they take too much: 0 those touched longest ago, 1 those read longest ago, 2
those the host scores highest, as the ones that will wait longest to be read. With rule 2, call `memory_owed` after
each call that reads, writes or advances: while it gives a count that is not -1, `memory_candidates` fills 9 numbers for
each page (channel, step, step written, reads, reads recalled and the steps of the last four), and `memory_score` takes
the scores in that order.

`memory_ahead` has a page that is missed fetched together with up to `partners` pages of its channel which were read in
the same steps as it, in at least `share` of its uses and `least` times. That is counted for the `items` pages read
last, and of a step for its first `most` reads; 8, 0.5, 2, 65536 and 16 are fair choices, and no partners turn it off.
No rule changes what is read, only what it costs.

`memory_note` leaves a note under a name for `life` steps, or with -1 for good, in place of the one before it.
`memory_recall` reads it with its age in steps. `memory_paging` tells the bytes and pages held, the reads of the store,
the misses, the pages fetched ahead and the microseconds the store took.
"""
include "../../memory/host.elisa.inc"

extern calloc(count: usize, size: usize) -> uintptr

module MemoryInterface:
    private:
        const Shape: i32 = 20

        def at(handle: uintptr) -> mutable WorkingMemory& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable WorkingMemory&] can Unsafe.PointerCast

        # Move a memory to an address of its own.
        def settled(memory: WorkingMemory, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(WorkingMemory))
                assert address != 0
                _ =
                    place: mutable WorkingMemory& = at(address)
                    place[0] <- move memory
                address
            0

        def dropped(memory: WorkingMemory) -> void can[Memory.Release]:
            destroy memory

    public:
        def open(path: cstr, bytes: i64, entries: i64, history: i64, notes: i64, handle: mutable view[uintptr]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            return Shape if handle.len != 1 or bytes < -1 or entries < -1 or history < 0 or notes < -1 or notes == 0
            can StoreAccess with StoreAccesses::Unrestricted():
                catch HostMemories::opened(path, CacheLimits{bytes: bytes, entries: entries, spare: 0.0, history: history}, notes):
                    memory: settled(move memory, handle)
                    error reason: MemoryStatuses::of(reason)

        def close(handle: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if handle == 0
            region place_scope:
                place: mutable WorkingMemory& = at(handle)
                dropped(move place[0])
            free(handle.cast[heap void&] can Unsafe.PointerCast)

        def channel(handle: uintptr, name: view[u8], limit: i64, paged: u32, number: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::add_channel(at(handle), name, limit, paged != 0, number)

        def step(handle: uintptr, step: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            Shape if handle == 0 else HostMemories::step(at(handle), step)

        def write(handle: uintptr, channel: i64, value: view[u8], keyed: u32, key: view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::write(at(handle), channel, value, keyed != 0, key)

        def read(handle: uintptr, channel: i64, written: i64, size: mutable view[i64], data: mutable view[u8]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::read(at(handle), channel, written, size, data)

        def recent(handle: uintptr, channel: i64, steps: i64, written: mutable view[i64], ends: mutable view[i64], data: mutable view[u8], counts: mutable view[i64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::recent(at(handle), channel, steps, written, ends, data, counts)

        def newest(handle: uintptr, channel: i64, key: view[u8], written: mutable view[i64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::newest(at(handle), channel, key, written)

        def pin(handle: uintptr, channel: i64, written: i64) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::pin(at(handle), channel, written)

        def release(handle: uintptr, channel: i64, written: i64) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::release(at(handle), channel, written)

        def flush(handle: uintptr) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::flush(at(handle))

        def advance(handle: uintptr, step: mutable view[i64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::advance(at(handle), step)

        def steps(handle: uintptr, sizes: view[i64], payload: view[u8], step: mutable view[i64]) -> i32 can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::steps(at(handle), sizes, payload, step)

        def rule(handle: uintptr, rule: u32) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            Shape if handle == 0 else HostMemories::rule(at(handle), rule)

        def ahead(handle: uintptr, partners: i64, share: f64, least: i64, items: i64, most: i64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            Shape if handle == 0 else HostMemories::fetch_ahead(at(handle), FetchingAhead{partners: partners, share: share, least: least, items: items, most: most})

        def owed(handle: uintptr, count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            Shape if handle == 0 else HostMemories::owed(at(handle), count)

        def candidates(handle: uintptr, pages: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            Shape if handle == 0 else HostMemories::candidates(at(handle), pages)

        def score(handle: uintptr, scores: view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            Shape if handle == 0 else HostMemories::score(at(handle), scores)

        def paging(handle: uintptr, counts: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            Shape if handle == 0 else HostMemories::paging(at(handle), counts)

        def note(handle: uintptr, name: view[u8], value: view[u8], life: i64) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::note(at(handle), name, value, life)

        def recall(handle: uintptr, name: view[u8], age: mutable view[i64], size: mutable view[i64], value: mutable view[u8]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::recall(at(handle), name, age, size, value)

        def forget(handle: uintptr, name: view[u8]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            can StoreAccess with StoreAccesses::Unrestricted():
                return Shape if handle == 0 else HostMemories::forget(at(handle), name)

export fn elisa_agent_memory_open(path: cstr, bytes: i64, entries: i64, history: i64, notes: i64, memory: mutable view[uintptr]) -> i32 = MemoryInterface::open
export fn elisa_agent_memory_close(memory: uintptr) -> void = MemoryInterface::close
export fn elisa_agent_memory_channel(memory: uintptr, name: view[u8], limit: i64, paged: u32, number: mutable view[i64]) -> i32 = MemoryInterface::channel
export fn elisa_agent_memory_step(memory: uintptr, step: mutable view[i64]) -> i32 = MemoryInterface::step
export fn elisa_agent_memory_write(memory: uintptr, channel: i64, value: view[u8], keyed: u32, key: view[u8]) -> i32 = MemoryInterface::write
export fn elisa_agent_memory_at(memory: uintptr, channel: i64, written: i64, size: mutable view[i64], data: mutable view[u8]) -> i32 = MemoryInterface::read
export fn elisa_agent_memory_recent(memory: uintptr, channel: i64, steps: i64, written: mutable view[i64], ends: mutable view[i64], data: mutable view[u8], counts: mutable view[i64]) -> i32 = MemoryInterface::recent
export fn elisa_agent_memory_newest(memory: uintptr, channel: i64, key: view[u8], written: mutable view[i64]) -> i32 = MemoryInterface::newest
export fn elisa_agent_memory_pin(memory: uintptr, channel: i64, written: i64) -> i32 = MemoryInterface::pin
export fn elisa_agent_memory_release(memory: uintptr, channel: i64, written: i64) -> i32 = MemoryInterface::release
export fn elisa_agent_memory_flush(memory: uintptr) -> i32 = MemoryInterface::flush
export fn elisa_agent_memory_advance(memory: uintptr, step: mutable view[i64]) -> i32 = MemoryInterface::advance
export fn elisa_agent_memory_steps(memory: uintptr, sizes: view[i64], payload: view[u8], step: mutable view[i64]) -> i32 = MemoryInterface::steps
export fn elisa_agent_memory_rule(memory: uintptr, rule: u32) -> i32 = MemoryInterface::rule
export fn elisa_agent_memory_ahead(memory: uintptr, partners: i64, share: f64, least: i64, items: i64, most: i64) -> i32 = MemoryInterface::ahead
export fn elisa_agent_memory_owed(memory: uintptr, count: mutable view[i64]) -> i32 = MemoryInterface::owed
export fn elisa_agent_memory_candidates(memory: uintptr, pages: mutable view[i64]) -> i32 = MemoryInterface::candidates
export fn elisa_agent_memory_score(memory: uintptr, scores: view[f64]) -> i32 = MemoryInterface::score
export fn elisa_agent_memory_paging(memory: uintptr, counts: mutable view[i64]) -> i32 = MemoryInterface::paging
export fn elisa_agent_memory_note(memory: uintptr, name: view[u8], value: view[u8], life: i64) -> i32 = MemoryInterface::note
export fn elisa_agent_memory_recall(memory: uintptr, name: view[u8], age: mutable view[i64], size: mutable view[i64], value: mutable view[u8]) -> i32 = MemoryInterface::recall
export fn elisa_agent_memory_forget(memory: uintptr, name: view[u8]) -> i32 = MemoryInterface::forget
