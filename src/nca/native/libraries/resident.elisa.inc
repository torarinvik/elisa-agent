# Expert libraries kept open between calls: lazy loading with least-recently-used eviction.
#
# A library opens on its first use and stays open, so a sustained workload pays for
# opening it once rather than in every call. A call may use any number of libraries.
# When it ends, the least recently used close until at most `limit` stay open, so no
# library closes while a call still holds it. A limit of nought closes every library at the
# end of the call that opened it. Each opening leaves some memory with the system's loader,
# so a program that runs for long keeps at least the libraries that its calls use. The table
# lives as long as the process and keeps its own copy of each path, so a caller may free a
# path once its call returns. Calls reach it only while they hold the interpreter lock: no
# entry that opens libraries releases the lock.
module ResidentLibraries:
    private:
        # An open library: where its path ends among the names, its handle, and the call that it was last used in, so the
        # least recently used close first.
        struct Resident:
            end: i64
            handle: u64
            used: mutable i64

        struct Table:
            # The resident libraries' paths one after another, in slot order.
            names: mutable darray[u8]
            libraries: mutable darray[Resident]
            # The calls ended so far.
            calls: mutable i64

        global mutable table: Table = zeroed
        # The most libraries kept open after a call.
        global mutable limit: i64 = 64

        # Where the path of the library in `slot` starts in `table.names`.
        def start_of(slot: usize) -> i64 can[Abort.Panic, Global.Read]:
            can Global.Read:
                0 if slot == 0 else table.libraries[slot - 1].end

        # Whether the library in `slot` has the path `path`.
        def named(slot: usize, path: sview) -> bool can[Abort.Panic, Global.Read]:
            can Global.Read:
                start: i64 = start_of(slot)
                table.libraries[slot].end - start == path.len and (all position in 0..<path.len where table.names[(start + position).usize()] == path[position])

        # Where the library at `path` is resident, or -1.
        def slot_of(path: sview) -> i64 can[Abort.Panic, Global.Read]:
            can Global.Read:
                for slot in 0..<table.libraries.count |found: mutable i64 = -1| -> found:
                    if named(slot, path):
                        found <- slot.i64()
                        break

        # The resident library used least recently, the first of them on a tie.
        def least_recent() -> usize can[Abort.Panic, Global.Read]:
            can Global.Read:
                for slot, library in table.libraries.enumerate() |oldest: mutable usize = 0| -> oldest:
                    oldest <- slot if library.used < table.libraries[oldest].used else oldest

        # Close the resident library in `slot`, moving the later ones and their paths down a place.
        def evicted(slot: usize) -> bool can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write]:
            can Global{Read,Write}:
                handle: u64 = table.libraries[slot].handle
                _ =
                    start: i64 = start_of(slot)
                    end: i64 = table.libraries[slot].end
                    assert 0 <= start and start <= end and end.usize() <= table.names.count
                    slot_removed(slot, path_removed(start, end))
                LibraryHandles::close(handle.usize().cast[void&] can Unsafe.PointerCast)

        # Remove the bytes from `start` to `end` from the paths, moving the later ones down, and
        # give how many were removed.
        def path_removed(start: i64, end: i64) -> i64 can[Abort.Panic, Global.Read, Global.Write]:
            requires 0 <= start and start <= end
            can Global{Read,Write}:
                for position in end.usize()..<table.names.count:
                    table.names[position - (end - start).usize()] <- table.names[position]
                for _ in start..<end:
                    _ = table.names.pop()
                end - start

        # Remove `slot`, whose path of `length` bytes is gone, moving the later slots down a
        # place, and give how many stay.
        def slot_removed(slot: usize, length: i64) -> usize can[Abort.Panic, Global.Read, Global.Write]:
            can Global{Read,Write}:
                for later in slot + 1..<table.libraries.count:
                    moved: Resident = table.libraries[later]
                    table.libraries[later - 1] <- Resident{end: moved.end - length, handle: moved.handle, used: moved.used}
                _ = table.libraries.pop()
                table.libraries.count

    public:
        # The handle of the library at `path`, opened now unless it is resident; null if it cannot open.
        def opened(path: cstr) -> void&? can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write]:
            can Global{Read,Write}:
                name: sview = path[:]
                slot: i64 = slot_of(name)
                if slot >= 0:
                    table.libraries[slot].used <- table.calls
                    table.libraries[slot].handle.usize().cast[void&] can Unsafe.PointerCast
                elif LibraryHandles::open(path) is handle:
                    table.names.extend(name[:])
                    table.libraries.push(Resident{end: table.names.count.i64(), handle: (handle.cast[usize] can Unsafe.PointerCast).u64(), used: table.calls})
                    handle
                else:
                    null

        # End a call: close the least recently used libraries until at most the limit stay open.
        # False if any failed to close; it is no longer resident either way.
        def settled() -> bool can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write]:
            can Global{Read,Write}:
                closed: bool = for _ in 0..<table.libraries.count |closed: mutable bool = true| -> closed:
                    break if table.libraries.count.i64() <= limit
                    closed <- evicted(least_recent()) and closed
                table.calls <- table.calls + 1
                closed

        # Keep at most `most` libraries open between calls, closing the least recently used now.
        def kept(most: i64) -> bool can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write]:
            requires most >= 0
            can Global{Read,Write}:
                limit <- most
                settled()

        # How many libraries are open now.
        def resident() -> i64 can[Global.Read]:
            can Global.Read:
                table.libraries.count.i64()
