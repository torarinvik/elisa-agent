# Expert libraries kept open between calls: lazy loading with least-recently-used eviction.
#
# A library opens on its first use and stays open, so a sustained workload pays for
# opening it once rather than in every call. A call may use any number of libraries.
# When it ends, the least recently used close until at most `limit` stay open, so no
# library closes while a call still holds it. The limit starts at nought, which closes
# every library at the end of the call that opened it. The table lives as long as the
# process and holds each path and handle as plain values. Calls reach it only while
# they hold the interpreter lock: no entry that opens libraries releases the lock.
module ResidentLibraries:
    private:
        struct Table:
            paths: mutable darray[sview]
            handles: mutable darray[u64]
            # The call each library was last used in, so the least recently used close first.
            used: mutable darray[i64]
            # The calls ended so far, and the most libraries kept open after a call.
            calls: i64
            limit: i64

        global mutable table: Table = zeroed

        # Where the library at `path` is resident, or -1.
        def slot_of(path: sview) -> i64 can[Abort.Panic, Global.Read]:
            can Global.Read:
                for index, name in table.paths.enumerate() |slot: mutable i64 = -1| -> slot:
                    if name == path:
                        slot <- index.i64()
                        break

        # The resident library used least recently, the first of them on a tie.
        def least_recent() -> usize can[Abort.Panic, Global.Read]:
            can Global.Read:
                for index, call in table.used.enumerate() |oldest: mutable usize = 0| -> oldest:
                    oldest <- index if call < table.used[oldest] else oldest

        # Close the resident library in `slot` and move the last one into its place.
        def evicted(slot: usize) -> bool can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write]:
            can Global{Read,Write}:
                handle: u64 = table.handles[slot]
                table.paths[slot] <- table.paths[table.paths.count - 1]
                table.handles[slot] <- table.handles[table.handles.count - 1]
                table.used[slot] <- table.used[table.used.count - 1]
                _ = table.paths.pop()
                _ = table.handles.pop()
                _ = table.used.pop()
                close_library(handle.usize().cast[void&] can Unsafe.PointerCast) == 0

    public:
        # The handle of the library at `path`, opened now unless it is resident; null if it cannot open.
        def opened(path: cstr) -> void&? can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write]:
            can Global{Read,Write}:
                slot: i64 = slot_of(sview(path, 0, -1))
                if slot >= 0:
                    table.used[slot] <- table.calls
                    table.handles[slot].usize().cast[void&] can Unsafe.PointerCast
                elif open_library(path, 2) is handle:
                    table.paths <- table.paths.push(sview(path, 0, -1))
                    table.handles <- table.handles.push((handle.cast[usize] can Unsafe.PointerCast).u64())
                    table.used <- table.used.push(table.calls)
                    handle
                else:
                    null

        # End a call: close the least recently used libraries until at most the limit stay open.
        # False if any failed to close; it is no longer resident either way.
        def settled() -> bool can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write]:
            can Global{Read,Write}:
                closed: bool = for _ in 0..<table.handles.count |closed: mutable bool = true| -> closed:
                    break if table.handles.count.i64() <= table.limit
                    closed <- evicted(least_recent()) and closed
                table.calls <- table.calls + 1
                closed

        # Keep at most `limit` libraries open between calls, closing the least recently used now.
        def kept(limit: i64) -> bool can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write]:
            requires limit >= 0
            can Global{Read,Write}:
                table.limit <- limit
                settled()

        # How many libraries are open now.
        def resident() -> i64 can[Global.Read]:
            can Global.Read:
                table.handles.count.i64()
