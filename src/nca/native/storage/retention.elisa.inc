# Retention edits a logical snapshot. Both halves of an expired address
# disappear together. Surviving payloads retain their original extents.
struct Retention:
    before: i64
    change_pin: bool
    address: u64
    pinned: bool

struct RetentionPlan:
    count: usize
    released: u64
    replacement: darray[u8]

extend IndexedPages:
    private:
        def retention_plan(stream: mutable void&, directory: PageDirectory&, channel: NamedChannel, policy: Retention, budget: usize, removed: mutable view[bool], pending: view[u8]) -> RetentionPlan error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires removed.len == directory.entries.count
            if channel.kind != ChannelKind.Pages or (policy.before <= 0 and not policy.change_pin):
                return RetentionPlan{count: 0, released: 0, replacement: []}
            start, middle =
                metadata: u64 = 2 * channel.number
                (upper_bound(&directory.entries, metadata - 2, 0xffffffffffffffff), upper_bound(&directory.entries, metadata - 1, 0xffffffffffffffff))
            flags: view[PageExtent] = directory.entries[middle:middle + channel.entries.usize()]
            scratch: mutable darray[u8] =
                largest: u64 = (item.length if item.length > size else size for item in flags with size: u64 = 0)
                raise RootError.Exhausted if largest > budget.u64()
                [0 for _ in 0..<largest.usize()]
            for index, item in flags.enumerate() |stream, scratch, removed, count: mutable usize = 0, released: mutable u64 = 0, replacement: mutable darray[u8] = []| -> RetentionPlan{count: count, released: released, replacement: replacement}:
                change: bool = policy.change_pin and item.address == policy.address
                if change or (policy.before > 0 and item.address < policy.before.u64()):
                    raise RootError.Corrupt if item.length == 0
                    try staged_read(stream, directory.end_offset, pending, item, scratch[0:scratch.count])
                    raise RootError.Corrupt if scratch[0] > 3 or (scratch[0] < 2 and item.length != 1)
                    pinned: bool = policy.pinned if change else (scratch[0] & 1) != 0
                    if not pinned and (policy.before > 0 and item.address < policy.before.u64()):
                        removed[start + index] <- true
                        removed[middle + index] <- true
                        count += 1
                        released <- released + directory.entries[start + index].length + (item.length - 1)
                    elif change and pinned != ((scratch[0] & 1) != 0):
                        replacement.push(scratch[0] ^ 1)
                        for byte in scratch[1:item.length.usize()] |replacement|:
                            replacement.push(byte)
