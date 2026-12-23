"""
Byte strings that come and go in one growing array, for tables that live as long as their memory does. A table keeps
where each of its strings starts. When less than half of the array is still in use the table moves what it has to the
front, so the array stays within a constant factor of the most bytes ever held at once.
"""
include "std:collections.elisa"

struct BytePool:
    bytes: mutable darray[u8]
    # Where strings wait while a table moves them.
    waiting: mutable darray[u8]
    # How many of the bytes belong to strings that are still held.
    live: mutable usize

module BytePools:
    public:
        def empty() -> BytePool can[Memory.Allocate]:
            BytePool{bytes: [], waiting: [], live: 0}

        # Add a string and say where it starts. An empty one starts at nought, which is there in any array.
        def stored(pool: mutable BytePool&, data: view[u8]) -> usize can[Memory.Allocate, Abort.Panic]:
            return 0 if data.len == 0
            first: usize = pool.bytes.count
            pool.bytes.extend(data)
            pool.live <- pool.live + data.len
            first

        def dropped(pool: mutable BytePool&, count: usize) -> void can[Abort.Panic]:
            requires count <= pool.live
            pool.live <- pool.live - count
            if pool.live == 0:
                pool.bytes.clear()

        # Whether it is time for the table to move its strings: `moved` for each one, then `settled`.
        def sparse(pool: BytePool&) -> bool:
            pool.bytes.count > 2 * pool.live + Slack

        # Put a string where it is to wait, and say where it will start.
        def moved(pool: mutable BytePool&, first: usize, count: usize) -> usize can[Memory.Allocate, Abort.Panic]:
            return 0 if count == 0
            place: usize = pool.waiting.count
            pool.waiting.extend(pool.bytes[first:first + count])
            place

        def settled(pool: mutable BytePool&) -> void can[Memory.Allocate, Abort.Panic]:
            requires pool.waiting.count == pool.live
            pool.bytes.clear()
            pool.bytes.extend(pool.waiting[:])
            pool.waiting.clear()

    private:
        const Slack: usize = 4096
