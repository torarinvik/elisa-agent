include "std:posix_file.elisa"
include "./roots.elisa.inc"

# Inspect a store under a shared lock through a single file handle. No writes, truncation,
# or allocation proportional to file length.
module StoreRecovery:
    public:
        def inspect(path: cstr) -> StoreRoot error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            catch locked_read(stream):
                root:
                    raise RootError.Storage if fclose(stream) != 0
                    root
                error failure:
                    _ = fclose(stream)
                    raise failure

    private:
        def locked_read(stream: mutable void&) -> StoreRoot error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if not PosixFile::lock_shared(stream)
            try read_root(stream)

    public:
        def read_root(stream: mutable void&) -> StoreRoot error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            root: StoreRoot = try descriptor(stream)
            raise RootError.Corrupt if (try manifest_checksum(stream, root)) != root.checksum
            root

        # Only for a writer holding an already verified snapshot. The
        # publisher still checks the complete manifest under exclusive lock.
        def matched(stream: mutable void&, expected: StoreRoot, transaction: u64, payload: u64) -> u64? error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            prior, start = |stream|
                current: StoreRoot = try descriptor(stream)
                raise RootError.Conflict if current.store != expected.store
                if current.generation == expected.generation:
                    raise RootError.Conflict if not identical(current, expected)
                    return null
                # A lost acknowledgement can leave the exact successor installed.
                # Recover its original append position even with a later orphan tail.
                raise RootError.Conflict if current.generation == 0 or current.generation - 1 != expected.generation or current.transaction != transaction
                raise RootError.Conflict if current.offset < payload
                prior: StoreRoot = |stream|
                    slot: mutable u8[64] = []
                    even: bool = expected.generation % 2 == 0
                    raise RootError.Storage if fseek(stream, 0 if even else StoreRoots::SlotBytes.isize(), FILEIO_SEEK_SET) != 0
                    raise RootError.Storage if fread((&slot[0]).cast[mutable void&], 1, 64, stream) != 64
                    if even:
                        try StoreRoots::selected(slot[0:64], slot[0:0], current.offset)
                    else:
                        try StoreRoots::selected(slot[0:0], slot[0:64], current.offset)
                (prior, current.offset - payload)
            raise RootError.Conflict if not identical(prior, expected) or prior.offset + prior.length > start
            if (try manifest_checksum(stream, prior)) == prior.checksum:
                start
            else:
                raise RootError.Corrupt

    private:
        def identical(left: StoreRoot, right: StoreRoot) -> bool:
            left.store == right.store and left.generation == right.generation and left.transaction == right.transaction and left.offset == right.offset and left.length == right.length and left.checksum == right.checksum

        def descriptor(stream: mutable void&) -> StoreRoot error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if fseek(stream, 0, FILEIO_SEEK_END) != 0
            size: i64 = ftell(stream)
            raise RootError.Storage if size < 0
            raise RootError.Corrupt if size < StoreRoots::DataStart.i64()
            even: mutable u8[64] = []
            odd: mutable u8[64] = []
            raise RootError.Storage if fseek(stream, 0, FILEIO_SEEK_SET) != 0 or fread((&even[0]).cast[mutable void&], 1, 64, stream) != 64
            raise RootError.Storage if fseek(stream, StoreRoots::SlotBytes.isize(), FILEIO_SEEK_SET) != 0 or fread((&odd[0]).cast[mutable void&], 1, 64, stream) != 64
            try StoreRoots::selected(even[0:64], odd[0:64], size.u64())

        def manifest_checksum(stream: mutable void&, root: StoreRoot) -> u64 error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if fseek(stream, root.offset.isize(), FILEIO_SEEK_SET) != 0
            while remaining > 0 |remaining: mutable u64 = root.length, checksum: mutable u64 = 0, buffer: mutable u8[4096] = []| -> checksum:
                count: usize = remaining.usize() if remaining < 4096 else 4096
                raise RootError.Storage if fread((&buffer[0]).cast[mutable void&], 1, count, stream) != count
                checksum <- StoreRoots::checksum(buffer[0:count], checksum)
                remaining <- remaining - count.u64()
