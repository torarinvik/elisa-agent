include "std:posix_file.elisa"
include "./roots.elisa.inc"

enum CheckpointVersion:
    Generation(store: u64, generation: u64)
    Snapshot(root: StoreRoot)

struct CheckpointBase:
    root: StoreRoot
    append_offset: u64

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
            base: CheckpointBase = try verified_base(stream)
            base.root

        # The end includes orphan bytes and is valid only under this lock.
        def verified_base(stream: mutable void&) -> CheckpointBase error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            base: CheckpointBase = try descriptor(stream)
            raise RootError.Corrupt if (try manifest_checksum(stream, base.root)) != base.root.checksum
            base

        # A caller retaining the verified snapshot can skip a redundant
        # manifest scan. Generation-only writers must verify it from disk.
        def matched(stream: mutable void&, version: CheckpointVersion, transaction: u64, payload: u64) -> CheckpointBase error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            store, generation, retained = predecessor(version)
            prior, start = |stream|
                current: StoreRoot = |stream|
                    base: CheckpointBase = try descriptor(stream)
                    raise RootError.Conflict if base.root.store != store
                    if base.root.generation == generation:
                        if retained is expected:
                            raise RootError.Conflict if not identical(base.root, expected)
                        else:
                            raise RootError.Corrupt if (try manifest_checksum(stream, base.root)) != base.root.checksum
                        return base
                    base.root
                # A lost acknowledgement can leave the exact successor installed.
                # Recover its original append position even with a later orphan tail.
                raise RootError.Conflict if:
                    current.generation == 0 or current.generation - 1 != generation or current.transaction != transaction
                    current.offset < payload
                prior: StoreRoot = |stream|
                    slot: mutable u8[64] = []
                    even: bool = generation % 2 == 0
                    raise RootError.Storage if:
                        fseek(stream, 0 if even else StoreRoots::SlotBytes.isize(), FILEIO_SEEK_SET) != 0
                        fread((&slot[0]).cast[mutable void&], 1, 64, stream) != 64
                    if even:
                        try StoreRoots::selected(slot[0:64], slot[0:0], current.offset)
                    else:
                        try StoreRoots::selected(slot[0:0], slot[0:64], current.offset)
                (prior, current.offset - payload)
            raise RootError.Conflict if prior.store != store or prior.generation != generation or prior.offset + prior.length > start
            if retained is expected:
                raise RootError.Conflict if not identical(prior, expected)
            if (try manifest_checksum(stream, prior)) == prior.checksum:
                CheckpointBase{root: prior, append_offset: start}
            else:
                raise RootError.Corrupt

        # The roots of the file whose descriptors are whole and lie in it, the newest first. The caller holds a lock.
        def kept_roots(stream: mutable void&) -> darray[CheckpointBase] error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if fseek(stream, 0, FILEIO_SEEK_END) != 0
            size: i64 = ftell(stream)
            raise RootError.Storage if size < 0
            roots: darray[StoreRoot] =
                for parity in 0..<2 |stream, roots: darray[StoreRoot] = []| -> roots:
                    slot: mutable u8[64] = []
                    raise RootError.Storage if fseek(stream, 0 if parity == 0 else StoreRoots::SlotBytes.isize(), FILEIO_SEEK_SET) != 0
                    continue if fread((&slot[0]).cast[mutable void&], 1, 64, stream) != 64
                    if (try whole_root(slot[0:64] if parity == 0 else slot[0:0], slot[0:0] if parity == 0 else slot[0:64], size.u64())) is root:
                        roots.push(root)
            newest: usize = 1 if roots.count == 2 and roots[1].generation > roots[0].generation else 0
            [CheckpointBase{root: roots[(newest + place) % roots.count], append_offset: size.u64()} for place in 0..<roots.count]

    private:
        def whole_root(even: view[u8], odd: view[u8], size: u64) -> StoreRoot? error[RootError] can[Abort.Panic]:
            catch StoreRoots::selected(even, odd, size):
                root: root
                error failure:
                    raise failure if failure != RootError.Corrupt
                    null

        def predecessor(version: CheckpointVersion) -> (store: u64, generation: u64, retained: StoreRoot?):
            match version:
                CheckpointVersion.Generation(identity, number): (identity, number, null)
                CheckpointVersion.Snapshot(root): (root.store, root.generation, root)

        def identical(left: StoreRoot, right: StoreRoot) -> bool:
            left.store == right.store and left.generation == right.generation and left.transaction == right.transaction and left.offset == right.offset and left.length == right.length and left.checksum == right.checksum

        # The first bytes of every SQLite database.
        const EarlierStart: sview = "SQLite format 3\x00"

        # Refuse a file that is too short for a store.
        def refuse_short(stream: mutable void&) -> void error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if fseek(stream, 0, FILEIO_SEEK_SET) != 0
            _ = |stream|
                start: mutable u8[16] = []
                raise RootError.EarlierFormat if fread((&start[0]).cast[mutable void&], 1, 16, stream) == 16 and start[0:16].sview() == EarlierStart
            raise RootError.Corrupt

        def descriptor(stream: mutable void&) -> CheckpointBase error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if fseek(stream, 0, FILEIO_SEEK_END) != 0
            size: i64 = ftell(stream)
            raise RootError.Storage if size < 0
            if size < StoreRoots::DataStart.i64():
                try refuse_short(stream)
            root: StoreRoot = |stream|
                even: mutable u8[64] = []
                odd: mutable u8[64] = []
                raise RootError.Storage if:
                    fseek(stream, 0, FILEIO_SEEK_SET) != 0 or fread((&even[0]).cast[mutable void&], 1, 64, stream) != 64
                    fseek(stream, StoreRoots::SlotBytes.isize(), FILEIO_SEEK_SET) != 0 or fread((&odd[0]).cast[mutable void&], 1, 64, stream) != 64
                raise RootError.EarlierFormat if even[0:16].sview() == EarlierStart
                try StoreRoots::selected(even[0:64], odd[0:64], size.u64())
            CheckpointBase{root: root, append_offset: size.u64()}

    public:
        def manifest_checksum(stream: mutable void&, root: StoreRoot) -> u64 error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if fseek(stream, root.offset.isize(), FILEIO_SEEK_SET) != 0
            while remaining > 0 |remaining: mutable u64 = root.length, checksum: mutable u64 = 0, buffer: mutable u8[4096] = []| -> checksum:
                count: usize = remaining.usize() if remaining < 4096 else 4096
                raise RootError.Storage if fread((&buffer[0]).cast[mutable void&], 1, count, stream) != count
                checksum <- StoreRoots::checksum(buffer[0:count], checksum)
                remaining <- remaining - count.u64()
