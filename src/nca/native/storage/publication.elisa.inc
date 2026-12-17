include "./recovery.elisa.inc"

# A null predecessor means exclusive creation. A retry of an update must
# supply the same predecessor, transaction identifier and manifest.
struct Publication:
    store: u64
    previous: u64?
    transaction: u64

# Writers synchronize their contents before returning. The publisher owns
# the temporary file and is solely responsible for making it visible.
effect WriteGeneration:
    def write_generation(target: mutable void&) -> StoreRoot error[RootError]

module StorePublication:
    private:
        handler static InitialGeneration(request: Publication, start: u64, data: view[u8], manifest: view[u8]) for WriteGeneration:
            def write_generation(target: mutable void&) -> StoreRoot error[RootError]:
                raise RootError.Conflict if manifest.len == 0
                return publish(target, request, start, data, manifest) can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]

    public:
        def commit(path: cstr, request: Publication, manifest: view[u8]) -> StoreRoot error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            try commit_extents(path, request, 0, manifest[0:0], manifest)

        # Indexed transactions append immutable extents before their directory.
        # Check the physical end under the lock, including orphaned writes.
        def commit_extents(path: cstr, request: Publication, start: u64, data: view[u8], manifest: view[u8]) -> StoreRoot error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if request.store == 0 or request.transaction == 0 or manifest.len == 0
            if request.previous == null:
                can WriteGeneration with InitialGeneration(request, start, data, manifest):
                    return try create_exclusive(path)
            stream: mutable heap void& = get fopen(path.cast[u8&], "r+b") else raise RootError.Storage
            catch publish(stream, request, start, data, manifest):
                root:
                    raise RootError.Uncertain if fclose(stream) != 0
                    root
                error failure:
                    _ = fclose(stream)
                    raise failure

        def create_exclusive(path: cstr) -> StoreRoot error[RootError] can[WriteGeneration, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            name: mutable darray[u8] = PosixFile::temporary_name(path)
            target: mutable heap void& = get PosixFile::create_temporary(name[0:name.count]) else raise RootError.Storage
            temporary: cstr = (&name[0]).cast[cstr]
            catch WriteGeneration.write_generation(target):
                root:
                    if fclose(target) != 0:
                        _ = remove_file(temporary)
                        raise RootError.Storage
                    try link_closed(temporary, path)
                    root
                error failure:
                    _ = fclose(target)
                    _ = remove_file(temporary)
                    raise RootError.Storage if failure == RootError.Uncertain
                    raise failure

        # Consumes a synchronized, closed staging file even if the destination exists.
        def link_closed(temporary: cstr, destination: cstr) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            published: bool = PosixFile::link_exclusive(temporary, destination)
            removed: bool = remove_file(temporary)
            if not published:
                raise RootError.Storage
            elif not PosixFile::synchronize_parent(destination) or not removed:
                raise RootError.Uncertain

    private:
        def publish(stream: mutable void&, request: Publication, start: u64, data: view[u8], manifest: view[u8]) -> StoreRoot error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires manifest.len > 0
            raise RootError.Storage if not PosixFile::lock_exclusive(stream)
            root: StoreRoot = |stream|
                generation: u64 = |stream|
                    if request.previous is expected:
                        current: StoreRoot = try StoreRecovery::read_root(stream)
                        raise RootError.Conflict if current.store != request.store
                        raise RootError.Exhausted if expected == 0xffffffffffffffff
                        if current.transaction == request.transaction:
                            raise RootError.Conflict if current.generation != expected + 1 or not (try matches(stream, current, manifest))
                            if start != 0:
                                raise RootError.Conflict if current.offset < start or current.offset - start != data.len.u64()
                                raise RootError.Conflict if not (try same_bytes_at(stream, start, data))
                            raise RootError.Uncertain if not PosixFile::synchronize(stream)
                            return current
                        raise RootError.Conflict if current.generation != expected
                        current.generation + 1
                    else:
                        0
                offset: u64 =
                    if generation == 0:
                        StoreRoots::DataStart
                    else:
                        raise RootError.Storage if fseek(stream, 0, FILEIO_SEEK_END) != 0
                        size: isize = ftell(stream)
                        raise RootError.Storage if size < 0
                        size.u64()
                raise RootError.Conflict if (start != 0 or data.len != 0) and start != offset
                raise RootError.Exhausted if data.len.u64() > 0x7fffffffffffffff - offset
                raise RootError.Exhausted if manifest.len.u64() > 0x7fffffffffffffff - offset - data.len.u64()
                StoreRoot{store: request.store, generation: generation, transaction: request.transaction, offset: offset + data.len.u64(), length: manifest.len.u64(), checksum: StoreRoots::checksum(manifest)}
            raise RootError.Storage if data.len > 0 and not written(stream, start, data)
            raise RootError.Storage if not persisted(stream, root.offset, manifest)
            try StorePublication::install(stream, root)
            root

    public:
        # The caller holds the exclusive lock and has synchronized every
        # referenced byte. A descriptor write failure has an uncertain outcome.
        def install(stream: mutable void&, root: StoreRoot) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            record: u8[64] = try StoreRoots::descriptor(root)
            raise RootError.Uncertain if not persisted(stream, (root.generation % 2) * StoreRoots::SlotBytes, record[0:64])

    private:
        # CRC equality alone cannot establish an idempotent retry.
        def matches(stream: mutable void&, root: StoreRoot, manifest: view[u8]) -> bool error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            return false if not StoreRoots::verified(root, manifest)
            try same_bytes_at(stream, root.offset, manifest)

        def same_bytes_at(stream: mutable void&, offset: u64, manifest: view[u8]) -> bool error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if fseek(stream, offset.isize(), FILEIO_SEEK_SET) != 0
            while position < manifest.len |position: mutable usize = 0, buffer: mutable u8[4096] = [], equal: mutable bool = true| -> equal:
                count: usize = manifest.len - position if manifest.len - position < 4096 else 4096
                raise RootError.Storage if fread((&buffer[0]).cast[mutable void&], 1, count, stream) != count
                equal <- not (any index in 0..<count where buffer[index] != manifest[position + index])
                break if not equal
                position <- position + count

        def persisted(stream: mutable void&, offset: u64, bytes: view[u8]) -> bool can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires bytes.len > 0
            written(stream, offset, bytes) and PosixFile::synchronize(stream)

        def written(stream: mutable void&, offset: u64, bytes: view[u8]) -> bool can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires bytes.len > 0
            fseek(stream, offset.isize(), FILEIO_SEEK_SET) == 0 and fwrite((&bytes[0]).cast[void&], 1, bytes.len, stream) == bytes.len
