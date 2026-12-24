# Copy one committed generation into an exclusive destination. Old snapshots
# keep their original file and offsets. No source bytes are ever recycled.
struct CompactLayout:
    manifest: u64
    entries: usize

extend IndexedPages:
    public:
        def compact_to(path: cstr, destination: cstr, expected: PageReceipt, budget: usize, output_bytes: u64) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            source: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(source)
            header: DirectoryHeader = try opened_header(source, budget)
            raise RootError.Conflict if expected.store != header.root.store or expected.generation != header.root.generation or expected.transaction != header.root.transaction or expected.clock != header.clock
            layout: CompactLayout = try measured(source, header, output_bytes)
            raise RootError.Conflict if expected.entries != layout.entries
            can WriteGeneration with CompactGeneration(source, header, layout):
                _ = try StorePublication::create_exclusive(destination)
                return expected

        # Write what the newest whole snapshot of a damaged store holds to a new file, under that snapshot's receipt. A
        # snapshot is whole where its root, its directory and all its pages have their checksums. The file keeps the one
        # before the newest, whose bytes no later write touched. The damaged file stays as it is.
        def recovered_to(path: cstr, destination: cstr, budget: usize) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            source: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(source)
            raise RootError.Storage if not PosixFile::lock_shared(source)
            for base in (try StoreRecovery::kept_roots(source)) |source|:
                if (try salvaged(source, base, destination, budget)) is receipt:
                    return receipt
            raise RootError.Corrupt

        # Read every page of the newest snapshot, and give how many there are and what they take.
        def checked(path: cstr, budget: usize) -> (receipt: PageReceipt, bytes: u64) error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            stream: mutable heap void& = get fopen(path.cast[u8&], "rb") else raise RootError.Storage
            defer block:
                _ = fclose(stream)
            directory: PageDirectory = |stream|
                empty: LookupIndex = LookupIndex{heads: {}, links: []}
                scan: DirectoryScan = try read_directory(stream, budget, DirectoryMode.Full, &empty)
                scan.directory
            bytes: u64 = |stream|
                buffer: mutable darray[u8] = [0 for _ in 0..<65536]
                for item in directory.entries |stream, buffer, bytes: u64 = 0| -> bytes:
                    try checked_page(stream, item, buffer[:])
                    bytes += item.length
            (receipt: PageReceipts::of(&directory), bytes: bytes)

    private:
        # Nothing where the snapshot is damaged.
        def salvaged(source: mutable void&, base: CheckpointBase, destination: cstr, budget: usize) -> PageReceipt? error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            catch snapshot_copied(source, base, destination, budget):
                receipt: receipt
                error failure:
                    raise failure if failure != RootError.Corrupt
                    null

        def snapshot_copied(source: mutable void&, base: CheckpointBase, destination: cstr, budget: usize) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Corrupt if (try StoreRecovery::manifest_checksum(source, base.root)) != base.root.checksum
            header: DirectoryHeader = try directory_header(source, base, budget)
            layout: CompactLayout = try measured(source, header, budget.u64())
            can WriteGeneration with CompactGeneration(source, header, layout):
                _ = try StorePublication::create_exclusive(destination)
                return PageReceipt{store: header.root.store, generation: header.root.generation, transaction: header.root.transaction, clock: header.clock, entries: layout.entries}

        def checked_page(stream: mutable void&, item: PageExtent, buffer: mutable view[u8]) -> void error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires buffer.len > 0
            raise RootError.Storage if item.length > 0 and fseek(stream, item.offset.isize(), FILEIO_SEEK_SET) != 0
            checksum: u64 =
                while remaining > 0 |remaining: u64 = item.length, digest: u64 = 0, stream, buffer| -> digest:
                    size: usize = remaining.usize() if remaining < buffer.len.u64() else buffer.len
                    raise RootError.Storage if fread((&buffer[0]).cast[mutable void&], 1, size, stream) != size
                    digest <- StoreRoots::checksum(buffer[0:size], digest)
                    remaining <- remaining - size.u64()
            raise RootError.Corrupt if checksum != item.checksum

        handler static CompactGeneration(source: mutable void&, header: DirectoryHeader, layout: CompactLayout) for WriteGeneration:
            def write_generation(target: mutable void&) -> StoreRoot error[RootError]:
                return relocated(source, target, header, layout) can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]

        # Reserve the exact directory length before creating any output.
        def measured(source: mutable void&, header: DirectoryHeader, output_bytes: u64) -> CompactLayout error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            limit: u64 = output_bytes if output_bytes < 0x7fffffffffffffff else 0x7fffffffffffffff
            raise RootError.Exhausted if limit < StoreRoots::DataStart + 16
            while cursor < header.root.length |cursor: mutable u64 = 16, window: mutable DirectoryWindow = DirectoryWindow{start: 0, bytes: []}, previous: mutable PageExtent? = null, entries: mutable usize = 0, offset: mutable u64 = StoreRoots::DataStart, source| -> CompactLayout{manifest: offset, entries: entries}:
                raise RootError.Corrupt if cursor < 16
                leaf: DirectoryLeaf = try DirectoryBlocks::decoded(source, header, &window, cursor, header.entry_limit - entries, previous, false)
                cursor <- leaf.next
                previous <- leaf.items[leaf.block.count - 1]
                entries += leaf.block.count
                raise RootError.Exhausted if entries.u64() > (limit - 16 - offset) / 40
                available: u64 = limit - 16 - 40 * entries.u64()
                for item in leaf.items[0:leaf.block.count] |offset|:
                    raise RootError.Exhausted if item.length > available - offset
                    offset += item.length

        def relocated(source: mutable void&, target: mutable void&, header: DirectoryHeader, layout: CompactLayout) -> StoreRoot error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if not PosixFile::lock_exclusive(target)
            root: StoreRoot = |source, target|
                checksum: u64 = try copied_directory(source, target, header, layout)
                StoreRoot{store: header.root.store, generation: header.root.generation, transaction: header.root.transaction, offset: layout.manifest, length: 16 + 40 * layout.entries.u64(), checksum: checksum}
            raise RootError.Storage if not PosixFile::synchronize(target)
            try StorePublication::install(target, root)
            root

        def copied_directory(source: mutable void&, target: mutable void&, header: DirectoryHeader, layout: CompactLayout) -> u64 error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            checksum, copied, total = |source, target|
                initial: u64 = |target|
                    prefix: u8[16] =
                        for shift in 0..<8 |bytes: mutable u8[16] = []| -> bytes:
                            bytes[shift] <- StoreRoots::word_byte(DirectoryBlocks::Flat, shift.usize())
                            bytes[8 + shift] <- StoreRoots::word_byte(header.clock, shift.usize())
                    try placed(target, layout.manifest, prefix[0:16])
                    StoreRoots::checksum(prefix[0:16])
                while cursor < header.root.length |cursor: mutable u64 = 16, window: mutable DirectoryWindow = DirectoryWindow{start: 0, bytes: []}, previous: mutable PageExtent? = null, entries: mutable usize = 0, offset: mutable u64 = StoreRoots::DataStart, checksum: mutable u64 = initial, buffer: mutable u8[65536] = [], source, target| -> (checksum, offset, entries):
                    raise RootError.Corrupt if cursor < 16
                    leaf: DirectoryLeaf = try DirectoryBlocks::decoded(source, header, &window, cursor, layout.entries - entries, previous, false)
                    cursor <- leaf.next
                    previous <- leaf.items[leaf.block.count - 1]
                    raise RootError.Storage if fseek(target, offset.isize(), FILEIO_SEEK_SET) != 0
                    checksum <- |source, target, offset, buffer|
                        bytes: mutable u8[4000] = []
                        for index, item in leaf.items[0:leaf.block.count].enumerate() |source, target, bytes, offset, buffer|:
                            raise RootError.Corrupt if item.length > layout.manifest - offset
                            try copied_page(source, target, item, buffer[0:65536])
                            words: u64[5] = [item.channel, item.address, offset, item.length, item.checksum]
                            offset += item.length
                            for field, word in words.enumerate() |bytes|:
                                bytes[40 * index + 8 * field:40 * index + 8 * field + 8] <-
                                    [StoreRoots::word_byte(word, shift.usize()) for shift in 0..<8]
                        encoded: view[u8] = bytes[0:40 * leaf.block.count]
                        raise RootError.Corrupt if encoded.len == 0
                        try placed(target, layout.manifest + 16 + 40 * entries.u64(), encoded)
                        StoreRoots::checksum(encoded, checksum)
                    entries += leaf.block.count
            raise RootError.Corrupt if copied != layout.manifest or total != layout.entries
            checksum

        def copied_page(source: mutable void&, target: mutable void&, item: PageExtent, buffer: mutable view[u8]) -> void error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires buffer.len > 0
            raise RootError.Storage if item.length > 0 and fseek(source, item.offset.isize(), FILEIO_SEEK_SET) != 0
            checksum: u64 =
                while remaining > 0 |remaining: mutable u64 = item.length, buffer, digest: mutable u64 = 0, source, target| -> digest:
                    size: usize = remaining.usize() if remaining < buffer.len.u64() else buffer.len
                    raise RootError.Storage if fread((&buffer[0]).cast[mutable void&], 1, size, source) != size
                    digest <- StoreRoots::checksum(buffer[0:size], digest)
                    raise RootError.Storage if fwrite((&buffer[0]).cast[void&], 1, size, target) != size
                    remaining <- remaining - size.u64()
            raise RootError.Corrupt if checksum != item.checksum

        def placed(target: mutable void&, offset: u64, bytes: view[u8]) -> void error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires bytes.len > 0
            raise RootError.Storage if fseek(target, offset.isize(), FILEIO_SEEK_SET) != 0 or fwrite((&bytes[0]).cast[void&], 1, bytes.len, target) != bytes.len
