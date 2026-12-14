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
            layout: CompactLayout = try measured(source, header, budget, output_bytes)
            raise RootError.Conflict if expected.entries != layout.entries
            name: mutable darray[u8] = PosixFile::temporary_name(destination)
            target: mutable heap void& = get PosixFile::create_temporary(name[0:name.count]) else raise RootError.Storage
            temporary: cstr = (&name[0]).cast[cstr]
            catch relocated(source, target, header, layout):
                _:
                    published: bool = fclose(target) == 0 and PosixFile::link_exclusive(temporary, destination)
                    removed: bool = remove_file(temporary)
                    if not published:
                        raise RootError.Storage
                    elif not PosixFile::synchronize_parent(destination) or not removed:
                        raise RootError.Uncertain
                    else:
                        expected
                error failure:
                    _ = fclose(target)
                    _ = remove_file(temporary)
                    raise RootError.Storage if failure == RootError.Uncertain
                    raise failure

    private:
        # Reserve the exact directory length before creating any output.
        def measured(source: mutable void&, header: DirectoryHeader, budget: usize, output_bytes: u64) -> CompactLayout error[RootError] can[Blocking.IO, Abort.Panic, Unsafe.PointerCast]:
            requires budget >= 16
            limit: u64 = output_bytes if output_bytes < 0x7fffffffffffffff else 0x7fffffffffffffff
            raise RootError.Exhausted if limit < StoreRoots::DataStart + 16
            while cursor < header.root.length |cursor: mutable u64 = 16, previous: mutable PageExtent? = null, entries: mutable usize = 0, offset: mutable u64 = StoreRoots::DataStart, source| -> CompactLayout{manifest: offset, entries: entries}:
                leaf: DirectoryLeaf = try DirectoryBlocks::decoded(source, header, cursor, (budget - 16) / 40 - entries, previous, false)
                cursor <- leaf.next
                previous <- leaf.items[leaf.count - 1]
                entries += leaf.count
                raise RootError.Exhausted if entries.u64() > (limit - 16 - offset) / 40
                available: u64 = limit - 16 - 40 * entries.u64()
                for item in leaf.items[0:leaf.count] |offset|:
                    raise RootError.Exhausted if item.length > available - offset
                    offset += item.length

        def relocated(source: mutable void&, target: mutable void&, header: DirectoryHeader, layout: CompactLayout) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Storage if not PosixFile::lock_exclusive(target)
            root: StoreRoot = |source, target|
                checksum: u64 = try copied_directory(source, target, header, layout)
                StoreRoot{store: header.root.store, generation: header.root.generation, transaction: header.root.transaction, offset: layout.manifest, length: 16 + 40 * layout.entries.u64(), checksum: checksum}
            raise RootError.Storage if not PosixFile::synchronize(target)
            try StorePublication::install(target, root)

        def copied_directory(source: mutable void&, target: mutable void&, header: DirectoryHeader, layout: CompactLayout) -> u64 error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            checksum, copied, total = |source, target|
                initial: u64 = |target|
                    prefix: darray[u8] = StoreRoots::append_word([], DirectoryBlocks::Flat).append_word(header.clock)
                    try placed(target, layout.manifest, prefix[0:16])
                    StoreRoots::checksum(prefix[0:16])
                while cursor < header.root.length |cursor: mutable u64 = 16, previous: mutable PageExtent? = null, entries: mutable usize = 0, offset: mutable u64 = StoreRoots::DataStart, checksum: mutable u64 = initial, buffer: mutable u8[65536] = [], source, target| -> (checksum, offset, entries):
                    leaf: DirectoryLeaf = try DirectoryBlocks::decoded(source, header, cursor, layout.entries - entries, previous, false)
                    cursor <- leaf.next
                    previous <- leaf.items[leaf.count - 1]
                    raise RootError.Storage if fseek(target, offset.isize(), FILEIO_SEEK_SET) != 0
                    checksum <- |source, target, offset, buffer|
                        bytes: mutable u8[4000] = []
                        for index, item in leaf.items[0:leaf.count].enumerate() |source, target, bytes, offset, buffer|:
                            raise RootError.Corrupt if item.length > layout.manifest - offset
                            try copied_page(source, target, item, buffer[0:65536])
                            words: u64[5] = [item.channel, item.address, offset, item.length, item.checksum]
                            offset += item.length
                            for field, word in words.enumerate() |bytes|:
                                for shift in 0..<8 |bytes|:
                                    bytes[40 * index + 8 * field + shift] <- ((word >> (8 * shift).u64()) & 255).u8()
                        try placed(target, layout.manifest + 16 + 40 * entries.u64(), bytes[0:40 * leaf.count])
                        StoreRoots::checksum(bytes[0:40 * leaf.count], checksum)
                    entries += leaf.count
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
