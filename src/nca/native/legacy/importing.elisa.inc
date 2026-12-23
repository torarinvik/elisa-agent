include "./copying.elisa.inc"

struct ImportTerms:
    old: OldTerms
    # The most pages that are copied in one step.
    batch: i64
    # The most bytes of the new store's directory.
    budget: usize

struct ImportedStore:
    receipt: PageReceipt
    # Whether the file held what the old store holds before, so that nothing was written.
    known: bool

"""
Brings a memory store of the earlier format, an SQLite database, into a file of its own. The old store is only read. The new
file appears when it is whole, and not before: until then the copy lies beside it in a file whose name ends in `.importing`.
An import that was cut short goes on with that file, and one that ends removes it.
"""
module OldStores:
    private:
        const Absolute: sview = "file://"
        const Relative: sview = "file:"
        const Watched: sview = "?mode=ro\x00"
        const Settled: sview = "?mode=ro&immutable=1\x00"

        def with_ending(path: cstr, ending: sview) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            text: view[u8] = path[0:path.len]
            [(text[place] if place < text.len else (ending.data[place - text.len] if place < text.len + ending.len else 0)) for place in 0..<text.len + ending.len + 1]

        # Whether there is a file of that name with something in it.
        def filled(path: view[u8]) -> bool can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires path.len != 0
            size: i64 =
                stream: mutable heap void& = get fopen(&path[0], "rb") else return false
                defer block:
                    _ = fclose(stream)
                ftell(stream) if fseek(stream, 0, FILEIO_SEEK_END) == 0 else 0
            size > 0

        def is_plain(byte: u8) -> bool:
            (byte >= 'a' and byte <= 'z') or (byte >= 'A' and byte <= 'Z') or (byte >= '0' and byte <= '9') or byte == '/' or byte == '.' or byte == '-' or byte == '_'

        def hex_digit(value: u8) -> u8:
            requires value < 16
            value + (48 if value < 10 else 55)

        # The first, second or third byte of how a byte is written in an address: as itself, or as a percent sign and two digits.
        def spelled(byte: u8, place: usize) -> u8:
            requires place < 3
            return byte if is_plain(byte)
            37 if place == 0 else hex_digit(byte >> 4 if place == 1 else byte & 15)

        """
        A path as SQLite opens it for reading. A store that was closed has no log beside it, and SQLite need not lock or watch
        it: it opens some such stores for reading only if it is told so.
        """
        def address(path: cstr) -> darray[u8] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            text: mutable darray[u8] = []
            if path.len != 0 and path[0] == '/':
                text.extend(Absolute)
            else:
                text.extend(Relative)
            text.extend([spelled(path[place / 3], place % 3) for place in 0..<3 * path.len if place % 3 == 0 or not is_plain(path[place / 3])])
            if filled(with_ending(path, "-wal")[:]) or filled(with_ending(path, "-journal")[:]):
                text.extend(Watched)
            else:
                text.extend(Settled)
            text

        # Whether a name is the old store's own, or that of a file that SQLite keeps beside it.
        def is_of(source: cstr, name: cstr) -> bool can[Abort.Panic]:
            return false if name.len < source.len or name[0:source.len].sview() != source[0:source.len].sview()
            ending: sview = name[source.len:name.len].sview()
            ending == "" or ending == "-wal" or ending == "-shm" or ending == "-journal"

        def copying(store: OldStore&, terms: ImportTerms, extend: bool) -> CopyTerms:
            CopyTerms{batch: terms.batch, total: store.pages, budget: terms.budget, extend: extend}

        # The whole copy in the file STAGE, which goes on from what is there of it.
        def staged(stage: cstr, store: OldStore&, terms: CopyTerms) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            if not file_exists(stage):
                region scratch(4096):
                    changes: darray[PageChange] = [PageChange{channel: 0, address: 0, bytes: store.header[:]}]
                    _ = try IndexedPages::create(stage, OldPages::identity(store), 1, store.totals.clock.u64(), &changes, terms.budget)
            try PageCopies::store(stage, store, terms, OldPages::identity(store))

        # Whether the store at DESTINATION is this import's. One that was written to since is as well, by its number.
        def recognised(destination: cstr, store: OldStore&, terms: ImportTerms) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            found: PageReceipt = try IndexedPages::inspect(destination, terms.budget)
            catch PageCopies::store(destination, store, copying(store, terms, false), 0):
                receipt: receipt
                error reason:
                    raise reason if reason != RootError.Conflict or found.store != OldPages::identity(store)
                    found

        def copied(store: OldStore&, destination: cstr, terms: ImportTerms) -> ImportedStore error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Exhausted if terms.budget < 16 or store.pages > (terms.budget.u64() / 40).i64() or 16 + 40 * store.pages.usize() > terms.budget
            return ImportedStore{receipt: try recognised(destination, store, terms), known: true} if file_exists(destination)
            stage: darray[u8] = with_ending(destination, ".importing")
            receipt: PageReceipt =
                whole: PageReceipt = try staged((&stage[0]).cast[cstr], store, copying(store, terms, true))
                _ = try IndexedPages::compact_to((&stage[0]).cast[cstr], destination, whole, terms.budget, 0x7fffffffffffffff)
                try PageCopies::store(destination, store, copying(store, terms, false), whole.store)
            _ = remove_file((&stage[0]).cast[cstr])
            ImportedStore{receipt: receipt, known: false}

    public:
        # Open a store as it is now. Later changes to the file stay out of sight.
        def opened(path: cstr, terms: OldTerms) -> OldStore error[RootError] can[Blocking.IO, Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            name: darray[u8] = address(path)
            database: JournalDatabase = try OldRows::opened((&name[0]).cast[cstr])
            catch OldPages::begun(database, terms):
                store: store
                error reason:
                    _ = sqlite3_close(database)
                    raise reason

        def closed(store: OldStore&) -> void can[Blocking.IO]:
            _ = sqlite3_close(store.database)

        """
        Import the store at SOURCE as DESTINATION. Where DESTINATION is that import already, also one that was written to since,
        nothing happens; any other file there is refused and stays.
        """
        def imported(source: cstr, destination: cstr, terms: ImportTerms) -> ImportedStore error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            requires terms.batch > 0
            raise RootError.Conflict if is_of(source, destination)
            store: mutable OldStore = try opened(source, terms.old)
            defer function:
                closed(&store)
            try OldPages::sealed(&store)
            try copied(&store, destination, terms)
