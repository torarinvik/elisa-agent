include "./runner.elisa.inc"

struct CopyTerms:
    # The most pages that are compared or added together, and how many there are in all.
    batch: i64
    total: i64
    # The most bytes of a directory.
    budget: usize
    # Whether pages that are not there yet are added.
    extend: bool

struct PendingPage:
    channel: u64
    address: u64
    start: usize
    stop: usize

struct PageCopy:
    terms: CopyTerms
    receipt: mutable PageReceipt
    # How many of the pages that are there already are still to be compared.
    remaining: mutable i64
    pages: mutable darray[PendingPage]
    data: mutable darray[u8]

# Copies pages into a store in their order. What an earlier attempt has copied is compared and kept.
module PageCopies:
    private:
        def same(first: PageReceipt, second: PageReceipt) -> bool:
            first.store == second.store and first.generation == second.generation and first.transaction == second.transaction and first.clock == second.clock and first.entries == second.entries

        def before(first: PendingPage, second: PendingPage) -> bool:
            first.channel < second.channel or (first.channel == second.channel and first.address < second.address)

        # Read the pages that were gathered back. False where the store is not as it was left.
        def is_current(path: cstr, copy: PageCopy&, ends: mutable view[i64], output: mutable view[u8]) -> bool error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            points: darray[PageLookup] = [PageLookup{channel: page.channel, address: page.address} for page in copy.pages]
            same(try IndexedPages::read_into(path, &points, ends, output, copy.terms.budget), copy.receipt)

        def compare(path: cstr, copy: PageCopy&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            region scratch(4096):
                ends: mutable darray[i64] = [0 for _ in copy.pages]
                output: mutable darray[u8] = [0 for _ in copy.data]
                raise RootError.Conflict if not (try is_current(path, copy, ends[:], output[:]))
                raise RootError.Conflict if output[:].sview() != copy.data[:].sview() or (any place in 0..<ends.count where ends[place] != copy.pages[place].stop.i64())

        # The store with the pages that were gathered. What it needs for that stays in the caller's region.
        def added(path: cstr, copy: PageCopy&) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            updated: PageSnapshot =
                changes: darray[PageChange] =
                    rows: mutable darray[PendingPage] = copy.pages[:].clone()
                    sort[PendingPage](rows, before)
                    [PageChange{channel: row.channel, address: row.address, bytes: copy.data[row.start:row.stop]} for row in rows]
                try IndexedPages::apply_changes(path, CheckpointVersion.Generation(copy.receipt.store, copy.receipt.generation), copy.receipt.transaction + 1, copy.receipt.clock, &changes, copy.terms.budget)
            PageReceipts::receipt(&updated)

        def settle(path: cstr, copy: mutable PageCopy&) -> void error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            if copy.remaining == 0:
                raise RootError.Conflict if not copy.terms.extend
                region scratch(4096):
                    copy.receipt <- try added(path, copy)
            try compare(path, copy)
            copy.remaining <- copy.remaining - copy.pages.count.i64() if copy.remaining != 0
            copy.pages.clear()
            copy.data.clear()

        handler static Copying(path: cstr, copy: mutable PageCopy&) for PageSink:
            def take(channel: u64, address: u64, bytes: view[u8]) -> void error[RootError]:
                copy.pages.push(PendingPage{channel: channel, address: address, start: copy.data.count, stop: copy.data.count + bytes.len})
                copy.data.extend(bytes)
                if copy.pages.count.i64() == (copy.terms.batch if copy.remaining == 0 or copy.remaining > copy.terms.batch else copy.remaining):
                    try settle(path, copy)

        def finished(path: cstr, copy: mutable PageCopy&) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            raise RootError.Conflict if copy.remaining != 0
            if copy.pages.count != 0:
                try settle(path, copy)
            raise RootError.Conflict if copy.receipt.entries.i64() != copy.terms.total
            copy.receipt

        # The copy of a store into a file that has a prefix of its pages, or all of them.
        def begun(path: cstr, store: OldStore&, terms: CopyTerms, identity: u64) -> PageCopy error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            receipt: PageReceipt = try IndexedPages::inspect(path, terms.budget)
            raise RootError.Conflict if:
                receipt.clock != store.totals.clock.u64() or (identity != 0 and receipt.store != identity)
                receipt.entries.i64() > terms.total or (not terms.extend and receipt.entries.i64() != terms.total)
            PageCopy{terms: terms, receipt: receipt, remaining: receipt.entries.i64(), pages: [], data: []}

    public:
        # An IDENTITY of 0 is any store's.
        def store(path: cstr, source: OldStore&, terms: CopyTerms, identity: u64) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            requires terms.batch > 0
            copy: mutable PageCopy = try begun(path, source, terms, identity)
            can PageSink with Copying(path, &copy):
                try OldPages::all(source)
            try finished(path, &copy)

        def runner(path: cstr, source: OldStore&, terms: CopyTerms) -> PageReceipt error[RootError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            requires terms.batch > 0
            copy: mutable PageCopy = try begun(path, source, terms, OldPages::identity(source))
            can PageSink with Copying(path, &copy):
                try RunnerPages::all(source, not terms.extend)
            try finished(path, &copy)
