include "./pages.elisa.inc"

# How a runner's store is not one that can be taken over.
const enum RunnerFault of u8:
    None
    # A channel that is none of the runner's four, or not one of pages.
    Channels
    # Pages with keys, or pinned ones, which the runner's store has no place for.
    Protected
    # Not exactly one configuration at address 0.
    Configuration
    # A checkpoint that is not the clock's.
    Checkpoint

module RunnerPages:
    private:
        const OldCheckpoint: sview = "NCAS\x01\x00\x00\x00"
        const NewCheckpoint: sview = "NCAS\x02\x00\x00\x00"

        def starts_with(data: view[u8], prefix: view[u8]) -> bool can[Abort.Panic]:
            data.len >= prefix.len and data[:prefix.len].sview() == prefix.sview()

        # An old checkpoint in the new form, which names the configuration by its digest.
        def upgraded(data: view[u8], digest: u8[32]) -> darray[u8] error[RootError] can[Memory.Allocate, Abort.Panic]:
            raise RootError.Corrupt if data.len < 16
            page: mutable darray[u8] =
                prefix: view[u8] = NewCheckpoint
                prefix.clone()
            page.extend(data[8:16])
            # How long the digest is, in four bytes.
            page.extend([(32 if place == 0 else 0).u8() for place in 0..<4])
            page.extend(digest[:])
            page.extend(data[16:])
            page

        def channel(database: JournalDatabase, name: sview, number: u64, bound: bool, digest: u8[32]) -> u8[32] error[RootError] can[PageSink, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            statement: JournalStatement = try OldRows::prepared(database, "SELECT address, encoded FROM entries WHERE channel=?1 ORDER BY address")
            defer function:
                _ = sqlite3_finalize(statement)
            try OldRows::bound(statement, 1, name)
            while try OldRows::next(statement) |known: u8[32] = digest| -> known:
                region scratch(4096):
                    data: darray[u8] = OldRows::bytes(statement, 1)
                    known <- Sha256::digest(data[:]) if number == 1
                    if bound and number == 4 and starts_with(data[:], OldCheckpoint):
                        try PageSink.take(number, (try OldRows::natural(statement, 0)).u64(), (try upgraded(data[:], known))[:])
                    else:
                        try PageSink.take(number, (try OldRows::natural(statement, 0)).u64(), data[:])

    public:
        def fault(store: OldStore&) -> RunnerFault error[RootError] can[Blocking.IO]:
            return RunnerFault.Channels if (try OldRows::number(store.database, "SELECT count(*) FROM channels WHERE kind IS NOT 'pages' OR name NOT IN ('configuration','batches','results','learned')")) != 0
            return RunnerFault.Protected if (try OldRows::number(store.database, "SELECT count(*) FROM entries WHERE pinned OR key IS NOT NULL")) != 0
            return RunnerFault.Configuration if (try OldRows::number(store.database, "SELECT count(*)=1 AND max(address)=0 FROM entries WHERE channel='configuration'")) != 1
            return RunnerFault.Checkpoint if (try OldRows::number(store.database, "SELECT count(*) FROM entries WHERE channel='learned'")) != (1 if store.totals.clock != 0 else 0)
            return RunnerFault.Checkpoint if store.totals.clock != 0 and (try OldRows::number(store.database, "SELECT max(address) FROM entries WHERE channel='learned'")) != store.totals.clock
            RunnerFault.None

        # Whether the checkpoint has the form that does not name its configuration.
        def is_old(store: OldStore&) -> bool error[RootError] can[Blocking.IO]:
            (try OldRows::number(store.database, "SELECT count(*) FROM entries WHERE channel='learned' AND substr(encoded,1,8)=x'4E43415301000000'")) != 0

        # A number for the new store that is the same whenever the same store is read.
        def identity(store: OldStore&) -> u64 can[Abort.Panic]:
            word: u64 = (word + (store.header[store.header.count - 8 + place].u64() << (8 * place).u64()) for place in 0..<8 with word: u64 = 0)
            word >> 1 if word >> 1 != 0 else 1

        # Every page. With BOUND an old checkpoint has the form that it is upgraded to.
        def all(store: OldStore&, bound: bool) -> void error[RootError] can[PageSink, Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            configured: u8[32] = try channel(store.database, "configuration", 1, bound, [])
            _ = try channel(store.database, "batches", 2, bound, configured)
            _ = try channel(store.database, "results", 3, bound, configured)
            _ = try channel(store.database, "learned", 4, bound, configured)
