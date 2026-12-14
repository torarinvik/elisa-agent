struct BatchStore:
    path: cstr
    directory: mutable PageDirectory

module BatchStorage:
    public:
        const Configuration: u64 = 1
        const Batches: u64 = 2
        const Results: u64 = 3
        const LearnedState: u64 = 4

        def opened(path: cstr) -> BatchStore error[RunnerError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            catch IndexedPages::opened(path, DirectoryBudget):
                directory:
                    try checked(&directory)
                    BatchStore{path: path, directory: directory}
                error failure:
                    raise RunnerError.Store

        def latest(store: BatchStore&, channel: sview, first: i64, last: i64) -> Found? error[RunnerError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            requires first >= 0 and first <= last
            item: PageExtent =
                identity: u64 =
                    if channel == "configuration":
                        Configuration
                    elif channel == "batches":
                        Batches
                    elif channel == "learned":
                        LearnedState
                    else:
                        raise RunnerError.Store
                get IndexedPages::latest(&store.directory, identity, last.u64()) else return null
            return null if item.address < first.u64()
            catch IndexedPages::fetched(store.path, item, PageBudget):
                bytes:
                    Found{address: item.address.i64(), bytes: bytes}
                error failure:
                    raise RunnerError.Store

        def saved(store: mutable BatchStore, batch: i64, results: view[u8], state: view[u8]) -> BatchStore error[RunnerError] can[Blocking.IO, Memory.Allocate, Memory.Release, Abort.Panic, Unsafe.PointerCast]:
            requires batch >= 0 and batch < Saving::LastAddress
            raise RunnerError.Store if results.len > PageBudget or state.len > PageBudget
            raise RunnerError.Store if store.directory.entries.count + (2 if batch == 0 else 1) > (DirectoryBudget - 16) / 40
            changes: darray[PageChange] = [PageChange{channel: Results, address: batch.u64(), bytes: results}, PageChange{channel: LearnedState, address: batch.u64() + 1, bytes: state, expire_before: true}]
            raise RunnerError.State if store.directory.clock != batch.u64()
            raise RunnerError.Store if store.directory.root.transaction == 0xffffffffffffffff
            store.directory <-
                catch IndexedPages::update(store.path, &store.directory, store.directory.root.transaction + 1, batch.u64() + 1, &changes):
                    updated:
                        updated
                    error failure:
                        raise RunnerError.Uncertain if failure == RootError.Uncertain
                        raise RunnerError.Conflict if failure == RootError.Conflict
                        raise RunnerError.Store
            store

    private:
        # The clock names the only live learned checkpoint. Do not run experts
        # on a stale checkpoint or overwrite an answer already at the next address.
        def checked(directory: PageDirectory&) -> void error[RunnerError] can[Abort.Panic]:
            raise RunnerError.State if directory.clock > Saving::LastAddress.u64()
            if IndexedPages::latest(directory, LearnedState, 0xffffffffffffffff) is checkpoint:
                raise RunnerError.State if checkpoint.address != directory.clock or directory.clock == 0
                raise RunnerError.State if IndexedPages::latest(directory, LearnedState, directory.clock - 1) != null
            else:
                raise RunnerError.State if directory.clock != 0
            if IndexedPages::latest(directory, Results, 0xffffffffffffffff) is result:
                raise RunnerError.State if result.address >= directory.clock


        const DirectoryBudget: usize = 67108864
        const PageBudget: usize = 1073741824
