include "std:sha256.elisa"

module Runner:
    public:
        # Run the batches waiting in `store` after those already done, at most `limit` of them
        # unless it is negative, and return how many are done.
        def run(path: cstr, limit: i64) -> i64 error[RunnerError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            store: mutable BatchStore = try BatchStorage::opened(path)
            table, start, identity =
                page: Found = get (try BatchStorage::latest(&store, BatchChannel.Configuration, 0, 0)) else raise RunnerError.Malformed
                raise RunnerError.Malformed if page.bytes.count > Saving::PageBudget
                configuration: RunnerConfiguration = try Configurations::read(page.bytes[0:page.bytes.count])
                identity: u8[32] = Sha256::digest(page.bytes[0:page.bytes.count])
                start: Resumed = try resumed(&store, &configuration, identity[0:32])
                ((try Tables::built(&configuration) can Global{Read,Write}), start, identity)
            while limit < 0 or done - start.done < limit |store, learned: mutable Learned = start.learned, done: mutable i64 = start.done| -> done:
                # A batch number is an address, so never below nought.
                raise RunnerError.State if done < 0
                waiting: Found? = try BatchStorage::latest(&store, BatchChannel.Batches, done, done)
                if waiting is batch:
                    raise RunnerError.State if done == Saving::LastAddress
                    store, learned <- try ran(store, &table, learned, done, &batch, identity[0:32]) can Global{Read,Write}
                    done += 1
                else:
                    break

        # The number of batches a command-line argument names: decimal digits only.
        def counted(argument: cstr) -> i64 error[RunnerError] can[Abort.Panic, Unsafe.PointerCast]:
            text: sview = argument[:]
            raise RunnerError.Usage if text.len == 0 or text.len > 18
            for byte in text |count: mutable i64 = 0| -> count:
                raise RunnerError.Usage if byte < 48 or byte > 57
                count <- 10 * count + (byte - 48).i64()

    private:
        # What the store saved of the run, or a fresh start.
        def resumed(store: BatchStore&, configuration: RunnerConfiguration&, identity: view[u8]) -> Resumed error[RunnerError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            requires identity.len == 32
            saved: Found? = try BatchStorage::latest(store, BatchChannel.LearnedState, 0, Saving::LastAddress)
            if saved is page:
                try Saving::checked(&page, configuration, identity)
            else:
                Resumed{done: 0, learned: Tables::fresh(configuration)}

        # Run batch `index` and save its results and what was learned by then.
        def ran(store: BatchStore, table: Table&, learned: mutable Learned, index: i64, page: Found&, identity: view[u8]) -> (store: BatchStore, learned: Learned) error[RunnerError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires identity.len == 32 and index >= 0 and index < Saving::LastAddress
            updated: BatchStore =
                results: darray[u8] =
                    batch: Batch = try Configurations::batch(page.bytes[0:page.bytes.count])
                    observations: usize = batch.ends.count
                    raise RunnerError.Batch if observations > 4294967295 / table.routing.capacity.usize()
                    output: mutable darray[u8] = [0 for _ in 0..<(observations * table.routing.capacity.usize())]
                    lengths: mutable darray[i64] = [0 for _ in 0..<observations]
                    choices: mutable darray[i64] = [0 for _ in 0..<observations]
                    fixed: Fixed = table.fixed
                    exploration: Exploration = Exploration{parameters: fixed.parameters[0:fixed.parameters.count], allowances: learned.allowances[0:learned.allowances.count], given_up: learned.given_up[0:learned.given_up.count], trust: learned.trust[0:learned.trust.count], groups: fixed.groups[0:fixed.groups.count], kinds: fixed.kinds[0:fixed.kinds.count], lasting: fixed.lasting[0:fixed.lasting.count], given: fixed.given[0:fixed.given.count], taken: learned.taken[0:learned.taken.count], last: learned.last[0:learned.last.count], tally: learned.tally[0:learned.tally.count], usual: learned.usual[0:learned.usual.count]}
                    catch (Native::run_routed(table.paths[0:table.paths.count], table.columns[0:table.columns.count], table.describer[0:table.describer.count], table.keys[0:table.keys.count], table.owners[0:table.owners.count], learned.confirmed[0:learned.confirmed.count], learned.paid[0:learned.paid.count], table.routing, exploration, batch.payload, batch.ends[0:observations], batch.feedback[0:observations], output[0:output.count], lengths[0:observations], choices[0:observations]) can Global{Read,Write}):
                        result:
                            try Saving::results_record(result, choices[0:choices.count], lengths[0:lengths.count], output[0:output.count])
                        error failure:
                            raise RunnerError.Batch
                state: darray[u8] = try Saving::state_record(index + 1, &learned, identity)
                try BatchStorage::saved(store, index, results[0:results.count], state[0:state.count])
            (updated, learned)

def main(argc: i64, argv: mutable void&) -> i32 can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    catch (started(argc, argv) can Global{Read,Write}):
        _:
            0
        error failure:
            (failure.i64() + 1).i32()

def started(argc: i64, argv: mutable void&) -> i64 error[RunnerError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
    raise RunnerError.Usage if argc < 2 or argc > 3
    arguments: mutable cstr&& = argv.cast[mutable cstr&&]
    limit: i64 = (try Runner::counted(arguments[2].cast[cstr])) if argc == 3 else -1
    try Runner::run(arguments[1].cast[cstr], limit) can Global{Read,Write}
