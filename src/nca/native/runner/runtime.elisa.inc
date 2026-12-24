include "std:sha256.elisa"

module Runner:
    public:
        # Run the batches waiting in `store` after those already done, at most `limit` of them
        # unless it is negative, and return how many are done.
        def run(path: cstr, limit: i64) -> i64 error[RunnerError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            store: mutable BatchStore = try BatchStorage::opened(path)
            page: Found = get (try BatchStorage::latest(&store, BatchChannel.Configuration, 0, 0)) else raise RunnerError.Malformed
            raise RunnerError.Malformed if page.bytes.count > Saving::PageBudget
            configuration: RunnerConfiguration = try Configurations::read(page.bytes[:])
            identity: u8[32] = Sha256::digest(page.bytes[:])
            chooser, start =
                saved: SavedState? = try resumed(&store, &configuration, identity[:])
                chooser: mutable RoutedChooser = try (ConfiguredChoosers::opened(&configuration) can Global{Read,Write})
                if saved is state:
                    try taken_up(&chooser, state.learned)
                    (chooser, state.done)
                else:
                    (chooser, 0)
            while limit < 0 or done - start < limit |store, chooser: mutable RoutedChooser = chooser, done: i64 = start| -> done:
                # A batch number is an address, so never below nought.
                raise RunnerError.State if done < 0
                waiting: Found? = try BatchStorage::latest(&store, BatchChannel.Batches, done, done)
                if waiting is batch:
                    raise RunnerError.State if done == Saving::LastAddress
                    store <- try (ran(store, &chooser, ConfiguredChoosers::terms(&configuration), done, &batch, identity[:]) can Global{Read,Write})
                    done += 1
                else:
                    break

    private:
        # What the store saved of the run, or null for a fresh start.
        def resumed(store: BatchStore&, configuration: RunnerConfiguration&, identity: view[u8]) -> SavedState? error[RunnerError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Unsafe.PointerCast]:
            requires identity.len == 32
            page: Found = get (try BatchStorage::latest(store, BatchChannel.LearnedState, 0, Saving::LastAddress)) else return null
            try Saving::checked(&page, configuration, identity)

        # Go on from what was learned under the same page of configuration.
        def taken_up(chooser: mutable RoutedChooser&, learned: ChooserLearned) -> void error[RunnerError] can[Abort.Panic, Memory.Allocate]:
            state: ChooserState = ChooserState{learned: learned, configuration: RoutedChoosers::state(chooser).configuration}
            catch RoutedChoosers::restored(chooser, &state):
                _: pass
                error _: raise RunnerError.State

        # Run batch `index` and save its results and what was learned by then.
        def ran(store: BatchStore, chooser: mutable RoutedChooser&, terms: ChoosingTerms, index: i64, page: Found&, identity: view[u8]) -> BatchStore error[RunnerError] can[Abort.Panic, Memory.Allocate, Memory.Release, Blocking.IO, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires identity.len == 32 and index >= 0 and index < Saving::LastAddress
            results: darray[u8] = |chooser|
                batch: Batch = try Configurations::batch(page.bytes[:])
                try (answered(chooser, terms, &batch) can Global{Read,Write})
            state: darray[u8] = try Saving::state_record(index + 1, &chooser.learned, identity)
            try BatchStorage::saved(store, index, results[:], state[:])

        # The record of what the experts, which are all libraries, answer to a batch.
        def answered(chooser: mutable RoutedChooser&, terms: ChoosingTerms, batch: Batch&) -> darray[u8] error[RunnerError] can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise RunnerError.Batch if batch.ends.count > 4294967295 / terms.capacity.usize()
            output: mutable darray[u8] = [0 for _ in 0..<(batch.ends.count * terms.capacity.usize())]
            lengths: mutable darray[i64] = [0 for _ in batch.ends]
            choices: mutable darray[i64] = [0 for _ in batch.ends]
            outcome: ChoosingOutcome = |output, lengths, choices|
                try (chosen(chooser, terms, batch, AnswerRoom{output: output[:], lengths: lengths[:], choices: choices[:]}) can Global{Read,Write})
            try Saving::results_record(outcome, choices[:], lengths[:], output[:])

        def chosen(chooser: mutable RoutedChooser&, terms: ChoosingTerms, batch: Batch&, room: AnswerRoom) -> ChoosingOutcome error[RunnerError] can[Abort.Panic, Memory.Allocate, Global.Read, Global.Write, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            can ExpertSteps with NoSteps():
                return catch (RoutedChoosers::chosen(chooser, ObservationBatch{payload: batch.payload, ends: batch.ends[:], feedback: batch.feedback[:]}, terms, room) can Global{Read,Write}):
                    outcome: outcome
                    error _: raise RunnerError.Batch
