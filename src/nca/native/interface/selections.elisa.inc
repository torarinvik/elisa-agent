"""
Choosing among automata by held-out evidence (THEORY §27.5-27.9). Candidates are numbered, and may have a different
automaton for each length of sequence. All readings must have been made from one base, a log probability for each class.

`selection_open` takes the base and the rule: `tolerance` is a bound on the error of a summed score, and candidates within twice
that of the best count as good as it, of which the first is chosen. With a positive `clip` instead, each log
evidence is cut to [-clip, clip], and the error follows from `alpha`, the chance that any summed score errs by more, for
independent readings.
`selection_observe` takes the next reading, rows of log probabilities. `selection_score` then scores each candidate on it with the
automaton it has for that length, or with 0 where it has none, which rules it out unless scores are clipped.
An automaton is read when a length is met first, and must be the same for the same length later. `selection_finish`
writes the chosen candidate and the number of readings to `counts`, each candidate's summed score, and the error that was allowed.
"""
struct KeptSelection:
    memory: owned region
    state: mutable EvidenceSelection @memory

module SelectionInterface:
    private:
        const Success: i32 = DecodingStatus::Success
        const Shape: i32 = DecodingStatus::Shape

        def kept_at(handle: uintptr) -> mutable KeptSelection& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable KeptSelection&] can Unsafe.PointerCast

        def settled(value: KeptSelection, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(KeptSelection))
                assert address != 0
                _ =
                    place: mutable KeptSelection& = kept_at(address)
                    place[0] <- move value
                address
            Success

        def dropped(value: KeptSelection) -> void can[Memory.Release]:
            destroy value

        def kept(base: view[f64], alphabet: view[i64], candidates: i64, rule: SelectionRule) -> KeptSelection error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            KeptSelection{memory: move memory, state: try EvidenceSelections::opened(base, alphabet, candidates, rule)}

        # What is kept lives in the memory of the whole kept value, which these therefore take.
        def observed(kept: mutable KeptSelection&, reading: view[f64]) -> void error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try EvidenceSelections::observe(&kept.state, reading)

        def scored(kept: mutable KeptSelection&, candidate: i64, automaton: Automaton?) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try EvidenceSelections::score(&kept.state, candidate, automaton)

        def reported(state: EvidenceSelection&, found: SelectedCandidate, counts: mutable view[i64], scores: mutable view[f64], tolerance: mutable view[f64]) -> i32 can[Abort.Panic]:
            counts[0] <- found.index
            counts[1] <- found.count
            Rows::copied(state.scores[:], scores)
            DecodingStatus::told(found.tolerance, tolerance)

    public:
        def open(base: view[f64], alphabet: view[i64], candidates: i64, tolerance: f64, clip: f64, alpha: f64, selection: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if selection.len != 1
            catch kept(base, alphabet, candidates, SelectionRule{tolerance: tolerance, clip: clip if clip != 0.0 else null, alpha: alpha}):
                state: settled(move state, selection)
                error reason: DecodingStatus::refused(reason)

        def observe(selection: uintptr, reading: view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if selection == 0
            catch (observed(kept_at(selection), reading)):
                _: Success
                error reason: DecodingStatus::refused(reason)

        def score(selection: uintptr, candidate: i64, automaton: uintptr, total: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if selection == 0 or total.len != 1
            catch (scored(kept_at(selection), candidate, AutomatonInterface::at(automaton) if automaton != 0 else null)):
                value: DecodingStatus::told(value, total)
                error reason: DecodingStatus::refused(reason)

        def finish(selection: uintptr, counts: mutable view[i64], scores: mutable view[f64], tolerance: mutable view[f64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if selection == 0 or counts.len != 2 or tolerance.len != 1 or scores.len != kept_at(selection).state.scores.count
            catch (EvidenceSelections::finished(&kept_at(selection).state)):
                found: reported(&kept_at(selection).state, found, counts, scores, tolerance)
                error reason: DecodingStatus::refused(reason)

        def close(selection: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if selection == 0
            region place_scope:
                place: mutable KeptSelection& = kept_at(selection)
                dropped(move place[0])
            free(selection.cast[heap void&] can Unsafe.PointerCast)

export fn elisa_agent_selection_open(base: view[f64], alphabet: view[i64], candidates: i64, tolerance: f64, clip: f64, alpha: f64, selection: mutable view[uintptr]) -> i32 = SelectionInterface::open
export fn elisa_agent_selection_observe(selection: uintptr, reading: view[f64]) -> i32 = SelectionInterface::observe
export fn elisa_agent_selection_score(selection: uintptr, candidate: i64, automaton: uintptr, total: mutable view[f64]) -> i32 = SelectionInterface::score
export fn elisa_agent_selection_finish(selection: uintptr, counts: mutable view[i64], scores: mutable view[f64], tolerance: mutable view[f64]) -> i32 = SelectionInterface::finish
export fn elisa_agent_selection_close(selection: uintptr) -> void = SelectionInterface::close
