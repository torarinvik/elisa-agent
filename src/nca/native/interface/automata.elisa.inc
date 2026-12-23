"""
Decoding under a weighted automaton (THEORY §27), which may be any prior over sequences, the constraint that they be
terms included. From state s, class j of its alphabet leads to `transitions[s * width + j]`, or nowhere
where that is -1, and adds the log weight at the same place. A sequence is accepted where its run ends in a state whose
`final` log weight is not minus infinity, and weighs what its rows, its edges and its last state give together.

`automaton_open` keeps a copy of the tables. `automaton_shape` makes one over arities 0, 1 and 2 in which every edge weighs one:
of kind 0 for the terms of `size` symbols, of kind 1 for full binary trees of equal depth with that many, whose
leaves may be negated once, and of kind 2 for trees of at most `size` edges in height. It answers 129 where there is no
such tree, or more than could be kept. `automaton_tilt` makes another, in which each class's edges weigh as many times more as `log_factors`
say. `automaton_size` writes how many states and classes there are.

`automaton_decode` finds the likeliest accepted sequence, the log of all accepted weight, and where `shares` has room
for as many numbers as `log_weights` holds, what share of that weight each class has at each position.
`automaton_best` finds the sequence alone, at less cost, and `automaton_total` the log of all weight alone. `automaton_risk` gives the chance
that `selected` is not the sequence, and `automaton_weight` the log weight that the automaton itself gives one, minus infinity where
it accepts none such. `automaton_evidence` compares what readings and the base they were made from give the automaton
(THEORY §27.5): both hold log probabilities that sum to one in each row.

A partition keeps the sums behind such a risk, so that `partition_risk` sums anew only from the first position whose row or
choice differs from the call before. `numbers` receives the risk, the log weight of the choice and that of all others,
and `start` that position.
"""
struct KeptAutomaton:
    memory: owned region
    tables: OwnedAutomaton @memory

struct KeptPartition:
    memory: owned region
    state: mutable PartitionCursor @memory

module AutomatonInterface:
    private:
        const Success: i32 = DecodingStatus::Success
        const Shape: i32 = DecodingStatus::Shape

        def partition_at(handle: uintptr) -> mutable KeptPartition& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable KeptPartition&] can Unsafe.PointerCast

        def kept_at(handle: uintptr) -> mutable KeptAutomaton& can[Unsafe.PointerCast]:
            requires handle != 0
            handle.cast[mutable KeptAutomaton&] can Unsafe.PointerCast

        def settled(value: KeptAutomaton, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(KeptAutomaton))
                assert address != 0
                _ =
                    place: mutable KeptAutomaton& = kept_at(address)
                    place[0] <- move value
                address
            Success

        def settled_partition(value: KeptPartition, handle: mutable view[uintptr]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            handle[0] <-
                address = calloc(1, size_of(KeptPartition))
                assert address != 0
                _ =
                    place: mutable KeptPartition& = partition_at(address)
                    place[0] <- move value
                address
            Success

        def dropped(value: KeptAutomaton) -> void can[Memory.Release]:
            destroy value

        def dropped_partition(value: KeptPartition) -> void can[Memory.Release]:
            destroy value

        def kept(automaton: Automaton) -> KeptAutomaton error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try AutomatonDecoder::check(ReadRows{weights: automaton.weights[0:0], alphabet: automaton.alphabet}, automaton)
            region memory(4096)
            KeptAutomaton{memory: move memory, tables: PriorShapes::owned(automaton)}

        def partition_of(automaton: Automaton) -> KeptPartition can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            KeptPartition{memory: move memory, state: PartitionCursors::opened(automaton)}

        # The shape of a kind, or null where there is none of this size.
        def shaped(kind: i64, size: i64) -> OwnedAutomaton? can[Memory.Allocate, Abort.Panic]:
            match kind:
                0: PriorShapes::counter(size)
                1: PriorShapes::complete(size)
                _: PriorShapes::bounded(size)

        def tilted(automaton: Automaton, log_factors: view[f64]) -> KeptAutomaton error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if log_factors.len != automaton.alphabet.len
            raise DecodingError.Malformed if any factor in log_factors where not finite(factor)
            weights: mutable darray[f64] = [0.0 for _ in automaton.weights]
            try Automata::tilted_into(automaton.weights, log_factors, weights[:])
            try kept(Automaton{alphabet: automaton.alphabet, transitions: automaton.transitions, weights: weights[:], final: automaton.final, start: automaton.start})

        def rows_of(log_weights: view[f64], automaton: Automaton) -> ReadRows error[DecodingError] can[Abort.Panic]:
            raise DecodingError.Shape if log_weights.len % automaton.alphabet.len != 0
            raise DecodingError.Malformed if not LogWeights::valid(log_weights)
            ReadRows{weights: log_weights, alphabet: automaton.alphabet}

        def decoded(log_weights: view[f64], automaton: Automaton, length: usize) -> Decoding? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if log_weights.len != length * automaton.alphabet.len
            try AutomatonDecoder::decoded(try rows_of(log_weights, automaton), automaton)

        def best_of(log_weights: view[f64], automaton: Automaton, length: usize) -> darray[i64]? error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if log_weights.len != length * automaton.alphabet.len
            try AutomatonDecoder::best(try rows_of(log_weights, automaton), automaton)

        def total_of(log_weights: view[f64], automaton: Automaton) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            log_z: f64 = Automata::normalizer(try rows_of(log_weights, automaton), automaton)
            raise DecodingError.Overflow if log_z != log_z or log_z == -UNREACHABLE
            log_z

        def risk_of(log_weights: view[f64], automaton: Automaton, selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if log_weights.len != selected.len * automaton.alphabet.len
            rows: ReadRows = try rows_of(log_weights, automaton)
            try SequenceRisk::of_automaton(rows.weights, automaton, selected)

        def evidence_of(readings: view[f64], base: view[f64], automaton: Automaton) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if readings.len != base.len or readings.len % automaton.alphabet.len != 0
            raise DecodingError.Malformed if not LogEvidence::matched(readings, base, automaton.alphabet.len)
            try LogEvidence::relative(ReadRows{weights: readings, alphabet: automaton.alphabet}, ReadRows{weights: base, alphabet: automaton.alphabet}, automaton)

        def written(result: Decoding?, sequence: mutable view[i64], shares: mutable view[f64], log_total: mutable view[f64]) -> i32 can[Abort.Panic]:
            found: Decoding = get result else return DecodingStatus::Empty
            Rows::copied(found.symbols[:], sequence)
            Rows::copied(found.marginals[:], shares)
            DecodingStatus::told(found.log_z, log_total)

        def named(result: darray[i64]?, sequence: mutable view[i64]) -> i32 can[Abort.Panic]:
            found: darray[i64] = get result else return DecodingStatus::Empty
            Rows::copied(found[:], sequence)
            Success

        # The sums live in the memory of the whole kept value, which this therefore takes.
        def partition_from(kept: mutable KeptPartition&, log_weights: view[f64], selected: view[i64]) -> (chosen: f64, others: f64) error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            try PartitionCursors::partition(&kept.state, log_weights, selected)

        def parted(state: PartitionCursor&, weights: (chosen: f64, others: f64), numbers: mutable view[f64], start: mutable view[i64]) -> i32 can[Abort.Panic]:
            start[0] <- state.start
            numbers[1] <- weights.chosen
            numbers[2] <- weights.others
            catch (SequenceRisk::from_partition(weights.chosen, weights.others)):
                risk: DecodingStatus::told(risk, numbers)
                error reason: DecodingStatus::refused(reason)

    public:
        def at(handle: uintptr) -> Automaton can[Unsafe.PointerCast]:
            requires handle != 0
            PriorShapes::automaton(&kept_at(handle).tables)

        def open(alphabet: view[i64], transitions: view[i64], log_weights: view[f64], final: view[f64], start: i64, automaton: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if automaton.len != 1 or alphabet.len == 0 or final.len == 0 or transitions.len != final.len * alphabet.len or log_weights.len != transitions.len
            catch kept(Automaton{alphabet: alphabet, transitions: transitions, weights: log_weights, final: final, start: start}):
                tables: settled(move tables, automaton)
                error reason: DecodingStatus::refused(reason)

        def shape(kind: i64, size: i64, automaton: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if automaton.len != 1 or kind < 0 or kind > 2 or size < (0 if kind == 2 else 1)
            tables: OwnedAutomaton = get shaped(kind, size) else return DecodingStatus::Empty
            catch kept(PriorShapes::automaton(&tables)):
                copy: settled(move copy, automaton)
                error reason: DecodingStatus::refused(reason)

        def tilt(automaton: uintptr, log_factors: view[f64], result: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if automaton == 0 or result.len != 1
            catch tilted(at(automaton), log_factors):
                tables: settled(move tables, result)
                error reason: DecodingStatus::refused(reason)

        def size(automaton: uintptr, counts: mutable view[i64]) -> i32 can[Abort.Panic, Unsafe.PointerCast]:
            return Shape if automaton == 0 or counts.len != 2
            counts[0] <- at(automaton).final.len.i64()
            counts[1] <- at(automaton).alphabet.len.i64()
            Success

        def close(automaton: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if automaton == 0
            region place_scope:
                place: mutable KeptAutomaton& = kept_at(automaton)
                dropped(move place[0])
            free(automaton.cast[heap void&] can Unsafe.PointerCast)

        def decode(automaton: uintptr, log_weights: view[f64], sequence: mutable view[i64], shares: mutable view[f64], log_total: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if automaton == 0 or log_total.len != 1 or (shares.len != 0 and shares.len != log_weights.len)
            catch (decoded(log_weights, at(automaton), sequence.len)):
                found: written(found, sequence, shares, log_total)
                error reason: DecodingStatus::refused(reason)

        def best(automaton: uintptr, log_weights: view[f64], sequence: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if automaton == 0
            catch (best_of(log_weights, at(automaton), sequence.len)):
                found: named(found, sequence)
                error reason: DecodingStatus::refused(reason)

        def total(automaton: uintptr, log_weights: view[f64], log_total: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if automaton == 0 or log_total.len != 1
            catch (total_of(log_weights, at(automaton))):
                value: DecodingStatus::told(value, log_total)
                error reason: DecodingStatus::refused(reason)

        def risk(automaton: uintptr, log_weights: view[f64], selected: view[i64], chance: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if automaton == 0 or chance.len != 1
            catch (risk_of(log_weights, at(automaton), selected)):
                value: DecodingStatus::told(value, chance)
                error reason: DecodingStatus::refused(reason)

        def weight(automaton: uintptr, selected: view[i64], log_weight: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if automaton == 0 or log_weight.len != 1
            value: f64 = Automata::log_weight(at(automaton), selected)
            return DecodingStatus::refused(DecodingError.Weight) if value != value or value == -UNREACHABLE
            DecodingStatus::told(value, log_weight)

        def evidence(automaton: uintptr, readings: view[f64], base: view[f64], log_evidence: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if automaton == 0 or log_evidence.len != 1
            catch (evidence_of(readings, base, at(automaton))):
                value: DecodingStatus::told(value, log_evidence)
                error reason: DecodingStatus::refused(reason)

        def open_partition(automaton: uintptr, partition: mutable view[uintptr]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if automaton == 0 or partition.len != 1
            settled_partition(partition_of(at(automaton)), partition)

        def partition_risk(partition: uintptr, log_weights: view[f64], selected: view[i64], numbers: mutable view[f64], start: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return Shape if partition == 0 or numbers.len != 3 or start.len != 1
            catch (partition_from(partition_at(partition), log_weights, selected)):
                weights: parted(&partition_at(partition).state, weights, numbers, start)
                error reason: DecodingStatus::refused(reason)

        def close_partition(partition: uintptr) -> void can[Abort.Panic, Memory.Release, Unsafe.PointerCast]:
            return if partition == 0
            region place_scope:
                place: mutable KeptPartition& = partition_at(partition)
                dropped_partition(move place[0])
            free(partition.cast[heap void&] can Unsafe.PointerCast)

export fn elisa_agent_automaton_open(alphabet: view[i64], transitions: view[i64], log_weights: view[f64], final: view[f64], start: i64, automaton: mutable view[uintptr]) -> i32 = AutomatonInterface::open
export fn elisa_agent_automaton_shape(kind: i64, size: i64, automaton: mutable view[uintptr]) -> i32 = AutomatonInterface::shape
export fn elisa_agent_automaton_tilt(automaton: uintptr, log_factors: view[f64], result: mutable view[uintptr]) -> i32 = AutomatonInterface::tilt
export fn elisa_agent_automaton_size(automaton: uintptr, counts: mutable view[i64]) -> i32 = AutomatonInterface::size
export fn elisa_agent_automaton_close(automaton: uintptr) -> void = AutomatonInterface::close
export fn elisa_agent_automaton_decode(automaton: uintptr, log_weights: view[f64], sequence: mutable view[i64], shares: mutable view[f64], log_total: mutable view[f64]) -> i32 = AutomatonInterface::decode
export fn elisa_agent_automaton_best(automaton: uintptr, log_weights: view[f64], sequence: mutable view[i64]) -> i32 = AutomatonInterface::best
export fn elisa_agent_automaton_total(automaton: uintptr, log_weights: view[f64], log_total: mutable view[f64]) -> i32 = AutomatonInterface::total
export fn elisa_agent_automaton_risk(automaton: uintptr, log_weights: view[f64], selected: view[i64], chance: mutable view[f64]) -> i32 = AutomatonInterface::risk
export fn elisa_agent_automaton_weight(automaton: uintptr, selected: view[i64], log_weight: mutable view[f64]) -> i32 = AutomatonInterface::weight
export fn elisa_agent_automaton_evidence(automaton: uintptr, readings: view[f64], base: view[f64], log_evidence: mutable view[f64]) -> i32 = AutomatonInterface::evidence
export fn elisa_agent_partition_open(automaton: uintptr, partition: mutable view[uintptr]) -> i32 = AutomatonInterface::open_partition
export fn elisa_agent_partition_risk(partition: uintptr, log_weights: view[f64], selected: view[i64], numbers: mutable view[f64], start: mutable view[i64]) -> i32 = AutomatonInterface::partition_risk
export fn elisa_agent_partition_close(partition: uintptr) -> void = AutomatonInterface::close_partition
