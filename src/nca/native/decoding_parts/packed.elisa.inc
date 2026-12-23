# What the Python module `nca.native.decoding` hands out where a value may be missing or lost: arrays that are empty,
# or whose first entry is no number.
module Packed:
    private:
        # The log normalizer, the symbols and the shares, one after another; empty where there are none.
        def decoding(result: Decoding?) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            found: Decoding = get result else return []
            [found.log_z if place == 0 else (found.symbols[place - 1].f64() if place <= found.symbols.count else found.marginals[place - 1 - found.symbols.count]) for place in 0..<(1 + found.symbols.count + found.marginals.count)]

        def formed(rows: ReadRows) -> bool can[Abort.Panic]:
            rows.alphabet.len > 0 and rows.weights.len > 0 and rows.weights.len % rows.alphabet.len == 0 and all arity in rows.alphabet where arity >= 0

        def mass(found: TailMass?) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            present: TailMass = get found else return []
            [present.log_off, present.log_scale]

    public:
        # Only the floor of a linear log normalizer where the decoding must be done in log space.
        def format_linear(log_probs: view[f64], alphabet: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            found: Decoding =
                rows: ReadRows = ReadRows{weights: log_probs, alphabet: alphabet}
                return [FLOOR] if not formed(rows)
                get LinearFormat::decoded(rows, Rows::length(rows)) else return [FLOOR]
            decoding(found)

        # Empty where no term has weight, and one entry that is no number where finite weights have no finite sum.
        def format_log(log_probs: view[f64], alphabet: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            rows: ReadRows = ReadRows{weights: log_probs, alphabet: alphabet}
            return [] if not formed(rows)
            catch (LogFormat::decoded(rows, Rows::length(rows))):
                found: decoding(found)
                error _: [log(-1.0)]

        def format_partition(log_probs: view[f64], alphabet: view[i64], selected: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            catch (FormatPartition::summed(ReadRows{weights: log_probs, alphabet: alphabet}, selected)):
                weights: [weights.chosen, weights.others]
                error _: []

        def tail_mass(log_probs: view[f64], reference: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            mass(FormatTail::summary(log_probs, reference))

        def tail_blocks(log_probs: view[f64], reference: view[i64], blocks: mutable view[f64], block_size: i64, index: i64) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            mass(FormatTail::block_summary(log_probs, reference, blocks, block_size, index))

        def initial_changes(log_off: f64, log_factor: f64, log_slack: f64, length: i64) -> i64 can[Abort.Panic]:
            FormatTail::initial_changes(TailMass{log_off: log_off, log_scale: log_factor}, log_slack, length)

        def prior_normalizer(log_probs: view[f64], alphabet: view[i64], transitions: view[i64], prior: view[f64], final: view[f64], start: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
            Automata::normalizer(ReadRows{weights: log_probs, alphabet: alphabet}, Automaton{alphabet: alphabet, transitions: transitions, weights: prior, final: final, start: start})

        def prior_partition(log_probs: view[f64], alphabet: view[i64], transitions: view[i64], prior: view[f64], final: view[f64], start: i64, selected: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            weights: PartitionWeights = get PriorPartition::summed(ReadRows{weights: log_probs, alphabet: alphabet}, Automaton{alphabet: alphabet, transitions: transitions, weights: prior, final: final, start: start}, selected) else return []
            [weights.chosen, weights.others]

        def prior_log_weight(alphabet: view[i64], transitions: view[i64], weights: view[f64], final: view[f64], start: i64, selected: view[i64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            Automata::log_weight(Automaton{alphabet: alphabet, transitions: transitions, weights: weights, final: final, start: start}, selected)

        # 0 for success, 1 for overflow, 2 for lost precision, 3 for arrays that do not belong together.
        def tilted(weights: view[f64], factors: view[f64], output: mutable view[f64]) -> i64 can[Abort.Panic]:
            catch (Automata::tilted_into(weights, factors, output)):
                _: 0
                error reason:
                    match reason:
                        DecodingError.Overflow: 1
                        DecodingError.Partition: 2
                        _: 3
