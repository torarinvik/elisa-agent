# What the Python module `nca.native.decoding` hands out where a value may be missing or lost: arrays that are empty,
# or whose first entry is no number.
struct PriorDecoded:
    log_z: f64
    arities: darray[i64]
    marginals: darray[darray[f64]]

module Packed:
    private:
        # The log normalizer, the symbols and the shares, one after another; empty where there are none.
        def decoding(result: Decoding?) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            found: Decoding = get result else return []
            [found.log_z if place == 0 else (found.symbols[place - 1].f64() if place <= found.symbols.count else found.marginals[place - 1 - found.symbols.count]) for place in 0..<(1 + found.symbols.count + found.marginals.count)]

        def formed(rows: ReadRows) -> bool can[Abort.Panic]:
            rows.alphabet.len > 0 and rows.weights.len > 0 and rows.weights.len % rows.alphabet.len == 0 and all arity in rows.alphabet where arity >= 0

        def band(result: BandPass?) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            found: BandPass = get result else return []
            [found.log_z if place == 0 else (found.log_x if place == 1 else found.arities[place - 2].f64()) for place in 0..<(2 + found.arities.count)]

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

        def banded_format(log_probs: view[f64], alphabet: view[i64], low: view[i64], high: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            catch (BandedFormat::passed(ReadRows{weights: log_probs, alphabet: alphabet}, low, high)):
                found: band(found)
                error _: [log(-1.0)]

        def weighed(log_probs: view[f64], alphabet: view[i64], transitions: view[i64], prior: view[f64], final: view[f64], start: i64) -> PriorDecoded? can[Memory.Allocate, Abort.Panic]:
            found: Decoding = get Automata::decoded(ReadRows{weights: log_probs, alphabet: alphabet}, Automaton{alphabet: alphabet, transitions: transitions, weights: prior, final: final, start: start}) else return null
            PriorDecoded{log_z: found.log_z, arities: found.symbols, marginals: [[found.marginals[k * alphabet.len + j] for j in 0..<alphabet.len] for k in 0..<found.symbols.count]}

        def prior_normalizer(log_probs: view[f64], alphabet: view[i64], transitions: view[i64], prior: view[f64], final: view[f64], start: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
            Automata::normalizer(ReadRows{weights: log_probs, alphabet: alphabet}, Automaton{alphabet: alphabet, transitions: transitions, weights: prior, final: final, start: start})

        def prior_partition(log_probs: view[f64], alphabet: view[i64], transitions: view[i64], prior: view[f64], final: view[f64], start: i64, selected: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            weights: (chosen: f64, others: f64) = get PriorPartition::summed(ReadRows{weights: log_probs, alphabet: alphabet}, Automaton{alphabet: alphabet, transitions: transitions, weights: prior, final: final, start: start}, selected) else return []
            [weights.chosen, weights.others]

        def prior_best(log_probs: view[f64], alphabet: view[i64], transitions: view[i64], prior: view[f64], final: view[f64], start: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            get Automata::best(ReadRows{weights: log_probs, alphabet: alphabet}, Automaton{alphabet: alphabet, transitions: transitions, weights: prior, final: final, start: start}) else []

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

        # How many rows were recomputed, or -1 where finite weights have no finite sum.
        def advanced(forward: mutable view[f64], forward_max: mutable view[f64], log_probs: view[f64], alphabet: view[i64], low: view[i64], high: view[i64], offsets: view[i64], start: i64, stop: i64) -> i64 can[Abort.Panic]:
            stop - start if RaggedCursor::advance(forward, forward_max, ReadRows{weights: log_probs, alphabet: alphabet}, RaggedRows{low: low, high: high, offsets: offsets}, start, stop) else -1

        def retreated(backward: mutable view[f64], backward_max: mutable view[f64], log_probs: view[f64], alphabet: view[i64], low: view[i64], high: view[i64], offsets: view[i64], start: i64, stop: i64) -> i64 can[Abort.Panic]:
            start - stop if RaggedCursor::retreat(backward, backward_max, ReadRows{weights: log_probs, alphabet: alphabet}, RaggedRows{low: low, high: high, offsets: offsets}, start, stop) else -1

        def scored(forward: view[f64], forward_max: view[f64], backward: view[f64], backward_max: view[f64], alphabet: view[i64], low: view[i64], high: view[i64], offsets: view[i64], k: i64, log_row: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            score: BandScore = get RaggedCursor::scored(CursorRows{sums: forward, maxima: forward_max}, CursorRows{sums: backward, maxima: backward_max}, alphabet, RaggedRows{low: low, high: high, offsets: offsets}, k, log_row) else return [log(-1.0), log(-1.0)]
            [score.log_z, score.log_x]

        # The best log weight in the band and the arities that reach it, which are missing where it is minus infinity.
        def traced(forward_max: view[f64], backward_max: view[f64], log_probs: view[f64], alphabet: view[i64], low: view[i64], high: view[i64], offsets: view[i64], k: i64, indices: view[i64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            best: BestInBand = get RaggedCursor::traced(forward_max, backward_max, ReadRows{weights: log_probs, alphabet: alphabet}, RaggedRows{low: low, high: high, offsets: offsets}, k, indices) else return [log(-1.0)]
            [best.log_weight if place == 0 else best.arities[place - 1].f64() for place in 0..<(1 + best.arities.count)]

        def traced_in_order(forward_max: view[f64], backward_max: view[f64], log_probs: view[f64], alphabet: view[i64], low: view[i64], high: view[i64], offsets: view[i64], k: i64) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            order: darray[i64] = RaggedCursor::ascending(alphabet)
            traced(forward_max, backward_max, log_probs, alphabet, low, high, offsets, k, order[:])
