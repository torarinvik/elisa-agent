include "estimation/exact_sum.elisa"

# Rows of log weights less the largest weight of each, which changes no share of any position (THEORY §21.5). Sums of
# such rows keep the precision that large common weights would take from them.
struct CentredRows:
    weights: darray[f64]
    offsets: darray[f64]

module Centring:
    private:
        def largest(row: view[f64]) -> f64 can[Abort.Panic]:
            for value in row |largest: f64 = UNREACHABLE| -> largest:
                largest <- value if value > largest else largest

    public:
        # Null where a row has no weight, or a weight cannot be shifted with the needed precision.
        def of_rows(weights: view[f64], width: i64) -> CentredRows? can[Memory.Allocate, Abort.Panic]:
            requires width > 0
            offsets: darray[f64] = [largest(weights[k * width:(k + 1) * width]) for k in 0..<(weights.len.i64() / width)]
            return null if any offset in offsets where offset == UNREACHABLE
            for place, weight in weights.enumerate() |centred: darray[f64] = [UNREACHABLE for _ in weights]| -> CentredRows{weights: centred, offsets: offsets}:
                continue if weight == UNREACHABLE
                offset: f64 = offsets[place.i64() / width]
                return null if not LogWeights::product_accurate(weight, 0.0 - offset, PARTITION_TOLERANCE)
                centred[place] <- weight - offset

        # The log normalizer of the rows as they were, from that of the centred ones, summed exactly.
        def restored(centred: CentredRows&, log_z: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            terms: darray[f64] = [centred.offsets[place] if place < centred.offsets.count else log_z for place in 0..<(centred.offsets.count + 1)]
            ExactSum::of(terms[:])

        # Whether centring changed nothing, so that it cannot help.
        def idle(centred: CentredRows&) -> bool can[Abort.Panic]:
            all offset in centred.offsets where offset == 0.0

# An automaton less the largest weight of its edges and of its final states.
struct CentredAutomaton:
    weights: darray[f64]
    final: darray[f64]
    edge_offset: f64
    final_offset: f64

module AutomatonCentring:
    public:
        # Null where no edge or no final state has weight, or one cannot be shifted with the needed precision. What an
        # absent edge weighs does not count.
        def of(automaton: Automaton) -> CentredAutomaton? can[Memory.Allocate, Abort.Panic]:
            edges: CentredRows =
                weights: darray[f64] = [weight if automaton.transitions[edge] >= 0 else UNREACHABLE for edge, weight in automaton.weights.enumerate()]
                get Centring::of_rows(weights[:], weights.count.i64()) else return null
            final: CentredRows = get Centring::of_rows(automaton.final, automaton.final.len.i64()) else return null
            CentredAutomaton{weights: edges.weights, final: final.weights, edge_offset: edges.offsets[0], final_offset: final.offsets[0]}

        def view_of(automaton: Automaton, centred: CentredAutomaton&) -> Automaton:
            Automaton{alphabet: automaton.alphabet, transitions: automaton.transitions, weights: centred.weights[:], final: centred.final[:], start: automaton.start}

        # The log weight that every accepted sequence lost, together with OTHER, summed exactly.
        def restored(rows: CentredRows&, automaton: CentredAutomaton&, other: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            terms: darray[f64] = [(rows.offsets[place / 2] if place / 2 < rows.offsets.count else automaton.final_offset) if place % 2 == 0 else (automaton.edge_offset if place / 2 < rows.offsets.count else other) for place in 0..<(2 * rows.offsets.count + 2)]
            ExactSum::of(terms[:])
