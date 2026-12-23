extern expm1(x: f64) -> f64

# The risk that a chosen sequence is wrong, from log weights (THEORY §21.5, §27.2).
module SequenceRisk:
    private:
        # Arities that the counter automaton with three classes covers.
        const Binary: i64 = 2

        # The rows by arity 0, 1, 2, and the counter as an automaton over them.
        def by_automaton(rows: ReadRows, selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            canonical: darray[f64] =
                for column, arity in rows.alphabet.enumerate() |canonical: darray[f64] = [UNREACHABLE for _ in 0..<(3 * selected.len)]| -> canonical:
                    for k in 0..<selected.len |canonical|:
                        canonical[(3 * k).i64() + arity] <- rows.weights[k * rows.alphabet.len + column]
            shape: OwnedAutomaton = PriorShapes::counter(selected.len.i64())
            try of_automaton(canonical[:], PriorShapes::automaton(&shape), selected)

        def by_counter(rows: ReadRows, selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            weights: (chosen: f64, others: f64) = try FormatPartition::summed(rows, selected)
            try from_partition(weights.chosen, weights.others)

    public:
        # As `PriorPartition` sums them. A symbol outside the alphabet has no weight, whatever the others weigh.
        def partition(rows: ReadRows, automaton: Automaton, selected: view[i64]) -> (chosen: f64, others: f64) error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            others: f64 =
                if SelectedSequence::in_alphabet(automaton.alphabet, selected):
                    summed: (chosen: f64, others: f64) = get PriorPartition::summed(rows, automaton, selected) else raise DecodingError.Partition
                    return summed
                Automata::normalizer(rows, automaton)
            raise DecodingError.Overflow if others != others or others == -UNREACHABLE
            (UNREACHABLE, others)

        # Complement of a normalized log weight, stable near probability one.
        def from_log_weight(weight: f64, log_z: f64) -> f64 error[DecodingError]:
            raise DecodingError.Overflow if weight != weight or weight == -UNREACHABLE or not finite(log_z)
            raise DecodingError.Excess if weight - log_z >= PARTITION_TOLERANCE
            -expm1(weight - log_z if weight < log_z else 0.0)

        # Normalize separately summed selected and alternative log weights.
        def from_partition(chosen: f64, others: f64) -> f64 error[DecodingError]:
            raise DecodingError.Overflow if chosen != chosen or chosen == -UNREACHABLE or others != others or others == -UNREACHABLE
            raise DecodingError.NoMass if chosen == UNREACHABLE and others == UNREACHABLE
            return 1.0 if chosen == UNREACHABLE
            return 0.0 if others == UNREACHABLE
            return 1.0 / (1.0 + exp(chosen - others)) if others > chosen
            ratio: f64 = exp(others - chosen)
            nextafter(0.0, 1.0) if ratio == 0.0 else ratio / (1.0 + ratio)

        # The risk of SELECTED under an automaton. Where a sum loses precision, it is taken once more with centred rows
        # and weights, which changes no risk.
        def of_automaton(weights: view[f64], automaton: Automaton, selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            catch (partition(ReadRows{weights: weights, alphabet: automaton.alphabet}, automaton, selected)):
                found: try from_partition(found.chosen, found.others)
                error reason:
                    raise reason if reason != DecodingError.Partition
                    again: (chosen: f64, others: f64) =
                        rows: CentredRows = get Centring::of_rows(weights, automaton.alphabet.len.i64()) else raise reason
                        centred: CentredAutomaton = get AutomatonCentring::of(automaton) else raise reason
                        try partition(ReadRows{weights: rows.weights[:], alphabet: automaton.alphabet}, AutomatonCentring::view_of(automaton, &centred), selected)
                    try from_partition(again.chosen, again.others)

        # The risk of SELECTED among all prefix terms, by the counter itself.
        def of_counted(rows: ReadRows, selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            catch (by_counter(rows, selected)):
                risk: risk
                error reason:
                    raise reason if reason != DecodingError.Partition
                    centred: CentredRows = get Centring::of_rows(rows.weights, Rows::width(rows)) else raise reason
                    try by_counter(ReadRows{weights: centred.weights[:], alphabet: rows.alphabet}, selected)

        # The risk of SELECTED among all prefix terms.
        def of_format(rows: ReadRows, selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            if any arity in rows.alphabet where arity > Binary:
                try of_counted(rows, selected)
            else:
                try by_automaton(rows, selected)
