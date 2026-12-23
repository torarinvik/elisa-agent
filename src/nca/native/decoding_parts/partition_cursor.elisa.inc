# The weight of a chosen sequence and that of all others, kept so that later readings or choices are summed from the
# first position that changed (THEORY §27.2, Theorem 27.19).
struct PartitionCursor:
    automaton: OwnedAutomaton
    # What was summed last: the rows, the chosen sequence and the answer, or null where nothing may be reused.
    weights: mutable darray[f64]
    selected: mutable darray[i64]
    summed: mutable (chosen: f64, others: f64)?
    # From which position the last answer was summed.
    start: mutable i64
    tables: mutable PartitionRows

# Everything the sums before each position leave behind, as `PartitionTables` describes it.
struct PartitionRows:
    others: mutable darray[f64]
    bounds: mutable darray[i64]
    states: mutable darray[i64]
    weights: mutable darray[f64]

module PartitionCursors:
    private:
        def begun(automaton: Automaton, length: usize) -> PartitionRows can[Memory.Allocate, Abort.Panic]:
            states: i64 = automaton.final.len.i64()
            PartitionRows{others: [UNREACHABLE for _ in 0..<((length.i64() + 1) * states)], bounds: [states if place % 2 == 0 else -1 for place in 0..<(2 * (length + 1))], states: [automaton.start for _ in 0..<(length + 1)], weights: [0.0 if place == 0 else UNREACHABLE for place in 0..<(length + 1)]}

        def tables_of(state: mutable PartitionCursor&) -> PartitionTables:
            PartitionTables{others: state.tables.others[:], bounds: state.tables.bounds[:], states: state.tables.states[:], weights: state.tables.weights[:]}

        # Sum from position START on, after which what was summed before is of the new rows.
        def renewed(state: mutable PartitionCursor&, rows: ReadRows, selected: view[i64], start: i64) -> (chosen: f64, others: f64) error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            # A sum that fails leaves tables that may not be used again.
            state.summed <- null
            found: (chosen: f64, others: f64) = get IncrementalPartition::updated(rows, PriorShapes::automaton(&state.automaton), selected, tables_of(state), start) else raise DecodingError.Partition
            Rows::copied(rows.weights, state.weights[:])
            Rows::copied(selected, state.selected[:])
            state.start <- start
            state.summed <- found
            found

    public:
        # The caller has checked the automaton.
        def opened(automaton: Automaton) -> PartitionCursor can[Memory.Allocate, Abort.Panic]:
            PartitionCursor{automaton: PriorShapes::owned(automaton), weights: [], selected: [], summed: null, start: 0, tables: begun(automaton, 0)}

        # Both weights for these rows and this choice. A symbol outside the alphabet has no weight, whatever the others
        # weigh, and leaves what is kept as it is.
        def partition(state: mutable PartitionCursor&, weights: view[f64], selected: view[i64]) -> (chosen: f64, others: f64) error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if weights.len != selected.len * state.automaton.alphabet.count
            raise DecodingError.Malformed if not LogWeights::valid(weights)
            rows: ReadRows = ReadRows{weights: weights, alphabet: state.automaton.alphabet[:]}
            return try SequenceRisk::partition(rows, PriorShapes::automaton(&state.automaton), selected) if not SelectedSequence::in_alphabet(rows.alphabet, selected)
            if state.selected.count != selected.len or state.summed == null:
                state.tables <- begun(PriorShapes::automaton(&state.automaton), selected.len)
                state.weights <- weights.clone()
                state.selected <- selected.clone()
                return try renewed(state, rows, selected, 0)
            start: i64 = IncrementalPartition::first_change(weights, state.weights[:], selected, state.selected[:], Rows::width(rows))
            if start == selected.len.i64():
                state.start <- start
                return get state.summed else raise DecodingError.Partition
            try renewed(state, rows, selected, start)

        def risk(state: mutable PartitionCursor&, weights: view[f64], selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            found: (chosen: f64, others: f64) = try partition(state, weights, selected)
            try SequenceRisk::from_partition(found.chosen, found.others)
