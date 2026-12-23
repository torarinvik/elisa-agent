# The weight of a chosen sequence and that of all others, kept so that later readings or choices are summed from the
# first position that changed (THEORY §27.2, Theorem 27.19).
struct PartitionCursor:
    automaton: OwnedAutomaton
    # What was summed last: the rows, the chosen sequence and the answer, or null where nothing may be reused.
    length: mutable usize
    weights: mutable darray[f64]
    selected: mutable darray[i64]
    summed: mutable PartitionWeights?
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
        # Makes room for some numbers. What was kept for a longer reading stays as room, so that readings of changing
        # length hold no more than the longest.
        def fitted[T](kept: mutable darray[T]&, count: usize, empty: T) -> void can[Memory.Allocate, Abort.Panic]:
            while kept.count < count |kept|:
                kept.push(empty)
            for place in 0..<count |kept|:
                kept[place] <- empty

        # Lets go what was summed, and begins the tables for a reading of LENGTH positions.
        def begun(state: mutable PartitionCursor&, length: usize) -> void can[Memory.Allocate, Abort.Panic]:
            states: usize = state.automaton.final.count
            state.summed <- null
            state.length <- length
            fitted(state.weights, length * state.automaton.alphabet.count, 0.0)
            fitted(state.selected, length, 0)
            fitted(state.tables.others, (length + 1) * states, UNREACHABLE)
            fitted(state.tables.states, length + 1, state.automaton.start)
            fitted(state.tables.weights, length + 1, UNREACHABLE)
            state.tables.weights[0] <- 0.0
            fitted(state.tables.bounds, 2 * (length + 1), -1)
            for k in 0..<(length + 1) |state|:
                state.tables.bounds[2 * k] <- states.i64()

        def tables_of(state: mutable PartitionCursor&) -> PartitionTables:
            PartitionTables{others: state.tables.others[:], bounds: state.tables.bounds[:], states: state.tables.states[:], weights: state.tables.weights[:]}

        # Sum from position START on, after which what was summed before is of the new rows.
        def renewed(state: mutable PartitionCursor&, rows: ReadRows, selected: view[i64], start: i64) -> PartitionWeights error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            # A sum that fails leaves tables that may not be used again.
            state.summed <- null
            found: PartitionWeights = get IncrementalPartition::updated(rows, PriorShapes::automaton(&state.automaton), selected, tables_of(state), start) else raise DecodingError.Partition
            SequenceRows::copied(rows.weights, state.weights[:rows.weights.len])
            SequenceRows::copied(selected, state.selected[:selected.len])
            state.start <- start
            state.summed <- found
            found

    public:
        # The caller has checked the automaton.
        def opened(automaton: Automaton) -> PartitionCursor can[Memory.Allocate, Abort.Panic]:
            PartitionCursor{automaton: PriorShapes::owned(automaton), length: 0, weights: [], selected: [], summed: null, start: 0, tables: PartitionRows{others: [], bounds: [], states: [], weights: []}}

        # Both weights for these rows and this choice. A symbol outside the alphabet has no weight, whatever the others
        # weigh, and leaves what is kept as it is.
        def partition(state: mutable PartitionCursor&, weights: view[f64], selected: view[i64]) -> PartitionWeights error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            raise DecodingError.Shape if weights.len != selected.len * state.automaton.alphabet.count
            raise DecodingError.Malformed if not LogWeights::valid(weights)
            return try SequenceRisk::partition(ReadRows{weights: weights, alphabet: state.automaton.alphabet[:]}, PriorShapes::automaton(&state.automaton), selected) if not SelectedSequence::in_alphabet(state.automaton.alphabet[:], selected)
            if state.length != selected.len or state.summed == null:
                begun(state, selected.len)
                return try renewed(state, ReadRows{weights: weights, alphabet: state.automaton.alphabet[:]}, selected, 0)
            start: i64 = IncrementalPartition::first_change(weights, state.weights[:weights.len], selected, state.selected[:selected.len], state.automaton.alphabet.count.i64())
            if start == selected.len.i64():
                state.start <- start
                return get state.summed else raise DecodingError.Partition
            try renewed(state, ReadRows{weights: weights, alphabet: state.automaton.alphabet[:]}, selected, start)

        def risk(state: mutable PartitionCursor&, weights: view[f64], selected: view[i64]) -> f64 error[DecodingError] can[Memory.Allocate, Abort.Panic]:
            found: PartitionWeights = try partition(state, weights, selected)
            try SequenceRisk::from_partition(found.chosen, found.others)
