# The weight of one chosen sequence under an automaton, and that of all others, summed apart (THEORY §27.2, Theorem
# 27.16). What is known before a position: the state the chosen sequence has reached and its log weight, and between
# which states the others' log masses lie.
struct SplitWeight:
    state: i64
    weight: f64
    others: StateRun

module PriorPartition:
    private:
        def widened(run: StateRun, state: i64) -> StateRun:
            StateRun{first: state if state < run.first else run.first, last: state if state > run.last else run.last}

        # Whether a class stands for the same symbol as COLUMN, the chosen one, which is -1 where there is none.
        @inline(always)
        def chosen(alphabet: view[i64], class_index: i64, column: i64) -> bool can[Abort.Panic]:
            column >= 0 and alphabet[class_index] == alphabet[column]

        # The chosen sequence's state and weight after reading class COLUMN, or null where a sum loses precision.
        def followed(rows: ReadRows, automaton: Automaton, k: i64, column: i64, state: i64, weight: f64) -> (state: i64, weight: f64)? can[Abort.Panic]:
            return (state, UNREACHABLE) if weight == UNREACHABLE or column < 0
            edge: i64 = state * SequenceRows::width(rows) + column
            reached: f64 =
                reading: f64 = rows.weights[k * SequenceRows::width(rows) + column]
                return (state, UNREACHABLE) if automaton.transitions[edge] < 0 or reading == UNREACHABLE or automaton.weights[edge] == UNREACHABLE
                partition_log_product(weight, partition_log_product(reading, automaton.weights[edge]))
            return null if reached != reached
            (automaton.transitions[edge], reached)

    public:
        def begun(automaton: Automaton) -> SplitWeight:
            SplitWeight{state: automaton.start, weight: 0.0, others: StateRun{first: automaton.final.len.i64(), last: -1}}

        # Whether nothing has weight any more, so that nothing later can have any.
        def ended(split: SplitWeight) -> bool:
            split.weight == UNREACHABLE and split.others.first > split.others.last

        # Read position K, where the chosen sequence reads class COLUMN, or a symbol outside the alphabet at -1. The
        # others' masses move from TABLE at HERE to TABLE at NEXT, which must be empty. ACTIVE has room for the
        # alphabet. What has ended stays so. Null where a sum loses precision.
        def read(rows: ReadRows, automaton: Automaton, k: i64, column: i64, split: SplitWeight, table: mutable view[f64], here: i64, next: i64, active: mutable view[i64]) -> SplitWeight? can[Abort.Panic]:
            return split if ended(split)
            others: StateRun =
                on_path: i64 = split.state if split.weight != UNREACHABLE else -1
                count: i64 = SequenceRows::active_classes(rows, k, active)
                scanned: StateRun = split.others if on_path < 0 else widened(split.others, on_path)
                for state in scanned.first..<(scanned.last + 1) |table, reached: StateRun = StateRun{first: automaton.final.len.i64(), last: -1}| -> reached:
                    source: f64 = table[here + state]
                    continue if source == UNREACHABLE and state != on_path
                    for position in 0..<count |table, reached|:
                        target: i64 = automaton.transitions[state * SequenceRows::width(rows) + active[position]]
                        _ =
                            weight: f64 =
                                edge_weight: f64 = automaton.weights[state * SequenceRows::width(rows) + active[position]]
                                UNREACHABLE if target < 0 or edge_weight == UNREACHABLE or (source == UNREACHABLE and chosen(automaton.alphabet, active[position], column)) else partition_log_product(rows.weights[k * SequenceRows::width(rows) + active[position]], edge_weight)
                            continue if weight == UNREACHABLE
                            return null if weight != weight
                            # What is not a number stays so through every sum.
                            if source != UNREACHABLE:
                                table[next + target] <- partition_log_add(table[next + target], partition_log_product(source, weight))
                            if state == on_path and not chosen(automaton.alphabet, active[position], column):
                                table[next + target] <- partition_log_add(table[next + target], partition_log_product(split.weight, weight))
                        return null if table[next + target] != table[next + target]
                        reached <- widened(reached, target)
            path: (state: i64, weight: f64) = get followed(rows, automaton, k, column, split.state, split.weight) else return null
            SplitWeight{state: path.state, weight: path.weight, others: others}

        # The log weights of the chosen sequence and of the others, once every position is read.
        def finished(automaton: Automaton, split: SplitWeight, table: view[f64], here: i64) -> PartitionWeights? can[Abort.Panic]:
            matched: f64 = UNREACHABLE if split.weight == UNREACHABLE or automaton.final[split.state] == UNREACHABLE else partition_log_product(split.weight, automaton.final[split.state])
            others: f64 =
                for state in split.others.first..<(split.others.last + 1) |total: f64 = UNREACHABLE| -> total:
                    continue if table[here + state] == UNREACHABLE or automaton.final[state] == UNREACHABLE
                    total <- partition_log_add(total, partition_log_product(table[here + state], automaton.final[state]))
                    return null if total != total
            return null if matched != matched
            PartitionWeights{chosen: matched, others: others}

        # Both weights, keeping two rows of states. Null where a sum loses precision.
        def summed(rows: ReadRows, automaton: Automaton, selected: view[i64]) -> PartitionWeights? can[Memory.Allocate, Abort.Panic]:
            states: i64 = automaton.final.len.i64()
            split, table =
                columns: SymbolColumns = SelectionColumns::prepared(automaton.alphabet, selected.len)
                for index, symbol in selected.enumerate() |split: SplitWeight = begun(automaton), table: mutable darray[f64] = [UNREACHABLE for _ in 0..<(2 * states)], before: StateRun = StateRun{first: states, last: -1}, active: mutable darray[i64] = [0 for _ in automaton.alphabet]| -> (split, table):
                    return PartitionWeights{chosen: UNREACHABLE, others: UNREACHABLE} if ended(split)
                    k: i64 = index.i64()
                    # The row to fill still holds what lay before the previous position.
                    for state in before.first..<(before.last + 1) |table|:
                        table[((k + 1) % 2) * states + state] <- UNREACHABLE
                    before <- split.others
                    split <- get read(rows, automaton, k, SelectionColumns::column(&columns, symbol), split, table[:], (k % 2) * states, ((k + 1) % 2) * states, active[:]) else return null
            finished(automaton, split, table[:], (selected.len.i64() % 2) * states)

# The same weights with every position's masses kept, so that a later reading is summed from the first position that
# changed (THEORY §27.2, Theorem 27.19). The caller owns the rows: `others` a row of states before each position and
# after the last, `bounds` the first and last state of each such row, and the chosen sequence's states and weights.
struct PartitionTables:
    others: mutable view[f64]
    bounds: mutable view[i64]
    states: mutable view[i64]
    weights: mutable view[f64]

module IncrementalPartition:
    private:
        def known_before(tables: PartitionTables, k: i64) -> SplitWeight can[Abort.Panic]:
            SplitWeight{state: tables.states[k], weight: tables.weights[k], others: StateRun{first: tables.bounds[2 * k], last: tables.bounds[2 * k + 1]}}

        def put(tables: PartitionTables, k: i64, split: SplitWeight) -> void can[Abort.Panic]:
            tables.states[k] <- split.state
            tables.weights[k] <- split.weight
            tables.bounds[2 * k] <- split.others.first
            tables.bounds[2 * k + 1] <- split.others.last

        # Empty the row before position K. Cells outside its old bounds are empty already.
        def clear_row(tables: PartitionTables, k: i64, states: i64) -> void can[Abort.Panic]:
            for state in tables.bounds[2 * k]..<(tables.bounds[2 * k + 1] + 1):
                tables.others[k * states + state] <- UNREACHABLE

    public:
        # Find the earliest changed input row without allocating a comparison array.
        def first_change(rows: view[f64], old_rows: view[f64], selected: view[i64], old_selected: view[i64], width: i64) -> i64 can[Abort.Panic]:
            for k in 0..<selected.len.i64():
                return k if selected[k] != old_selected[k] or any place in k * width..<(k + 1) * width where rows[place] != old_rows[place]
            selected.len.i64()

        # Sum anew from position START, before which the tables must be current. Null where a sum loses precision,
        # after which the tables may not be used until they are begun anew.
        def updated(rows: ReadRows, automaton: Automaton, selected: view[i64], tables: PartitionTables, start: i64) -> PartitionWeights? can[Memory.Allocate, Abort.Panic]:
            states: i64 = automaton.final.len.i64()
            split: SplitWeight =
                columns: SymbolColumns = SelectionColumns::prepared(automaton.alphabet, selected.len - start.usize())
                for k in start..<selected.len.i64() |split: SplitWeight = known_before(tables, start), active: mutable darray[i64] = [0 for _ in automaton.alphabet]| -> split:
                    clear_row(tables, k + 1, states)
                    split <- get PriorPartition::read(rows, automaton, k, SelectionColumns::column(&columns, selected[k]), split, tables.others, k * states, (k + 1) * states, active[:]) else return null
                    put(tables, k + 1, split)
            PriorPartition::finished(automaton, split, tables.others, selected.len.i64() * states)
