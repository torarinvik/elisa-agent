"""
The table of a learner whose teacher answers any history (THEORY §52.2).

It keeps an answer for each history that occurred or was asked about, histories that lead to different states, and
suffixes that tell them apart. Two histories are held to be alike where the answers agree after every suffix.
"""
include "./merging.elisa.inc"
include "./caller.elisa.inc"
include "../planning_parts/word_table.elisa.inc"

struct AnswerTable:
    # The histories asked about. What is known at a node is its answer's number plus one, or -1.
    tree: mutable HistoryTree
    questions: mutable i64
    # How many observations have been met in episodes.
    symbols: mutable i64
    # A row for each state's history, and for each suffix.
    access: mutable NumberRows
    suffixes: mutable NumberRows
    # The rows of answers met, each with a number, and the state of each row.
    rows: mutable WordTable
    state_of: mutable NumberMap
    # The row's number after each state's history and observation.
    reached: mutable NumberMap
    # The history being asked about, and its answers after each suffix so far.
    word: mutable darray[i64]
    row: mutable darray[i64]

module AnswerTables:
    private:
        # The answer after `table.word`, asked of the teacher where it is not known.
        def answered(table: mutable AnswerTable&) -> i64 error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            node: i64 =
                for place in 0..<table.word.count |table, node: i64 = 0| -> node:
                    node <- HistoryTrees::follow(&table.tree, node, table.word[place])
            if table.tree.nodes[node].known < 0:
                table.tree.nodes[node].known <- 1 + try Teachers::asked(TeachingQuestion.Answer, 0, table.word[:], 0)
                table.questions <- table.questions + 1
            table.tree.nodes[node].known - 1

        def spell(table: mutable AnswerTable&, state: i64, symbol: i64, suffix: i64) -> void can[Memory.Allocate, Abort.Panic]:
            table.word.resize(0)
            table.word.extend(Rows::row(&table.access, state))
            table.word.push(symbol) if symbol >= 0
            table.word.extend(Rows::row(&table.suffixes, suffix))

        # The number of the row of answers after a state's history and an observation, or -1 for none.
        def row_after(table: mutable AnswerTable&, state: i64, symbol: i64) -> i64 error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            table.row.resize(0)
            for suffix in 0..<table.suffixes.ends.count |table|:
                spell(table, state, symbol, suffix.i64())
                table.row.push(try answered(table))
            WordTables::intern(&table.rows, table.row[:])

        # Finds a state for what follows each state, or makes one. False where that takes more states than allowed.
        def closed(table: mutable AnswerTable&, most_states: i64) -> bool error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            pending: mutable darray[i64] = [state.i64() for state in 0..<table.access.ends.count]
            while pending.count > 0 |table, pending| -> true:
                state: i64 = pending[pending.count - 1]
                pending.resize(pending.count - 1)
                for symbol in 0..<table.symbols |table, pending|:
                    row: i64 = try row_after(table, state, symbol)
                    NumberMaps::put(&table.reached, HistoryTrees::key(state, symbol), row)
                    if not NumberMaps::holds(&table.state_of, row):
                        fresh: i64 = table.access.ends.count.i64()
                        return false if fresh >= most_states
                        NumberMaps::put(&table.state_of, row, fresh)
                        spell(table, state, symbol, 0)
                        Rows::add(&table.access, table.word[:])
                        pending.push(fresh)

        # The answer after a state's history and then the rest of another.
        def cut(table: mutable AnswerTable&, state: i64, rest: view[i64]) -> i64 error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            raise TeachingError.Malformed if state < 0
            table.word.resize(0)
            table.word.extend(Rows::row(&table.access, state))
            table.word.extend(rest)
            try answered(table)

        # Adds a suffix. False where it is known.
        def add_suffix(table: mutable AnswerTable&, suffix: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if any known in 0..<table.suffixes.ends.count where alike(Rows::row(&table.suffixes, known.i64()), suffix)
            Rows::add(&table.suffixes, suffix)
            true

        def alike(left: view[i64], right: view[i64]) -> bool can[Abort.Panic]:
            left.len == right.len and not any place in 0..<left.len where left[place] != right[place]

    public:
        # The table of the empty history, which has no answer and is not asked about.
        def empty() -> AnswerTable can[Memory.Allocate, Abort.Panic]:
            tree: HistoryTree =
                started: mutable HistoryTree = HistoryTrees::empty()
                started.nodes[0].known <- 1
                started
            AnswerTable{tree: tree, questions: 0, symbols: 0, access: NumberRows{values: [], ends: [0]}, suffixes: NumberRows{values: [], ends: [0]}, rows: WordTables::empty(), state_of: NumberMaps::empty(), reached: NumberMaps::empty(), word: [], row: []}

        # Keeps the right action after each history of an episode, unless one was known. True where an observation was new.
        def record(table: mutable AnswerTable&, seen: view[i64], right: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            requires seen.len == right.len
            before: i64 = table.symbols
            for place in 0..<seen.len |table, node: i64 = 0| -> table.symbols > before:
                node <- HistoryTrees::follow(&table.tree, node, seen[place])
                table.tree.nodes[node].known <- right[place] + 1 if table.tree.nodes[node].known < 0
                table.symbols <- seen[place] + 1 if seen[place] >= table.symbols

        # Puts the machine that the answers describe in the place of the one given, asking for those that are missing. False,
        # with the machine as it was, where it would have more states than allowed.
        def conjecture(table: mutable AnswerTable&, most_states: i64, machine: mutable TaughtMachine&) -> bool error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            NumberMaps::clear(&table.state_of)
            for state in 0..<table.access.ends.count |table|:
                NumberMaps::put(&table.state_of, (try row_after(table, state.i64(), -1)), state.i64())
            return false if not (try closed(table, most_states))
            Machines::cleared(machine)
            for state in 0..<table.access.ends.count.i64() |table, machine| -> true:
                spell(table, state, -1, 0)
                machine.answers.push(try answered(table))
                for symbol in 0..<table.symbols |machine|:
                    row: i64 = NumberMaps::found(&table.reached, HistoryTrees::key(state, symbol), 0)
                    Machines::add_move(machine, state, symbol, NumberMaps::found(&table.state_of, row, 0))

        # Adds the suffix that tells apart two histories which the machine takes to be alike, found by bisection over the
        # cuts of a history that it answers wrongly (NCA.takeover_exposes_merged_histories). False where the suffix is
        # known, so that the answers contradict each other.
        def repair(table: mutable AnswerTable&, machine: TaughtMachine&, history: view[i64]) -> bool error[TeachingError] can[TeachingCaller, Memory.Allocate, Abort.Panic]:
            place: i64 = |table|
                states: darray[i64] =
                    for symbol in history |states: darray[i64] = [0]| -> states:
                        states.push(Machines::moved(machine, states[states.count - 1], symbol))
                first: i64 = try cut(table, 0, history)
                while high - low > 1 |table, low: i64 = 0, high: i64 = history.len.i64()| -> low:
                    middle: i64 = (low + high) / 2
                    answer: i64 = try cut(table, states[middle], history[middle:])
                    low, high <- (middle, high) if answer == first else (low, middle)
            add_suffix(table, history[place + 1:])
