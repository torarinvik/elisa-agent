"""
A machine whose states are the answers themselves (THEORY §62).

Each sequence paid for has an answer, numbered from 1. The machine starts in state 0 and each symbol moves it from the
answer held so far to another (NCA.answers_serve_as_states). The moves are searched depth first in the order in which the
shortest sequences meet them, one that keeps the answer tried first.
"""
include "./merging.elisa.inc"

error MachineError:
    # Numbers do not fit together or a limit is not positive.
    Malformed
    # The caller could not go on, or answered what was not asked.
    Stopped
    # No machine fits, or none was found within the limits.
    Exhausted

# Sequences and the answer of each. Sequence r is `symbols[ends[r - 1]:ends[r]]`.
struct AnsweredSequences:
    symbols: view[i64]
    ends: view[i64]
    answers: view[i64]

# A move that the search chose: the state it leaves, the symbol, how many choices were tried, and the only one there is or 0.
struct ComposedMove:
    state: i64
    symbol: i64
    tried: mutable i64
    forced: i64

struct ComposedTable:
    moves: mutable darray[ComposedMove]
    places: mutable NumberMap
    # The sequences paid for in the order in which they are looked at.
    order: darray[i64]

module Sequences:
    public:
        def count(sequences: AnsweredSequences&) -> i64:
            sequences.ends.len.i64()

        def symbols[@storage](sequences: AnsweredSequences& @storage, number: i64) -> view[i64] @storage can[Abort.Panic]:
            requires number >= 0
            sequences.symbols[(sequences.ends[number - 1] if number > 0 else 0):sequences.ends[number]]

        # Whether each sequence ends no earlier than the one before it, and each has an answer.
        def fit(sequences: AnsweredSequences&) -> bool can[Abort.Panic]:
            return false if sequences.ends.len != sequences.answers.len
            last: i64 =
                for end in sequences.ends |last: i64 = 0| -> last:
                    return false if end < last
                    last <- end
            last == sequences.symbols.len.i64()

module Composing:
    private:
        # What the table does not say yet, or that a sequence is answered wrongly, or that all is right.
        const Right: i64 = -1
        const Wrong: i64 = -2

        # The state that a sequence leads to, or -1 where a move is missing.
        def reached(table: ComposedTable&, symbols: view[i64]) -> i64 can[Abort.Panic]:
            for symbol in symbols |state: i64 = 0| -> state:
                state <- NumberMaps::found(&table.places, HistoryTrees::key(state, symbol), -1)
                return -1 if state < 0

        # The first move of a sequence that the table has not, and how many symbols are left with that one; else the state
        # that the sequence leads to.
        def open_in(table: ComposedTable&, symbols: view[i64]) -> (state: i64, symbol: i64, left: usize) can[Abort.Panic]:
            state, at =
                while at < symbols.len |state: i64 = 0, at: usize = 0| -> (state, at):
                    break if NumberMaps::found(&table.places, HistoryTrees::key(state, symbols[at]), -1) < 0
                    state <- NumberMaps::found(&table.places, HistoryTrees::key(state, symbols[at]), -1)
                    at <- at + 1
            (state, symbols[at] if at < symbols.len else 0, symbols.len - at)

        # The first move that a sequence paid for needs and the table has not: its state and symbol, and the answer it
        # must lead to or 0. In the state's place `Right` or `Wrong` where there is none.
        def missing(table: ComposedTable&, paid: AnsweredSequences&, refused: AnsweredSequences&) -> (state: i64, symbol: i64, forced: i64) can[Abort.Panic]:
            for number in table.order:
                state, symbol, left = open_in(table, Sequences::symbols(paid, number))
                return (state, symbol, paid.answers[number] if left == 1 else 0) if left > 0
                return (Wrong, 0, 0) if state != paid.answers[number]
            for number in 0..<Sequences::count(refused):
                return (Wrong, 0, 0) if reached(table, Sequences::symbols(refused, number)) == refused.answers[number]
            (Right, 0, 0)

        # The sequences in the order of their length, those as long as they come.
        def by_length(sequences: AnsweredSequences&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            rows: mutable NumberRows = Rows::empty()
            _ = |rows|
                for number in 0..<Sequences::count(sequences) |rows|:
                    while rows.ends.count <= Sequences::symbols(sequences, number).len |rows|:
                        rows.ends.push(0)
                    rows.ends[Sequences::symbols(sequences, number).len] <- rows.ends[Sequences::symbols(sequences, number).len] + 1
                Rows::open(&rows, 0)
                for number in 0..<Sequences::count(sequences) |rows|:
                    Rows::put(&rows, Sequences::symbols(sequences, number).len.i64(), number)
            rows.values.clone()

        # The choice of a move after those tried, or 0: the state it leaves first and then the others in turn.
        def choice(made: ComposedMove&, answers: i64) -> i64:
            return (made.forced if made.tried == 0 else 0) if made.forced > 0
            return (made.tried + 1 if made.tried < answers else 0) if made.state == 0
            return made.state if made.tried == 0
            return 0 if made.tried >= answers
            made.tried if made.tried < made.state else made.tried + 1

        # Changes the last move that has another choice, and forgets those after it. False where none has.
        def turned(table: mutable ComposedTable&, answers: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            while table.moves.count > 0 |table| -> false:
                last: usize = table.moves.count - 1
                _ = |table|
                    target: i64 = choice(&table.moves[last], answers)
                    NumberMaps::put(&table.places, HistoryTrees::key(table.moves[last].state, table.moves[last].symbol), target if target > 0 else -1)
                    if target > 0:
                        table.moves[last].tried <- table.moves[last].tried + 1
                        return true
                table.moves.resize(last)

    public:
        # The machine that is right on every sequence paid for and gives none refused its answer, found with `budget` tables
        # tried at most. State a answers a, and state 0 answers 0.
        def composed(paid: AnsweredSequences&, refused: AnsweredSequences&, answers: i64, budget: i64) -> FinishedMachine error[MachineError] can[Memory.Allocate, Abort.Panic]:
            raise MachineError.Malformed if not Sequences::fit(paid) or not Sequences::fit(refused) or any answer in paid.answers where answer < 1 or answer > answers
            raise MachineError.Malformed if (any symbol in paid.symbols where symbol < 0 or symbol >= HistoryTrees::Symbols) or answers >= HistoryTrees::Symbols
            raise MachineError.Malformed if any symbol in refused.symbols where symbol < 0 or symbol >= HistoryTrees::Symbols
            raise MachineError.Exhausted if budget < 1
            table: mutable ComposedTable = ComposedTable{moves: [], places: NumberMaps::empty(), order: by_length(paid)}
            for tried in 0..<budget |table|:
                state, symbol, forced = missing(&table, paid, refused)
                break if state == Right
                raise MachineError.Exhausted if tried + 1 == budget
                table.moves.push(ComposedMove{state: state, symbol: symbol, tried: 0, forced: forced}) if state != Wrong
                raise MachineError.Exhausted if not turned(&table, answers)
            region memory(4096)
            FinishedMachine{memory: move memory, moves: [number for one in table.moves for number in [one.state, one.symbol, NumberMaps::found(&table.places, HistoryTrees::key(one.state, one.symbol), -1)]], answers: [answer for answer in 0..<answers + 1]}
