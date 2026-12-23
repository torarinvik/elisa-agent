"""
A machine whose states are the answers themselves, found from sequences and the answer each was paid for (THEORY §62).
State zero is where a sequence starts, and the others are the answers. The moves are searched in the order the shortest
sequences meet them, a move that keeps the answer first, until every sequence paid for ends in its answer and no
sequence refused ends in the answer it was refused for.
"""
include "std:collections.elisa"
include "../planning_parts/word_table.elisa.inc"

error MachineError:
    # The sequences are not laid out as said, or name states or symbols that are not there.
    Shape

# Sequences laid end to end in `symbols`, each ending at its place in `ends`, with the state it is said to end in.
struct AnsweredWords:
    symbols: view[i64]
    ends: view[i64]
    answers: view[i64]

# From a state by a symbol to another state.
struct MachineMove:
    state: i64
    symbol: i64
    target: i64

module MachineComposition:
    private:
        # What a table of moves lacks: nothing, or a move it has not made, or it cannot be right.
        enum Met:
            Fits
            Fails
            # The state and symbol, and the answer the move must lead to, or -1.
            Open(state: i64, symbol: i64, only: i64)

        # A move being tried, its number in the table and how many targets were tried before this one.
        struct Trial:
            number: usize
            state: i64
            symbol: i64
            only: i64
            tried: mutable i64

        # The moves made, by the number of their state and symbol. A target of -1 is a move taken back.
        struct Moves:
            numbers: mutable WordTable
            targets: mutable darray[i64]

        def word[@held](words: AnsweredWords& @held, place: usize) -> view[i64] @held can[Abort.Panic]:
            words.symbols[(words.ends[place - 1].usize() if place > 0 else 0):words.ends[place].usize()]

        def whole(words: AnsweredWords&, states: i64) -> bool can[Abort.Panic]:
            return false if words.ends.len != words.answers.len or (words.ends[words.ends.len - 1] if words.ends.len > 0 else 0) != words.symbols.len.i64()
            return false if any place in 0..<words.ends.len where words.ends[place] < (words.ends[place - 1] if place > 0 else 0)
            (all symbol in words.symbols where symbol >= 0) and (all answer in words.answers where answer >= 1 and answer <= states)

        def target_of(moves: Moves&, state: i64, symbol: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            number: i64 =
                key: i64[2] = [state, symbol]
                WordTables::find(moves.numbers, key[:])
            moves.targets[number.usize()] if number >= 0 else -1

        # Follow a sequence as far as the moves go: the state reached, and how many symbols were read.
        def followed(moves: Moves&, symbols: view[i64]) -> (state: i64, read: usize) can[Memory.Allocate, Abort.Panic]:
            while read < symbols.len |state: i64 = 0, read: usize = 0| -> (state, read):
                reached: i64 = target_of(moves, state, symbols[read])
                break if reached < 0
                read <- read + 1
                state <- reached

        def met(moves: Moves&, paid: AnsweredWords&, order: view[usize], refused: AnsweredWords&) -> Met can[Memory.Allocate, Abort.Panic]:
            for place in order:
                state, read = followed(moves, word(paid, place))
                return Met.Open(state, word(paid, place)[read], paid.answers[place] if read == word(paid, place).len - 1 else -1) if read < word(paid, place).len
                return Met.Fails if state != paid.answers[place]
            return Met.Fails if any place in 0..<refused.ends.len where ends_in(moves, word(refused, place), refused.answers[place])
            Met.Fits

        def ends_in(moves: Moves&, symbols: view[i64], answer: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            state, read = followed(moves, symbols)
            read == symbols.len and state == answer

        # The sequences by length, those of one length as they were given.
        def by_length(words: AnsweredWords&) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            starts: darray[usize] =
                counts: darray[usize] =
                    longest: usize = (max(high, word(words, place).len) for place in 0..<words.ends.len with high: usize = 0)
                    for place in 0..<words.ends.len |counts: darray[usize] = [0 for _ in 0..<longest + 1]| -> counts:
                        counts[word(words, place).len] <- counts[word(words, place).len] + 1
                for count in counts |starts: darray[usize] = [], before: usize = 0| -> starts:
                    starts.push(before)
                    before <- before + count
            for place in 0..<words.ends.len |order: darray[usize] = [0 for _ in 0..<words.ends.len], next: darray[usize] = starts.clone()| -> order:
                order[next[word(words, place).len]] <- place
                next[word(words, place).len] <- next[word(words, place).len] + 1

        # The target to try after `tried` others, or -1: the state itself first, then the answers in turn.
        def candidate(trial: Trial&, states: i64) -> i64:
            return (trial.only if trial.tried == 0 else -1) if trial.only >= 0
            return (trial.tried + 1 if trial.tried < states else -1) if trial.state == 0
            return trial.state if trial.tried == 0
            return -1 if trial.tried >= states
            trial.tried if trial.tried < trial.state else trial.tried + 1

        def opened(moves: mutable Moves&, state: i64, symbol: i64, only: i64) -> Trial can[Memory.Allocate, Abort.Panic]:
            number: usize = |moves|
                key: i64[2] = [state, symbol]
                WordTables::intern(&moves.numbers, key[:]).usize()
            if number == moves.targets.count:
                moves.targets.push(-1)
            Trial{number: number, state: state, symbol: symbol, only: only, tried: 0}

        # Go on to the next target of the latest move that has one, taking back those that have none. Whether there
        # was one.
        def turned(moves: mutable Moves&, trials: mutable darray[Trial]&, states: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            while trials.count > 0 |moves, trials, found: bool = false| -> found:
                trials[trials.count - 1].tried <- trials[trials.count - 1].tried + 1
                moves.targets[trials[trials.count - 1].number] <- candidate(trials[trials.count - 1], states)
                found <- moves.targets[trials[trials.count - 1].number] >= 0
                break if found
                trials.resize(trials.count - 1)

    public:
        # The moves of a machine right on all of these, in the order they were settled, or nothing where none is or
        # `budget` tables were tried without one.
        def composed(paid: AnsweredWords&, refused: AnsweredWords&, states: i64, budget: i64) -> darray[MachineMove]? error[MachineError] can[Memory.Allocate, Abort.Panic]:
            raise MachineError.Shape if states < 0 or not whole(paid, states) or not whole(refused, states)
            moves: mutable Moves = Moves{numbers: WordTables::empty(), targets: []}
            trials: mutable darray[Trial] = []
            fits: bool = |moves, trials|
                order: darray[usize] = by_length(paid)
                for _ in 0..<budget |moves, trials, fits: bool = false| -> fits:
                    match met(moves, paid, order[:], refused):
                        Met.Fits:
                            fits <- true
                            break
                        Met.Fails:
                            break if not turned(&moves, &trials, states)
                        Met.Open(state, symbol, only):
                            trials.push(opened(&moves, state, symbol, only))
                            moves.targets[trials[trials.count - 1].number] <- candidate(trials[trials.count - 1], states)
            [MachineMove{state: trial.state, symbol: trial.symbol, target: moves.targets[trial.number]} for trial in trials] if fits else null
