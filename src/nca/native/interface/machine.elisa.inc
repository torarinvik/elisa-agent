"""
The C interface of the search for a machine whose states are answers (THEORY §62).

`machine_compose` is given sequences of symbols and the answer each was paid for, and finds a machine right on all of
them. State 0 is where a sequence starts, and states 1 to `states` are the answers. Sequences lie end to end in
`symbols`, none negative, each ending at its place in `ends`, with its answer's state in `answers`. The `refused`
sequences come with an answer each is known not to have. `moves` receives the state, the symbol and the target of each
move, and `count` how many moves there are, or -1 where no such machine was found within `budget` tables. There are
never more moves than symbols given. To run the machine, start in state 0 and follow the moves; nothing is known of a
sequence that meets a move the machine lacks.

`machine_words` finds the words such a machine may read between two names. Statement s joins the names `ones[s]` and
`others[s]`, numbers that are not negative, and a word is a way from `first` to `last` that passes no name twice. At
most `most` words are found, the fewest statements first and then those through statements given earlier, following at
most `reach` ways on. For each symbol of each word `statements` receives its statement and `back` 1 where it is passed
from its second name to its first; `ends` receives where each word ends. `counts` receives how many words and how many
symbols there are, also where there is too little room for them.
"""
include "../learning/machine_composition.elisa.inc"
include "../learning/joining_words.elisa.inc"

module MachineInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Small: i32 = 87

        def laid(found: darray[MachineMove], moves: mutable view[i64], count: mutable view[i64]) -> i32 can[Abort.Panic]:
            count[0] <- found.count.i64()
            return Small if 3 * found.count > moves.len
            for index, move_made in found.enumerate() |moves|:
                moves[3 * index] <- move_made.state
                moves[3 * index + 1] <- move_made.symbol
                moves[3 * index + 2] <- move_made.target
            Success

        def unfound(count: mutable view[i64]) -> i32 can[Abort.Panic]:
            count[0] <- -1
            Success

        def symbols_in(words: darray[darray[PassedStatement]]&) -> usize:
            (total + word.count for word in words with total: usize = 0)

        def written(words: darray[darray[PassedStatement]]&, statements: mutable view[i64], back: mutable view[u8], ends: mutable view[i64]) -> i32 can[Abort.Panic]:
            for index, word in words.enumerate() |statements, back, ends, start: usize = 0| -> Success:
                for place, symbol in word.enumerate() |statements, back|:
                    statements[start + place] <- symbol.statement
                    back[start + place] <- 1 if symbol.back else 0
                start <- start + word.count
                ends[index] <- start.i64()

        def joined(words: darray[darray[PassedStatement]]&, statements: mutable view[i64], back: mutable view[u8], ends: mutable view[i64], counts: mutable view[i64]) -> i32 can[Abort.Panic]:
            counts[0] <- words.count.i64()
            counts[1] <- symbols_in(words).i64()
            return Small if ends.len < words.count or statements.len < symbols_in(words) or back.len < symbols_in(words)
            written(words, statements, back, ends)

    public:
        def words(ones: view[i64], others: view[i64], first: i64, last: i64, most: i64, reach: i64, statements: mutable view[i64], back: mutable view[u8], ends: mutable view[i64], counts: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if counts.len != 2
            catch JoiningWords::between(ones, others, first, last, most, reach):
                found: joined(found, statements, back, ends, counts)
                error _: Shape

        def compose(symbols: view[i64], ends: view[i64], answers: view[i64], refused_symbols: view[i64], refused_ends: view[i64], refused_answers: view[i64], states: i64, budget: i64, moves: mutable view[i64], count: mutable view[i64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if count.len != 1
            catch MachineComposition::composed(AnsweredWords{symbols: symbols, ends: ends, answers: answers}, AnsweredWords{symbols: refused_symbols, ends: refused_ends, answers: refused_answers}, states, budget):
                found:
                    machine: darray[MachineMove] = get found else return unfound(count)
                    laid(machine, moves, count)
                error _: Shape

export fn elisa_agent_machine_compose(symbols: view[i64], ends: view[i64], answers: view[i64], refused_symbols: view[i64], refused_ends: view[i64], refused_answers: view[i64], states: i64, budget: i64, moves: mutable view[i64], count: mutable view[i64]) -> i32 = MachineInterface::compose
export fn elisa_agent_machine_words(ones: view[i64], others: view[i64], first: i64, last: i64, most: i64, reach: i64, statements: mutable view[i64], back: mutable view[u8], ends: mutable view[i64], counts: mutable view[i64]) -> i32 = MachineInterface::words
