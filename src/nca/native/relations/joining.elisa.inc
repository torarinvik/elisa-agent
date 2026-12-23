"""
The words of statements that join one name to another (THEORY §62.1).

A statement has a label and two names. A symbol of a word is a statement with whether it is passed back, from its second
name to its first: twice the statement's number, and one more if back. A word passes no name twice.
"""
include "../planner/rows.elisa.inc"

error RelationError:
    # Numbers do not fit together, or a limit is negative.
    Malformed
    # The caller could not go on.
    Stopped

# Ways on from the first name: the way that each goes on from or -1, the name it has come to and the symbol passed last.
struct JoiningWays:
    before: mutable darray[i64]
    names: mutable darray[i64]
    symbols: mutable darray[i64]

module Joining:
    private:
        # Whether a way has passed a name.
        def passed(ways: JoiningWays&, way: i64, name: i64) -> bool can[Abort.Panic]:
            while at >= 0 |at: i64 = way| -> false:
                return true if ways.names[at] == name
                at <- ways.before[at]

        def add_word(words: mutable NumberRows&, ways: JoiningWays&, way: i64) -> void can[Memory.Allocate, Abort.Panic]:
            word: darray[i64] =
                backwards: darray[i64] =
                    while ways.before[at] >= 0 |at: i64 = way, symbols: darray[i64] = []| -> symbols:
                        symbols.push(ways.symbols[at])
                        at <- ways.before[at]
                [backwards[backwards.count - 1 - at] for at in 0..<backwards.count]
            Rows::add(words, word[:])

        # Goes on from a way by each statement with its name, in their order.
        def go_on(ways: mutable JoiningWays&, joins: ChainTable&, ones: view[i64], twos: view[i64], way: i64, reach: i64) -> void can[Memory.Allocate, Abort.Panic]:
            while cell >= 0 |ways, cell: i64 = Chains::start(joins, ways.names[way])|:
                symbol: i64 = joins.items[cell]
                cell <- joins.next[cell]
                there: i64 = twos[symbol / 2] if symbol % 2 == 0 else ones[symbol / 2]
                if ways.names.count.i64() < reach and not passed(ways, way, there):
                    ways.before.push(way)
                    ways.names.push(there)
                    ways.symbols.push(symbol)

    public:
        # At most `most` words, the shortest first and those of one length in the order of their statements. No more than
        # `reach` ways are followed.
        def words(ones: view[i64], twos: view[i64], first: i64, last: i64, most: i64, reach: i64) -> NumberRows error[RelationError] can[Memory.Allocate, Abort.Panic]:
            raise RelationError.Malformed if ones.len != twos.len or first < 0 or last < 0 or most < 0 or reach < 0
            raise RelationError.Malformed if any statement in 0..<ones.len where ones[statement] < 0 or twos[statement] < 0
            joins: ChainTable =
                for statement in 0..<ones.len.i64() |joins: ChainTable = Chains::empty()| -> joins:
                    Chains::add(&joins, ones[statement], 2 * statement)
                    Chains::add(&joins, twos[statement], 2 * statement + 1)
            ways: mutable JoiningWays = JoiningWays{before: [-1], names: [first], symbols: [-1]}
            while way < ways.names.count.i64() and words.ends.count.i64() < most |ways, way: i64 = 0, words: NumberRows = Rows::empty()| -> words:
                if ways.names[way] == last:
                    add_word(&words, &ways, way)
                else:
                    go_on(&ways, &joins, ones, twos, way, reach)
                way <- way + 1
