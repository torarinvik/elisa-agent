"""
The words of statements that join one name to another, the fewest statements first (THEORY §62.1).

Statement s joins `ones[s]` and `others[s]`. A word is a way from the first name to the last that passes no name
twice; each of its symbols is a statement and whether it is passed back, from its second name to its first. Of words of
one length, those through statements given earlier come first.
"""
error JoiningError:
    # The statements do not name two each, or a name is negative.
    Shape

# A symbol of a word.
struct PassedStatement:
    statement: i64
    back: bool

module JoiningWords:
    private:
        # A way on from the first name: where it stands, the way it goes on from (-1 for none), and by which symbol.
        struct Way:
            name: i64
            from: i64
            symbol: PassedStatement

        # The symbols by which a name is left, in the order of the statements: those of name n are
        # `symbols[starts[n]:starts[n + 1]]`.
        struct Leaving:
            symbols: darray[PassedStatement]
            starts: darray[i64]

        def highest(names: view[i64], start: i64) -> i64:
            (name if name > high else high for name in names with high: i64 = start)

        def leaving(ones: view[i64], others: view[i64], names: usize) -> Leaving can[Memory.Allocate, Abort.Panic]:
            starts: darray[i64] =
                counts: darray[i64] =
                    for statement in 0..<ones.len |counts: darray[i64] = [0 for _ in 0..<names]| -> counts:
                        counts[ones[statement].usize()] <- counts[ones[statement].usize()] + 1
                        counts[others[statement].usize()] <- counts[others[statement].usize()] + 1
                for count in counts |starts: darray[i64] = [0]| -> starts:
                    starts.push(starts[starts.count - 1] + count)
            symbols: darray[PassedStatement] =
                for place in 0..<2 * ones.len |symbols: darray[PassedStatement] = [PassedStatement{statement: 0, back: false} for _ in 0..<2 * ones.len], next: darray[i64] = starts.clone()| -> symbols:
                    left: usize = (ones[place / 2] if place % 2 == 0 else others[place / 2]).usize()
                    symbols[next[left].usize()] <- PassedStatement{statement: (place / 2).i64(), back: place % 2 == 1}
                    next[left] <- next[left] + 1
            Leaving{symbols: symbols, starts: starts}

        # Whether a way has stood at a name.
        def passes(ways: view[Way], place: i64, name: i64) -> bool can[Abort.Panic]:
            while at >= 0 and ways[at.usize()].name != name |at: i64 = place| -> at >= 0:
                at <- ways[at.usize()].from

        # The symbols of a way, first to last.
        def word_of(ways: view[Way], place: i64) -> darray[PassedStatement] can[Memory.Allocate, Abort.Panic]:
            backwards: darray[PassedStatement] =
                while ways[at.usize()].from >= 0 |at: i64 = place, symbols: darray[PassedStatement] = []| -> symbols:
                    symbols.push(ways[at.usize()].symbol)
                    at <- ways[at.usize()].from
            [backwards[backwards.count - 1 - index] for index in 0..<backwards.count]

        # Go on from a way by every statement that leads to a name it has not stood at.
        def followed(ways: mutable darray[Way]&, place: i64, left: Leaving&, ones: view[i64], others: view[i64], reach: i64) -> void can[Memory.Allocate, Abort.Panic]:
            name: usize = ways[place.usize()].name.usize()
            for symbol in left.symbols[left.starts[name].usize():left.starts[name + 1].usize()] |ways|:
                break if ways.count.i64() >= reach
                there: i64 = ones[symbol.statement.usize()] if symbol.back else others[symbol.statement.usize()]
                ways.push(Way{name: there, from: place, symbol: symbol}) if not passes(ways[:], place, there)

    public:
        # At most `most` words, following at most `reach` ways on from the first name.
        def between(ones: view[i64], others: view[i64], first: i64, last: i64, most: i64, reach: i64) -> darray[darray[PassedStatement]] error[JoiningError] can[Memory.Allocate, Abort.Panic]:
            raise JoiningError.Shape if:
                ones.len != others.len or first < 0 or last < 0
                (any name in ones where name < 0) or any name in others where name < 0
            left: Leaving = leaving(ones, others, (highest(others, highest(ones, first)) + 1).usize())
            while found.count.i64() < most and place < ways.count.i64() |found: darray[darray[PassedStatement]] = [], place: i64 = 0, ways: darray[Way] = [Way{name: first, from: -1, symbol: PassedStatement{statement: -1, back: false}}]| -> found:
                if ways[place.usize()].name == last:
                    found.push(word_of(ways[:], place))
                else:
                    followed(&ways, place, left, ones, others, reach)
                place <- place + 1
