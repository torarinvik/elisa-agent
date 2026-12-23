# An automaton that owns its tables.
struct OwnedAutomaton:
    alphabet: darray[i64]
    transitions: darray[i64]
    weights: darray[f64]
    final: darray[f64]
    start: i64

# How a subterm may grow: to a full binary tree whose leaves may be negated once, or to any tree up to a height.
const enum Growth of u8:
    Complete
    Bounded

# Automata over arities 0, 1 and 2 in which every edge weighs one (THEORY §27.4).
module PriorShapes:
    private:
        # A state is what must still be read: subterms with a most number of edges each, the least first, never more
        # than two with the same. The digits of a number in base 3 count them, a negated leaf's at place 0 and those of
        # subterms with L edges at place L + 1.
        const Base: i64 = 3

        # Beyond this height the numbers would not fit, and no machine could keep the states.
        const Highest: i64 = 37

        # What one subterm with L edges counts.
        def unit(level: i64) -> i64:
            requires level >= -1 and level <= Highest
            for _ in 0..<(level + 1) |unit: i64 = 1| -> unit:
                unit *= Base

        # The most edges of the subterm that is read next.
        def next_level(pending: i64) -> i64:
            requires pending > 0
            for _ in 0..<(Highest + 2) |level: i64 = -1, rest: i64 = pending| -> level:
                break if rest % Base != 0
                level += 1
                rest /= Base

        # What is left to read after a symbol of ARITY, or -1 where the shape allows none here.
        def followed(growth: Growth, pending: i64, arity: i64) -> i64:
            return -1 if pending == 0
            level: i64 = next_level(pending)
            rest: i64 = pending - unit(level)
            if arity == 0:
                return -1 if growth == Growth.Complete and level > 0
                return rest
            match growth:
                Growth.Bounded: rest + arity * unit(level - 1) if level > 0 else -1
                Growth.Complete:
                    if level > 0 and arity == 2:
                        rest + 2 * unit(level - 1)
                    elif level == 0 and arity == 1:
                        rest + unit(-1)
                    else:
                        -1

        # The states reachable from one subterm of LEVEL edges, numbered as they are first reached.
        def grown(growth: Growth, level: i64) -> OwnedAutomaton can[Memory.Allocate, Abort.Panic]:
            transitions, states =
                while index < states.count |transitions: darray[i64] = [], states: darray[i64] = [unit(level)], numbers: dict[i64, i64] = {unit(level): 0}, index: usize = 0| -> (transitions, states):
                    for arity in 0..<3 |transitions, states, numbers|:
                        pending: i64 = followed(growth, states[index], arity)
                        if pending >= 0 and not numbers.contains(pending):
                            numbers <- numbers.put(pending, states.count.i64())
                            states <- states.push(pending)
                        transitions <- transitions.push(get numbers[pending] else -1)
                    index += 1
            shaped(transitions, [0.0 if pending == 0 else UNREACHABLE for pending in states], 0)

        def shaped(transitions: darray[i64], final: darray[f64], start: i64) -> OwnedAutomaton can[Memory.Allocate, Abort.Panic]:
            OwnedAutomaton{alphabet: [0, 1, 2], transitions: transitions, weights: [0.0 for _ in transitions], final: final, start: start}

    public:
        # A copy of an automaton's tables.
        def owned(automaton: Automaton) -> OwnedAutomaton can[Memory.Allocate, Abort.Panic]:
            OwnedAutomaton{alphabet: automaton.alphabet.clone(), transitions: automaton.transitions.clone(), weights: automaton.weights.clone(), final: automaton.final.clone(), start: automaton.start}

        def automaton(shape: OwnedAutomaton&) -> Automaton:
            Automaton{alphabet: shape.alphabet[:], transitions: shape.transitions[:], weights: shape.weights[:], final: shape.final[:], start: shape.start}

        # The counter of subterms still awaited, for terms of LENGTH symbols.
        def counter(length: i64) -> OwnedAutomaton can[Memory.Allocate, Abort.Panic]:
            requires length >= 0
            shaped([edge / 3 - 1 + edge % 3 if edge >= 3 and edge / 3 - 1 + edge % 3 < length + 2 else -1 for edge in 0..<(3 * (length + 2))], [0.0 if state == 0 else UNREACHABLE for state in 0..<(length + 2)], 1)

        # The full binary trees of equal depth with LENGTH symbols, whose leaves are symbols or negated ones. Null
        # where no such tree has that length or its automaton could not be kept.
        def complete(length: i64) -> OwnedAutomaton? can[Memory.Allocate, Abort.Panic]:
            requires length > 0
            # The logarithm of half of length + 1, rounded down.
            depth: i64 =
                for _ in 0..<62 |depth: i64 = 0, leaves: i64 = 1| -> depth:
                    break if leaves > (length + 1) / 4
                    depth += 1
                    leaves *= 2
            return null if depth > Highest or (length + 1) / 3 > (1 << depth) or ((length + 1) / 3 == (1 << depth) and (length + 1) % 3 != 0)
            grown(Growth.Complete, depth)

        # Trees of at most HEIGHT edges, whose branches may end early. Null where its automaton could not be kept.
        def bounded(height: i64) -> OwnedAutomaton? can[Memory.Allocate, Abort.Panic]:
            requires height >= 0
            return null if height > Highest
            grown(Growth.Bounded, height)
