"""
Running a machine over a sequence: the state after each symbol (THEORY §51).
"""
include "./composing.elisa.inc"

# A machine's moves laid out to be run many times: the state after each symbol in each state, a row a state, or -1.
struct LaidMoves:
    targets: darray[i64]
    symbols: i64
    states: i64

module Running:
    public:
        # Lays out moves, three numbers each: a state, a symbol below `symbols` and the state it leads to.
        def laid_out(moves: view[i64], states: i64, symbols: i64) -> LaidMoves error[MachineError] can[Memory.Allocate, Abort.Panic]:
            raise MachineError.Malformed if states < 1 or symbols < 0 or moves.len % 3 != 0 or (symbols > 0 and states > 1152921504606846976 / symbols)
            table: darray[i64] =
                for at in 0..<moves.len / 3 |table: darray[i64] = [-1 for _ in 0..<states * symbols]| -> table:
                    state, symbol, target = (moves[3 * at], moves[3 * at + 1], moves[3 * at + 2])
                    raise MachineError.Malformed if state < 0 or state >= states or symbol < 0 or symbol >= symbols or target < 0 or target >= states
                    table[state * symbols + symbol] <- target
            LaidMoves{targets: table, symbols: symbols, states: states}

        # The state after a symbol in a state, or -1.
        def after(runner: LaidMoves&, state: i64, symbol: i64) -> i64 can[Abort.Panic]:
            return -1 if state < 0 or state >= runner.states or symbol < 0 or symbol >= runner.symbols
            runner.targets[state * runner.symbols + symbol]
