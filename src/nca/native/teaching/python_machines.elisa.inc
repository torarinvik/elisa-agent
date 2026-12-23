"""
Sequences and machines of a Python caller: symbols and answers are numbered by dictionaries, equal ones alike.
"""
include "./questioning.elisa.inc"
include "./running.elisa.inc"
include "../credit/calls.elisa.inc"

struct NumberedSequences:
    symbols: mutable darray[i64]
    ends: mutable darray[i64]
    answers: mutable darray[i64]

struct PythonSequences:
    memory: owned region
    symbols: darray[i64] @memory
    ends: darray[i64] @memory
    answers: darray[i64] @memory

# What each state of a runner does: -1 where it has no answer, 0 where the answer is its own, and 1 + h where helper h gives it.
struct PythonRunner:
    memory: owned region
    moves: LaidMoves @memory
    kinds: darray[i64] @memory

module PythonMachines:
    private:
        # How a run ended.
        const Finished: i64 = 0
        const Left: i64 = 1
        const Unanswered: i64 = 2

        def symbol_number(symbol: py::Object, symbols: py::Object, adding: bool) -> i64 error[NumberingError]:
            return try PythonValues::value_number(symbol, symbols, PyDict_Size(symbols).i64()) if adding
            number: i64 = try PythonValues::number_held(symbols, symbol)
            number if number != PythonValues::Unnumbered else -1

        def add_sequence(rows: mutable NumberedSequences&, given: py::Object, symbols: py::Object, adding: bool) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            sequence: py::Object = get PySequence_Tuple(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(sequence)
            for at in 0..<PyTuple_Size(sequence) |rows|:
                rows.symbols.push(try symbol_number((try PythonValues::item(sequence, at)), symbols, adding))
            rows.ends.push(rows.symbols.count.i64())

        # What an expert answers in a state: its own answer, or what a helper gives for the sequence so far.
        def state_answer(kind: i64, own: py::Object, helpers: py::Object, sequence: py::Object, length: isize) -> py::Object error[NumberingError]:
            if kind == 0:
                Py_IncRef(own)
                return own
            history: py::Object = get PyTuple_GetSlice(sequence, 0, length) else raise NumberingError.Raised
            defer block:
                Py_DecRef(history)
            get PyObject_CallOneArg((try PythonValues::item(helpers, (kind - 1).isize())), history) else raise NumberingError.Raised

        # The state after the next symbol of a sequence, or -1.
        def next_state(laid: PythonRunner&, state: i64, sequence: py::Object, at: isize, symbols: py::Object) -> i64 error[NumberingError] can[Abort.Panic]:
            Running::after(&laid.moves, state, try symbol_number((try PythonValues::item(sequence, at)), symbols, false))

    public:
        def runner(moves: view[i64], symbols: i64, kinds: view[i64]) -> PythonRunner error[MachineError] can[Memory.Allocate, Abort.Panic]:
            laid: LaidMoves = try Running::laid_out(moves, kinds.len.i64(), symbols)
            region memory(4096)
            PythonRunner{memory: move memory, moves: LaidMoves{targets: laid.targets.clone(), symbols: laid.symbols, states: laid.states}, kinds: [kind for kind in kinds]}

        # The numbers of a list of pairs, each a sequence and its answer. With `adding` symbols that have no number get one,
        # and else they are -1. New answers are added to a list, in which they have their numbers.
        def numbered(pairs: py::Object, symbols: py::Object, numbers: py::Object, answers: py::Object, adding: bool) -> NumberedSequences error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyList_Size(pairs) |rows: NumberedSequences = NumberedSequences{symbols: [], ends: [], answers: []}| -> rows:
                pair: py::Object = get PyList_GetItem(pairs, at) else raise NumberingError.Raised
                try add_sequence(&rows, (try PythonValues::item(pair, 0)), symbols, adding)
                rows.answers.push(try PythonCalls::numbered((try PythonValues::item(pair, 1)), numbers, answers))

        # The state a sequence leads to, or -1 less the place of the symbol at which it leaves the machine.
        def state_after(laid: PythonRunner&, symbols: py::Object, values: py::Object) -> i64 error[NumberingError] can[Abort.Panic]:
            sequence: py::Object = get PySequence_Tuple(values) else raise NumberingError.Raised
            defer block:
                Py_DecRef(sequence)
            for at in 0..<PyTuple_Size(sequence) |state: i64 = 0| -> state:
                state <- try next_state(laid, state, sequence, at, symbols)
                return -1 - at.i64() if state < 0

        # Adds what a machine answers after each symbol to a list, and says how the run ended.
        def answer_steps(laid: PythonRunner&, symbols: py::Object, values: py::Object, outputs: py::Object, helpers: py::Object, answers: py::Object) -> i64 error[NumberingError] can[Abort.Panic]:
            sequence: py::Object = get PySequence_Tuple(values) else raise NumberingError.Raised
            defer block:
                Py_DecRef(sequence)
            for at in 0..<PyTuple_Size(sequence) |state: i64 = 0| -> Finished:
                state <- try next_state(laid, state, sequence, at, symbols)
                return Left if state < 0
                return Unanswered if laid.kinds[state] < 0
                try PythonCalls::append_new(answers, (try state_answer(laid.kinds[state], (try PythonValues::item(outputs, state.isize())), helpers, sequence, at + 1)))

        # Adds the answers of the states along a sequence to that of the first by a function, and leaves the sum as the only
        # item of a list. Says how the run ended.
        def sum_steps(laid: PythonRunner&, symbols: py::Object, values: py::Object, outputs: py::Object, add: py::Object, total: py::Object) -> i64 error[NumberingError] can[Abort.Panic]:
            return Unanswered if laid.kinds[0] < 0
            sequence: py::Object = get PySequence_Tuple(values) else raise NumberingError.Raised
            defer block:
                Py_DecRef(sequence)
            for at in 0..<PyTuple_Size(sequence) |state: i64 = 0| -> Finished:
                state <- try next_state(laid, state, sequence, at, symbols)
                return Left if state < 0
                return Unanswered if laid.kinds[state] < 0
                sum: py::Object = try PythonCalls::called(add, (try PythonCalls::listed(total, 0)), (try PythonValues::item(outputs, state.isize())))
                raise NumberingError.Raised if PyList_SetItem(total, 0, sum) != 0
