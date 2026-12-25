"""
What learning a machine asks of a Python caller, and the machine learned as Python holds it.
"""
include "./python_machines.elisa.inc"

extern PyErr_ExceptionMatches(kind: py::Object) -> i32
extern PyErr_Clear() -> void
extern PyMapping_Items(value: py::Object) -> py::Object?
extern PyObject_IsInstance(value: py::Object, kind: py::Object) -> i32
extern PyObject_GetAttr(value: py::Object, name: py::Object) -> py::Object?

# What the tuple of a caller holds.
const enum QuestionsHeld of i64:
    # What answers a sequence, and a dictionary that keeps each answer or None.
    Query = 0
    Kept = 1
    # The symbols by their numbers, the numbers of answers, and the answers by these, of which the first stands for none.
    Names = 2
    Numbers = 3
    Answers = 4
    # The random source's functions with what they are called with: a random length, and a place in the alphabet.
    Length = 5
    Lengths = 6
    Choice = 7
    Places = 8
    # What seeds the source, and the seed.
    Seed = 9
    Seeds = 10
    # What adds two answers, and the kind of error it raises where they have no sum.
    Add = 11
    Refusal = 12
    # What subtracts two answers, and the kind of error it raises where they have no difference.
    Subtract = 13
    Unlike = 14

module PythonQuestions:
    private:
        def held(caller: py::Object, what: QuestionsHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, what.i64().isize())

        # The number of an answer, which the caller has from now on.
        def answer_number(caller: py::Object, answer: py::Object) -> i64 error[NumberingError]:
            numbers: py::Object = try held(caller, QuestionsHeld.Numbers)
            try PythonCalls::numbered(answer, numbers, (try held(caller, QuestionsHeld.Answers)))

        # A tuple of the symbols of a sequence.
        def named(caller: py::Object, sequence: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            names: py::Object = try held(caller, QuestionsHeld.Names)
            word: py::Object = get PyTuple_New(sequence.len.isize()) else raise NumberingError.Raised
            for at, symbol in sequence.enumerate():
                name: py::Object = try PythonCalls::listed(names, symbol)
                Py_IncRef(name)
                raise NumberingError.Raised if PyTuple_SetItem(word, at.isize(), name) != 0
            word

        def answer(caller: py::Object, sequence: view[i64]) -> i64 error[NumberingError] can[Abort.Panic]:
            word: py::Object = try named(caller, sequence)
            defer block:
                Py_DecRef(word)
            given: py::Object = get PyObject_CallOneArg((try held(caller, QuestionsHeld.Query)), word) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            _ =
                kept: py::Object = try held(caller, QuestionsHeld.Kept)
                raise NumberingError.Raised if Py_IsNone(kept) == 0 and PyDict_SetItem(kept, word, given) != 0
            try answer_number(caller, given)

        # The whole number that a function gives for a tuple of arguments.
        def drawn(caller: py::Object, function: QuestionsHeld, arguments: QuestionsHeld) -> i64 error[NumberingError]:
            given: py::Object = get PyObject_CallObject((try held(caller, function)), (try held(caller, arguments))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            return 0 if Py_IsNone(given) != 0
            try PythonValues::whole(given)

        # The number of what a function makes of two answers, or null where it raises an error of this kind.
        def combined(caller: py::Object, function: QuestionsHeld, kind: QuestionsHeld, one: i64, other: i64) -> i64? error[NumberingError]:
            answers: py::Object = try held(caller, QuestionsHeld.Answers)
            first: py::Object = try PythonCalls::listed(answers, one)
            second: py::Object = try PythonCalls::listed(answers, other)
            catch PythonCalls::called((try held(caller, function)), first, second):
                given:
                    defer block:
                        Py_DecRef(given)
                    try answer_number(caller, given)
                error reason:
                    raise reason if PyErr_ExceptionMatches(try held(caller, kind)) == 0
                    PyErr_Clear()
                    null

        # An answer, where one number stands for none.
        def known(answer: i64, unknown: i64) -> i64?:
            return null if answer == unknown
            answer

    public:
        # What a sequence is told, where one number stands for none.
        def told(caller: py::Object, sequence: view[i64], unknown: i64) -> i64? error[NumberingError] can[Abort.Panic]:
            known(try answer(caller, sequence), unknown)

        def sum(caller: py::Object, total: i64, change: i64) -> i64? error[NumberingError]:
            try combined(caller, QuestionsHeld.Add, QuestionsHeld.Refusal, total, change)

        def difference(caller: py::Object, later: i64, earlier: i64, unknown: i64) -> i64? error[NumberingError]:
            change: i64 = get (try combined(caller, QuestionsHeld.Subtract, QuestionsHeld.Unlike, later, earlier)) else return null
            known(change, unknown)

        def random(caller: py::Object, function: QuestionsHeld, arguments: QuestionsHeld) -> usize error[NumberingError]:
            number: i64 = try drawn(caller, function, arguments)
            raise NumberingError.Malformed if number < 0
            number.usize()

        # Puts a machine's moves into a dictionary, from a state and a symbol to the state after it, and the answers of its
        # states into a list.
        def write(machine: FinishedMachine&, names: py::Object, answers: py::Object, transitions: py::Object, outputs: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            for at in 0..<machine.moves.count / 3:
                try write_move(machine.moves[3 * at], (try PythonCalls::listed(names, machine.moves[3 * at + 1])), machine.moves[3 * at + 2], transitions)
            for number in machine.answers:
                answer: py::Object = try PythonCalls::listed(answers, number)
                raise NumberingError.Raised if PyList_Append(outputs, answer) != 0

        def write_move(state: i64, symbol: py::Object, target: i64, transitions: py::Object) -> void error[NumberingError]:
            from: py::Object = get PyLong_FromLongLong(state) else raise NumberingError.Raised
            defer block:
                Py_DecRef(from)
            leaving: py::Object = try PythonCalls::pair(from, symbol)
            defer block:
                Py_DecRef(leaving)
            following: py::Object = get PyLong_FromLongLong(target) else raise NumberingError.Raised
            defer block:
                Py_DecRef(following)
            raise NumberingError.Raised if PyDict_SetItem(transitions, leaving, following) != 0

        def equals(answer: py::Object, other: py::Object) -> bool error[NumberingError]:
            equal: py::Object = try PythonCalls::equality(answer, other)
            defer block:
                Py_DecRef(equal)
            try PythonCalls::truth(equal)

        # What a state does whose answer this is: -1 where it equals the only one in a tuple `refused`, 1 + h where it is a
        # `delegate` and its `helper` h answers, and else 0.
        def kind_of(answer: py::Object, refused: py::Object, delegate: py::Object, helper: py::Object) -> i64 error[NumberingError]:
            if PyTuple_Size(refused) > 0:
                return -1 if try equals(answer, (try PythonValues::item(refused, 0)))
            return 0 if Py_IsNone(delegate) != 0
            _ =
                told: i32 = PyObject_IsInstance(answer, delegate)
                raise NumberingError.Raised if told < 0
                return 0 if told == 0
            place: py::Object = get PyObject_GetAttr(answer, helper) else raise NumberingError.Raised
            defer block:
                Py_DecRef(place)
            1 + try PythonValues::whole(place)

        # A state, the number of a symbol and the state after it.
        def read_move(item: py::Object, symbols: py::Object) -> i64[3] error[NumberingError]:
            state, symbol =
                leaving: py::Object = try PythonValues::item(item, 0)
                ((try PythonValues::whole(try PythonValues::item(leaving, 0))), (try PythonValues::value_number((try PythonValues::item(leaving, 1)), symbols, PyDict_Size(symbols).i64())))
            [state, symbol, try PythonValues::whole(try PythonValues::item(item, 1))]

        # Lays a machine out to be run: its transitions, the answers of its states, and what `kind_of` says of these. Its
        # symbols get their numbers in a dictionary.
        def laid_out(transitions: py::Object, symbols: py::Object, outputs: py::Object, refused: py::Object, delegate: py::Object, helper: py::Object) -> PythonRunner error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            items: py::Object = get PyMapping_Items(transitions) else raise NumberingError.Raised
            defer block:
                Py_DecRef(items)
            moves: darray[i64] =
                for at in 0..<PyList_Size(items).i64() |moves: darray[i64] = []| -> moves:
                    moves.extend((try read_move((try PythonCalls::listed(items, at)), symbols))[:])
            kinds: darray[i64] =
                [try kind_of((try PythonValues::item(outputs, at)), refused, delegate, helper) for at in 0..<PyTuple_Size(outputs)]
            catch PythonMachines::runner(moves[:], PyDict_Size(symbols).i64(), kinds[:]):
                laid: laid
                error _: raise NumberingError.Malformed

# What a function raises ends the learning.
handler static AskedAnswers(caller: py::Object, unknown: i64) for SequenceAnswers:
    def answer(sequence: view[i64]) -> i64? error[MachineError]:
        catch PythonQuestions::told(caller, sequence, unknown):
            answer: answer
            error _: raise MachineError.Stopped

# The answers that changes are made of. Only the first may be none: of others it is for the caller to say what changed.
handler static AskedTotals(caller: py::Object, unknown: i64) for SequenceAnswers:
    def answer(sequence: view[i64]) -> i64? error[MachineError]:
        catch PythonQuestions::told(caller, sequence, unknown if sequence.len == 0 else -1):
            answer: answer
            error _: raise MachineError.Stopped

handler static AskedSums(caller: py::Object, unknown: i64) for AnswerSums:
    def changed(answer: i64, change: i64) -> i64? error[MachineError]:
        catch PythonQuestions::sum(caller, answer, change):
            sum: sum
            error _: raise MachineError.Stopped
    def change(later: i64, earlier: i64) -> i64? error[MachineError]:
        catch PythonQuestions::difference(caller, later, earlier, unknown):
            change: change
            error _: raise MachineError.Stopped

handler static AskedDraws(caller: py::Object) for SequenceDraws:
    def begin() -> void error[MachineError]:
        catch PythonQuestions::random(caller, QuestionsHeld.Seed, QuestionsHeld.Seeds):
            _: return
            error _: raise MachineError.Stopped
    def length() -> usize error[MachineError]:
        catch PythonQuestions::random(caller, QuestionsHeld.Length, QuestionsHeld.Lengths):
            length: length
            error _: raise MachineError.Stopped
    def place(places: usize) -> usize error[MachineError]:
        catch PythonQuestions::random(caller, QuestionsHeld.Choice, QuestionsHeld.Places):
            place: place
            error _: raise MachineError.Stopped
