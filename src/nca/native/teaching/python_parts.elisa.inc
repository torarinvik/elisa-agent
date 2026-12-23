"""
Machines whose parts are amended, for a Python caller: its observations, actions and helpers are kept in lists and numbered
by dictionaries, equal ones alike, and its functions are called here.
"""
include "./amending.elisa.inc"
include "./python_questions.elisa.inc"

# What the tuple of a caller holds.
const enum AmendingHeld of i64:
    # The helpers that are functions, by their numbers, and the kind of error by which one gives no answer.
    Functions = 0
    Refusal = 1
    # The observations and the actions by their numbers, and the numbers of these.
    Symbols = 2
    SymbolNumbers = 3
    Actions = 4
    ActionNumbers = 5
    # The kind of error by which a value has no number.
    Unhashable = 6

module PythonParts:
    private:
        # The number of what stands for an action that is not judged.
        const Unjudged: i64 = 1

        def held(caller: py::Object, what: AmendingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, what.i64().isize())

        # A tuple of the observations of a history.
        def named(caller: py::Object, history: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            symbols: py::Object = try held(caller, AmendingHeld.Symbols)
            word: py::Object = get PyTuple_New(history.len.isize()) else raise NumberingError.Raised
            for at, symbol in history.enumerate():
                name: py::Object = try PythonCalls::listed(symbols, symbol)
                Py_IncRef(name)
                raise NumberingError.Raised if PyTuple_SetItem(word, at.isize(), name) != 0
            word

        # Goes on with `answer` where the error at hand is of a kind that the caller names.
        def excused(caller: py::Object, kind: AmendingHeld, answer: i64) -> i64 error[NumberingError]:
            raise NumberingError.Raised if PyErr_ExceptionMatches(try held(caller, kind)) == 0
            PyErr_Clear()
            answer

        def action_number(caller: py::Object, action: py::Object) -> i64 error[NumberingError]:
            numbers: py::Object = try held(caller, AmendingHeld.ActionNumbers)
            try PythonCalls::numbered(action, numbers, (try held(caller, AmendingHeld.Actions)))

        def symbol_number(caller: py::Object, symbol: py::Object) -> i64 error[NumberingError]:
            numbers: py::Object = try held(caller, AmendingHeld.SymbolNumbers)
            try PythonCalls::numbered(symbol, numbers, (try held(caller, AmendingHeld.Symbols)))

    public:
        # What a helper answers after a history: the number of an action, or that it refuses or gives what is no action.
        def help(caller: py::Object, helper: i64, history: view[i64]) -> i64 error[NumberingError] can[Abort.Panic]:
            word: py::Object = try named(caller, history)
            defer block:
                Py_DecRef(word)
            if PyObject_CallOneArg((try PythonCalls::listed((try held(caller, AmendingHeld.Functions)), helper)), word) is answer:
                defer block:
                    Py_DecRef(answer)
                return catch action_number(caller, answer):
                    number: number
                    error _: try excused(caller, AmendingHeld.Unhashable, TeachingAnswers::Unlike)
            try excused(caller, AmendingHeld.Refusal, TeachingAnswers::Refused)

        # What the caller's function answers to a question of teaching. The history is the caller's own and not given.
        def teach(function: py::Object, question: i64, number: i64) -> i64 error[NumberingError]:
            asked: py::Object = get PyLong_FromLongLong(question) else raise NumberingError.Raised
            defer block:
                Py_DecRef(asked)
            told: py::Object = get PyLong_FromLongLong(number) else raise NumberingError.Raised
            defer block:
                Py_DecRef(told)
            answer: py::Object = try PythonCalls::called(function, asked, told)
            defer block:
                Py_DecRef(answer)
            try PythonValues::whole(answer)

        # Adds an episode, a pair of the observations and the right action after each.
        def show(machines: mutable AmendedMachines&, seen: py::Object, right: py::Object, caller: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            symbols: darray[i64] =
                for at in 0..<PyTuple_Size(seen) |symbols: darray[i64] = []| -> symbols:
                    symbols.push(try symbol_number(caller, (try PythonValues::item(seen, at))))
            actions: darray[i64] =
                for at in 0..<PyTuple_Size(right) |actions: darray[i64] = []| -> actions:
                    number: i64 = try action_number(caller, (try PythonValues::item(right, at)))
                    actions.push(number if number != Unjudged else -1)
            catch Amending::add_episode(machines, symbols[:], actions[:]):
                episode: episode
                error _: raise NumberingError.Malformed

        # The choice of a machine after a history, or 0, as after an observation that was never numbered.
        def choice(machines: AmendedMachines&, machine: i64, history: py::Object, known: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            symbols: darray[i64] =
                for at in 0..<PyTuple_Size(history) |symbols: darray[i64] = []| -> symbols:
                    symbols.push(try PythonValues::number_held(known, (try PythonValues::item(history, at))))
            Amending::choice(machines, machine, symbols[:])

handler static AskedHelpers(caller: py::Object) for AmendingCaller:
    def help(helper: i64, history: view[i64]) -> i64:
        catch PythonParts::help(caller, helper, history):
            answer: answer
            error _: TeachingAnswers::Stopped

module AmendedLearners:
    public:
        def says(machines: mutable AmendedMachines&, helper: i64, history: view[i64], caller: py::Object) -> i64 can[Memory.Allocate, Abort.Panic]:
            can AmendingCaller with AskedHelpers(caller):
                return catch Amending::says(machines, helper, history):
                    answer: answer
                    error _: TeachingAnswers::Stopped

# The teacher of a machine whose parts answer here. `function` is asked everything but what helpers say.
handler static AskedLearner(machines: uintptr, caller: py::Object, function: py::Object) for TeachingCaller:
    def ask(question: i64, number: i64, history: view[i64]) -> i64:
        if question == TeachingQuestion.Help.i64():
            AmendedLearners::says((machines.cast[mutable AmendedMachines&] can Unsafe.PointerCast), number, history, caller)
        else:
            catch PythonParts::teach(function, question, (Amending::taken((machines.cast[AmendedMachines&] can Unsafe.PointerCast), number) if question == TeachingQuestion.Act.i64() else number)):
                answer: answer
                error _: TeachingAnswers::Stopped
