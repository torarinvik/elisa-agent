"""The words that join two names, for a Python caller with the labels and the names."""
include "./joining.elisa.inc"
include "../credit/python_refusals.elisa.inc"

extern PyBool_FromLong(value: i64) -> py::Object?

# What the tuple of a caller holds who has names joined.
const enum JoiningHeld of i64:
    # A dictionary for the numbers of the names.
    Names = 0
    # What is raised for a statement that is not a label and two names, or for limits below 0.
    Refusal = 1
    # A list for the words.
    Words = 2

# The two names of each statement, by their numbers.
struct StatedNames:
    ones: mutable darray[i64]
    twos: mutable darray[i64]

module PythonJoining:
    private:
        def held(caller: py::Object, what: JoiningHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, what.i64().isize())

        def items(values: py::Object) -> py::Object error[NumberingError]:
            get PySequence_Tuple(values) else raise NumberingError.Raised

        def name_number(caller: py::Object, name: py::Object) -> i64 error[NumberingError]:
            names: py::Object = try held(caller, JoiningHeld.Names)
            try PythonValues::value_number(name, names, PyDict_Size(names).i64())

        # Reads a statement, whose label is put into a list.
        def add_statement(caller: py::Object, given: py::Object, labels: py::Object, stated: mutable StatedNames&) -> void error[NumberingError] can[Memory.Allocate]:
            statement: py::Object = try items(given)
            defer block:
                Py_DecRef(statement)
            if PyTuple_Size(statement) != 3:
                try PythonRefusals::refuse(try held(caller, JoiningHeld.Refusal))
            raise NumberingError.Raised if PyList_Append(labels, (try PythonValues::item(statement, 0))) != 0
            stated.ones.push(try name_number(caller, (try PythonValues::item(statement, 1))))
            stated.twos.push(try name_number(caller, (try PythonValues::item(statement, 2))))

        def stated(caller: py::Object, statements: py::Object, labels: py::Object) -> StatedNames error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(statements) |stated: StatedNames = StatedNames{ones: [], twos: []}| -> stated:
                try add_statement(caller, (try PythonValues::item(statements, at)), labels, &stated)

        # A label with whether its statement is passed back.
        def symbol(labels: py::Object, number: i64) -> py::Object error[NumberingError]:
            back: py::Object = get PyBool_FromLong(number % 2) else raise NumberingError.Raised
            defer block:
                Py_DecRef(back)
            try PythonCalls::pair((try PythonCalls::listed(labels, number / 2)), back)

        def word(labels: py::Object, symbols: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(symbols.len.isize()) else raise NumberingError.Raised
            for at, number in symbols.enumerate():
                raise NumberingError.Raised if PyTuple_SetItem(made, at.isize(), (try symbol(labels, number))) != 0
            made

        def add_words(caller: py::Object, labels: py::Object, words: NumberRows&) -> void error[NumberingError] can[Abort.Panic]:
            given: py::Object = try held(caller, JoiningHeld.Words)
            for number in 0..<words.ends.count.i64():
                try PythonCalls::append_new(given, (try word(labels, Rows::row(words, number))))

        def join_stated(caller: py::Object, statements: py::Object, labels: py::Object, ends: py::Object, most: i64, reach: i64) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            names: StatedNames = try stated(caller, statements, labels)
            first: i64 = try name_number(caller, (try PythonValues::item(ends, 0)))
            last: i64 = try name_number(caller, (try PythonValues::item(ends, 1)))
            catch Joining::words(names.ones[:], names.twos[:], first, last, most, reach):
                words: try add_words(caller, labels, &words)
                error _: try PythonRefusals::refuse(try held(caller, JoiningHeld.Refusal))

    public:
        # Gives the caller the words of an iterable of statements that join the two names of `ends`.
        def join(given: py::Object, ends: py::Object, most: i64, reach: i64, caller: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            statements: py::Object = try items(given)
            defer block:
                Py_DecRef(statements)
            labels: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(labels)
            try join_stated(caller, statements, labels, ends, most, reach)
