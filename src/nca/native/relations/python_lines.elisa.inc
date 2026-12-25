"""Lines of values as a Python caller has them continued."""
include "../public/relations/line_continuing.elisa"
include "../credit/calls.elisa.inc"

# What the tuple of a caller holds who has a line continued: a list of values, and one of ways, each a pair of functions.
const enum LineHeld of i64:
    Values = 0
    Ways = 1

module PythonLines:
    private:
        # Keeps a value, and gives its number.
        def keep(values: py::Object, value: py::Object) -> i64 error[NumberingError]:
            try PythonCalls::append_new(values, value)
            PyList_Size(values).i64() - 1

        # What one of the functions of a way gives for two values and a place.
        def asked(caller: py::Object, way: i64, which: isize, first: i64, second: i64, place: i64) -> py::Object error[NumberingError]:
            values: py::Object = try PythonValues::item(caller, LineHeld.Values.i64().isize())
            pair: py::Object = try PythonCalls::listed((try PythonValues::item(caller, LineHeld.Ways.i64().isize())), way)
            number: py::Object = get PyLong_FromLongLong(place) else raise NumberingError.Raised
            defer block:
                Py_DecRef(number)
            one: py::Object = try PythonCalls::listed(values, first)
            other: py::Object = try PythonCalls::listed(values, second)
            arguments: py::Object[3] = [one, other, number]
            get PyObject_Vectorcall((try PythonValues::item(pair, which)), &arguments[0], 3, 0) else raise NumberingError.Raised

    public:
        def step(caller: py::Object, way: i64, first: i64, second: i64, place: i64) -> i64? error[NumberingError]:
            given: py::Object = try asked(caller, way, 0, first, second, place)
            if Py_IsNone(given) != 0:
                Py_DecRef(given)
                return null
            try keep((try PythonValues::item(caller, LineHeld.Values.i64().isize())), given)

        def lead(caller: py::Object, way: i64, last: i64, by: i64, place: i64) -> i64 error[NumberingError]:
            given: py::Object = try asked(caller, way, 1, last, by, place)
            try keep((try PythonValues::item(caller, LineHeld.Values.i64().isize())), given)

        def alike(caller: py::Object, first: i64, second: i64) -> bool error[NumberingError]:
            values: py::Object = try PythonValues::item(caller, LineHeld.Values.i64().isize())
            one: py::Object = try PythonCalls::listed(values, first)
            told: py::Object = try PythonCalls::equality(one, (try PythonCalls::listed(values, second)))
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

# What Python raises ends the search.
handler static AskedLines(caller: py::Object) for LineSteps:
    def step(way: i64, first: i64, second: i64, place: i64) -> i64? error[RelationError]:
        try PythonLines::step(caller, way, first, second, place) else raise RelationError.Stopped

    def lead(way: i64, last: i64, by: i64, place: i64) -> i64 error[RelationError]:
        try PythonLines::lead(caller, way, last, by, place) else raise RelationError.Stopped

    def alike(first: i64, second: i64) -> bool error[RelationError]:
        try PythonLines::alike(caller, first, second) else raise RelationError.Stopped

# The number of what follows the values of the caller's list, or -1.
def continue_line(count: i64, ways: i64, strides: i64, caller: py::Object) -> i64 error[RelationError] can[Memory.Allocate, Abort.Panic]:
    can LineSteps with AskedLines(caller):
        return get (try Continuing::continued(count, ways, strides)) else -1
