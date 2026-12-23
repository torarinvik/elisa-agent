"""A Python caller who has intervals fitted: its cases, how it likes cuts and where it puts boundaries."""
include "./fitting.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?
extern PyObject_Type(value: py::Object) -> py::Object?
extern Py_Is(first: py::Object, second: py::Object) -> i32

# What the tuple of a caller holds who has intervals fitted.
const enum FittingHeld of i64:
    # A function of the measuring expert and the inputs of a case, the expert, and the cases, each a tuple of inputs.
    Invoke = 0
    Measurement = 1
    Rows = 2
    # Python's type of numbers.
    Float = 3
    # The labels by their numbers, what makes a counter of a dictionary, and what says how a cut is liked.
    Labels = 4
    Counter = 5
    Rank = 6
    # What says where a boundary is put.
    Place = 7

module PythonIntervals:
    private:
        def held(caller: py::Object, place: FittingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        # How many cases each label has that has any.
        def counter(caller: py::Object, counts: view[i64], order: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            numbers: py::Object = get PyDict_New() else raise NumberingError.Raised
            defer block:
                Py_DecRef(numbers)
            for label in order:
                continue if counts[label] == 0
                count: py::Object = get PyLong_FromLongLong(counts[label]) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(count)
                raise NumberingError.Raised if PyDict_SetItem(numbers, (try PythonCalls::listed((try held(caller, FittingHeld.Labels)), label)), count) != 0
            get PyObject_CallOneArg((try held(caller, FittingHeld.Counter)), numbers) else raise NumberingError.Raised

    public:
        # Whether a value is one of Python's own floats, and then its number.
        def float_of(float: py::Object, value: py::Object, output: mutable f64&) -> i64 error[NumberingError]:
            kind: py::Object = get PyObject_Type(value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(kind)
            return 1 if Py_Is(kind, float) == 0
            output <- PyFloat_AsDouble(value)
            0

        # The same for one who is told of intervals alone. Python has the error of what stopped.
        def measured_in(float: py::Object, value: py::Object, output: mutable f64&) -> i64 error[IntervalError]:
            catch float_of(float, value, output):
                answer: answer
                error _: raise IntervalError.Stopped

        def measure(caller: py::Object, row: i64, measured: mutable f64&) -> i64 error[NumberingError]:
            given: py::Object =
                invoke: py::Object = try held(caller, FittingHeld.Invoke)
                rows: py::Object = try held(caller, FittingHeld.Rows)
                inputs: py::Object = try PythonValues::item(rows, row.isize())
                try PythonCalls::said(invoke, (try held(caller, FittingHeld.Measurement)), inputs)
            defer block:
                Py_DecRef(given)
            try float_of((try held(caller, FittingHeld.Float)), given, measured)

        def rank(caller: py::Object, below: view[i64], above: view[i64], order: view[i64], liked: mutable f64&) -> i64 error[NumberingError] can[Abort.Panic]:
            left: py::Object = try counter(caller, below, order)
            defer block:
                Py_DecRef(left)
            right: py::Object = try counter(caller, above, order)
            defer block:
                Py_DecRef(right)
            given: py::Object = try PythonCalls::called((try held(caller, FittingHeld.Rank)), left, right)
            defer block:
                Py_DecRef(given)
            liked <- PyFloat_AsDouble(given)
            raise NumberingError.Raised if PyErr_Occurred() != null
            0

        def place(caller: py::Object, lower: f64, upper: f64, boundary: mutable f64&) -> i64 error[NumberingError]:
            first: py::Object = get PyFloat_FromDouble(lower) else raise NumberingError.Raised
            defer block:
                Py_DecRef(first)
            second: py::Object = get PyFloat_FromDouble(upper) else raise NumberingError.Raised
            defer block:
                Py_DecRef(second)
            given: py::Object = try PythonCalls::called((try held(caller, FittingHeld.Place)), first, second)
            defer block:
                Py_DecRef(given)
            try float_of((try held(caller, FittingHeld.Float)), given, boundary)

handler static AskedIntervals(caller: py::Object) for IntervalCaller:
    def measure(row: i64, measured: mutable f64&) -> i64:
        catch PythonIntervals::measure(caller, row, measured):
            answer: answer
            error _: -1

    def rank(below: view[i64], above: view[i64], order: view[i64], liked: mutable f64&) -> i64:
        catch PythonIntervals::rank(caller, below, above, order, liked):
            answer: answer
            error _: -1

    def place(lower: f64, upper: f64, boundary: mutable f64&) -> i64:
        catch PythonIntervals::place(caller, lower, upper, boundary):
            answer: answer
            error _: -1
