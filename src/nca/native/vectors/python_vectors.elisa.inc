"""
Vectors of a Python caller (THEORY §36.19 to §36.54), who has the cases, the expert that measures them and what they should give.
"""
include "./directions.elisa.inc"
include "./regressions.elisa.inc"
include "../intervals/python_cases.elisa.inc"
include "../credit/python_refusals.elisa.inc"
include "std:python_rows.elisa"

extern PyErr_Clear() -> void
extern PySequence_Tuple(value: py::Object) -> py::Object?

# What the tuple of a caller holds who has cases measured. The first four and the last stand where `FittingHeld` has them.
const enum VectorsHeld of i64:
    # A function of the measuring expert and the inputs of a case, the expert, and the cases, each a tuple of inputs.
    Invoke = 0
    Measurement = 1
    Rows = 2
    # Python's type of numbers.
    Float = 3
    # The kind of error and the text that refuse what is no tuple.
    Untyped = 4
    # What says where a boundary is put.
    Place = 7

module PythonVectors:
    private:
        # Reads the items of a tuple that is not one of Python's own or has an item that is no finite float.
        def read_items(float: py::Object, value: py::Object, values: mutable view[f64]) -> i64 error[NumberingError] can[Abort.Panic]:
            for place in 0..<values.len |values|:
                number: mutable f64 = 0.0
                return 1 if (try PythonIntervals::float_of(float, (try PythonValues::item(value, place.isize())), &number)) != 0 or number - number != 0.0
                values[place] <- number
            0

        def number_in(float: py::Object, value: py::Object, number: mutable f64&) -> i64 error[VectorError]:
            catch PythonIntervals::float_of(float, value, number):
                answer: answer
                error _: raise VectorError.Stopped

        def held(caller: py::Object, place: VectorsHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

    public:
        # Adds the numbers of a tuple. Gives 1 where one is no finite float, and refuses as `untyped` says what is no tuple.
        def read(float: py::Object, untyped: py::Object, value: py::Object, values: mutable darray[f64]&) -> i64 error[NumberingError] can[Abort.Panic]:
            before: usize = values.count
            _ = |values|
                size: isize = PyTuple_Size(value)
                if size < 0:
                    PyErr_Clear()
                    try PythonRefusals::refuse(untyped)
                return 0 if size == 0
                values.resize(before + size.usize())
            return 0 if PythonRows::column(value, values[before:])
            try read_items(float, value, values[before:])

        def measure(caller: py::Object, row: i64, values: mutable darray[f64]&) -> i64 error[NumberingError] can[Abort.Panic]:
            given: py::Object =
                invoke: py::Object = try held(caller, VectorsHeld.Invoke)
                measurement: py::Object = try held(caller, VectorsHeld.Measurement)
                rows: py::Object = try held(caller, VectorsHeld.Rows)
                try PythonCalls::said(invoke, measurement, (try PythonValues::item(rows, row.isize())))
            defer block:
                Py_DecRef(given)
            float: py::Object = try held(caller, VectorsHeld.Float)
            untyped: py::Object = try held(caller, VectorsHeld.Untyped)
            try read(float, untyped, given, values)

        # Reads one of the vectors that a caller has already in a tuple. Any sequence serves for a tuple where `listed`.
        def read_row(rows: py::Object, listed: bool, row: i64, float: py::Object, untyped: py::Object, values: mutable darray[f64]&) -> i64 error[NumberingError] can[Abort.Panic]:
            return try read(float, untyped, (try PythonValues::item(rows, row.isize())), values) if not listed
            copy: py::Object = get PySequence_Tuple(try PythonValues::item(rows, row.isize())) else raise NumberingError.Raised
            defer block:
                Py_DecRef(copy)
            try read(float, untyped, copy, values)

        # The numbers of equal labels in the order in which they come.
        def numbered(given: py::Object) -> LabelledVectors error[NumberingError] can[Memory.Allocate]:
            numbers: py::Object = get PyDict_New() else raise NumberingError.Raised
            defer block:
                Py_DecRef(numbers)
            labels: darray[i64] = [(try PythonValues::value_number((try PythonValues::item(given, at)), numbers, PyDict_Size(numbers).i64())) for at in 0..<PyTuple_Size(given)]
            LabelledVectors{labels: labels, classes: PyDict_Size(numbers).i64()}

        # The same for one who is told of vectors alone. Python has the error of what stopped.
        def cases(labels: py::Object) -> LabelledVectors error[VectorError] can[Memory.Allocate, Abort.Panic]:
            catch numbered(labels):
                cases: cases
                error _: raise VectorError.Stopped

        # The numbers of one vector.
        def vector(value: py::Object, float: py::Object, untyped: py::Object) -> darray[f64] error[VectorError] can[Memory.Allocate, Abort.Panic]:
            values: mutable darray[f64] = []
            _ = |values|
                try add(&values, value, float, untyped)
            values

        # One of Python's own floats that is finite.
        def finite_float(value: py::Object, float: py::Object) -> f64 error[VectorError] can[Abort.Panic]:
            number: mutable f64 = 0.0
            raise VectorError.Infinite if (try number_in(float, value, &number)) != 0 or number - number != 0.0
            number

        def add(values: mutable darray[f64]&, value: py::Object, float: py::Object, untyped: py::Object) -> void error[VectorError] can[Memory.Allocate, Abort.Panic]:
            answer: i64 =
                catch read(float, untyped, value, values):
                    answer: answer
                    error _: raise VectorError.Stopped
            raise VectorError.Infinite if answer != 0

handler static AskedVectors(caller: py::Object) for VectorCaller:
    def measure(row: i64, values: mutable darray[f64]&) -> i64:
        catch PythonVectors::measure(caller, row, values):
            answer: answer
            error _: -1

# The vectors that a caller has already, `rows` of them in a tuple.
handler static HeldVectors(rows: py::Object, listed: bool, float: py::Object, untyped: py::Object) for VectorCaller:
    def measure(row: i64, values: mutable darray[f64]&) -> i64:
        catch PythonVectors::read_row(rows, listed, row, float, untyped, values):
            answer: answer
            error _: -1
