"""Calls of a Python caller's functions, and what they answer."""
include "./values.elisa.inc"

extern PyObject_RichCompare(left: py::Object, right: py::Object, operation: i32) -> py::Object?
extern PyObject_Vectorcall(function: py::Object, arguments: py::Object&, count: usize, names: uintptr) -> py::Object?
extern PyObject_IsTrue(value: py::Object) -> i32
extern PyTuple_New(size: isize) -> py::Object?
extern PyTuple_SetItem(value: py::Object, index: isize, item: py::Object) -> i32
extern PyList_SetItem(value: py::Object, index: isize, item: py::Object) -> i32
extern Py_IncRef(value: py::Object) -> void

module PythonCalls:
    private:
        const Equal: i32 = 2

    public:
        # A tuple of two values.
        def pair(first: py::Object, second: py::Object) -> py::Object error[NumberingError]:
            made: py::Object = get PyTuple_New(2) else raise NumberingError.Raised
            Py_IncRef(first)
            Py_IncRef(second)
            raise NumberingError.Raised if PyTuple_SetItem(made, 0, first) != 0 or PyTuple_SetItem(made, 1, second) != 0
            made

        # Whether two values are equal, as Python says it.
        def equality(first: py::Object, second: py::Object) -> py::Object error[NumberingError]:
            get PyObject_RichCompare(first, second, Equal) else raise NumberingError.Raised

        def truth(value: py::Object) -> bool error[NumberingError]:
            answer: i32 = PyObject_IsTrue(value)
            raise NumberingError.Raised if answer < 0
            answer != 0

        def listed(values: py::Object, at: i64) -> py::Object error[NumberingError]:
            get PyList_GetItem(values, at.isize()) else raise NumberingError.Raised

        # What a function answers to two arguments, which is the caller's to let go.
        def called(function: py::Object, first: py::Object, second: py::Object) -> py::Object error[NumberingError]:
            arguments: py::Object[2] = [first, second]
            get PyObject_Vectorcall(function, &arguments[0], 2, 0) else raise NumberingError.Raised

        # What a caller's function says of an expert and the inputs of a case, which is the caller's to let go.
        def said(invoke: py::Object, expert: py::Object, inputs: py::Object) -> py::Object error[NumberingError]:
            arguments: py::Object = get PyTuple_New(PyTuple_Size(inputs) + 1) else raise NumberingError.Raised
            defer block:
                Py_DecRef(arguments)
            Py_IncRef(expert)
            raise NumberingError.Raised if PyTuple_SetItem(arguments, 0, expert) != 0
            for at in 0..<PyTuple_Size(inputs):
                input: py::Object = try PythonValues::item(inputs, at)
                Py_IncRef(input)
                raise NumberingError.Raised if PyTuple_SetItem(arguments, at + 1, input) != 0
            get PyObject_CallObject(invoke, arguments) else raise NumberingError.Raised

        # Adds a value to a list, which then has it alone.
        def append_new(values: py::Object, value: py::Object) -> void error[NumberingError]:
            defer block:
                Py_DecRef(value)
            raise NumberingError.Raised if PyList_Append(values, value) != 0

        # Gives a value the next number, which is that of its place in a list.
        def numbered(value: py::Object, numbers: py::Object, values: py::Object) -> i64 error[NumberingError]:
            number: i64 = try PythonValues::value_number(value, numbers, PyList_Size(values).i64())
            raise NumberingError.Raised if number == PyList_Size(values).i64() and PyList_Append(values, value) != 0
            number
