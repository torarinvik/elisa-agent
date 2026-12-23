"""Numbers given to a Python caller's functions, and taken from what they answer."""
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?

module PythonNumbers:
    private:
        # A new list, and each number in it at once.
        def list_of[T](values: view[T], made: fn(T) -> py::Object?) -> py::Object error[NumberingError] can[Abort.Panic]:
            list: py::Object = get PyList_New(0) else raise NumberingError.Raised
            for value in values:
                try PythonCalls::append_new(list, (get made(value) else raise NumberingError.Raised))
            list

        def whole_object(value: i64) -> py::Object?:
            PyLong_FromLongLong(value)

        def real_object(value: f64) -> py::Object?:
            PyFloat_FromDouble(value)

    public:
        # Lists that are the caller's to let go.
        def wholes(values: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            try list_of(values, whole_object)

        def reals(values: view[f64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            try list_of(values, real_object)

        # What a function answers to whole numbers and then others, which is the caller's to let go.
        def told(function: py::Object, first: darray[i64], then: darray[f64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            arguments: py::Object = get PyTuple_New((first.count + then.count).isize()) else raise NumberingError.Raised
            defer block:
                Py_DecRef(arguments)
            for place, number in first.enumerate():
                raise NumberingError.Raised if PyTuple_SetItem(arguments, place.isize(), try PythonCalls::integer(number)) != 0
            for place, number in then.enumerate():
                made: py::Object = get PyFloat_FromDouble(number) else raise NumberingError.Raised
                raise NumberingError.Raised if PyTuple_SetItem(arguments, (first.count + place).isize(), made) != 0
            get PyObject_CallObject(function, arguments) else raise NumberingError.Raised

        def real(value: py::Object) -> f64 error[NumberingError]:
            number: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if number == -1.0 and PyErr_Occurred() != null
            number

        # The same of answers, which are let go.
        def real_answer(answer: py::Object) -> f64 error[NumberingError]:
            defer block:
                Py_DecRef(answer)
            try real(answer)

        def whole_answer(answer: py::Object) -> i64 error[NumberingError]:
            defer block:
                Py_DecRef(answer)
            try PythonValues::whole(answer)

        def truth_answer(answer: py::Object) -> bool error[NumberingError]:
            defer block:
                Py_DecRef(answer)
            try PythonCalls::truth(answer)
