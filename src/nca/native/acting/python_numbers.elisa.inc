"""Reading a Python caller's numbers and calling its functions."""
include "../credit/values.elisa.inc"

extern PyObject_Vectorcall(callable: py::Object, args: py::Object&, count: usize, names: py::Object?) -> py::Object?
extern PyMapping_Items(mapping: py::Object) -> py::Object?
extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?
extern Py_IncRef(value: py::Object) -> void

module PythonNumbers:
    public:
        # An item of a list.
        def at(values: py::Object, place: i64) -> py::Object error[NumberingError]:
            get PyList_GetItem(values, place.isize()) else raise NumberingError.Raised

        def real(value: py::Object) -> f64 error[NumberingError]:
            number: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if number == -1.0 and PyErr_Occurred() != null
            number
