include "std:python_rows.elisa"

extern PyTuple_New(size: isize) -> py::Object?
extern PyObject_Type(value: py::Object) -> py::Object?

module FloatRows:
    public:
        # One tuple argument per graph step. The outer tuple keeps every
        # borrowed argument alive until both private columns are complete.
        def pack_unary(rows: py::Object, targets: py::Object, width: usize, design: mutable view[f64], ends: mutable view[i64], feedback: mutable view[f64]) -> bool can[Abort.Panic]:
            return false if:
                width == 0 or design.len % width != 0 or design.len / width != ends.len
                feedback.len != ends.len or not PythonRows::column(targets, feedback)
            tuple_type: py::Object = get take_type(PyTuple_New(0)) else return false
            defer block:
                Py_DecRef(tuple_type)
            return false if not exact(rows, tuple_type) or PyTuple_Size(rows) != ends.len.isize()
            for index in 0..<ends.len |design, ends|:
                stop: usize = (index + 1) * width
                _ =
                    vector: py::Object =
                        arguments: py::Object = get PyTuple_GetItem(rows, index.isize()) else return false
                        return false if not exact(arguments, tuple_type) or PyTuple_Size(arguments) != 1
                        get PyTuple_GetItem(arguments, 0) else return false
                    return false if not exact(vector, tuple_type)
                    return false if not PythonRows::column(vector, design[stop - width:stop])
                ends[index] <- stop.i64() * 8
            true

    private:
        def exact(value: py::Object, expected: py::Object) -> bool:
            actual: py::Object = get PyObject_Type(value) else return false
            defer block:
                Py_DecRef(actual)
            actual == expected

        def take_type(value: py::Object?) -> py::Object?:
            owned: py::Object = get value else return null
            defer block:
                Py_DecRef(owned)
            PyObject_Type(owned)
