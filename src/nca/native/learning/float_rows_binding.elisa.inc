extern PyTuple_New(size: isize) -> py::Object?
extern PyFloat_FromDouble(value: f64) -> py::Object?
extern PyObject_Type(value: py::Object) -> py::Object?
extern PyFloat_AsDouble(value: py::Object) -> f64

module FloatRows:
    public:
        # The host owns the two unpublished buffers. A false result leaves
        # general sequence handling and error reporting to the caller.
        def pack_affine(keys: py::Object, labels: py::Object, width: usize, responses: usize, inputs: mutable view[f64], outputs: mutable view[f64]) -> bool can[Abort.Panic]:
            pack_columns(keys, labels, width, responses, inputs, outputs)

        def pack_regression(rows: py::Object, targets: py::Object, width: usize, design: mutable view[f64], feedback: mutable view[f64]) -> bool can[Abort.Panic]:
            pack_columns(rows, targets, width, null, design, feedback)

    private:
        def pack_columns(keys: py::Object, labels: py::Object, width: usize, responses: usize?, inputs: mutable view[f64], outputs: mutable view[f64]) -> bool can[Abort.Panic]:
            count: isize = PyTuple_Size(keys)
            return false if count <= 0 or PyTuple_Size(labels) != count
            tuple_type: py::Object = get take_type(PyTuple_New(0)) else return false
            defer block:
                Py_DecRef(tuple_type)
            float_type: py::Object = get take_type(PyFloat_FromDouble(0.0)) else return false
            defer block:
                Py_DecRef(float_type)
            return false if not pack_rows(keys, count, width, tuple_type, float_type, inputs)
            if responses is columns:
                return pack_rows(labels, count, columns, tuple_type, float_type, outputs)
            outputs.len == count.usize() and pack_values(labels, float_type, outputs)

        @inline(always)
        def pack_values(row: py::Object, float_type: py::Object, values: mutable view[f64]) -> bool can[Abort.Panic]:
            for position in 0..<values.len |values|:
                values[position] <-
                    value: f64 =
                        item: py::Object = get PyTuple_GetItem(row, position.isize()) else return false
                        return false if not exact_type(item, float_type)
                        PyFloat_AsDouble(item)
                    return false if value - value != 0.0
                    value
            true

        def take_type(value: py::Object?) -> py::Object?:
            owned: py::Object = get value else return null
            defer block:
                Py_DecRef(owned)
            PyObject_Type(owned)

        @inline(always)
        def exact_type(value: py::Object, expected: py::Object) -> bool:
            actual: py::Object = get PyObject_Type(value) else return false
            defer block:
                Py_DecRef(actual)
            actual == expected

        def pack_rows(rows: py::Object, count: isize, width: usize, tuple_type: py::Object, float_type: py::Object, values: mutable view[f64]) -> bool can[Abort.Panic]:
            requires count > 0
            return false if:
                width == 0 and values.len != 0
                width != 0 and (values.len % width != 0 or values.len / width != count.usize())
            for index in 0..<count |values|:
                row: py::Object = get PyTuple_GetItem(rows, index) else return false
                return false if not exact_type(row, tuple_type) or PyTuple_Size(row) != width.isize()
                offset: usize = index.usize() * width
                return false if not pack_values(row, float_type, values[offset:offset + width])
            true
