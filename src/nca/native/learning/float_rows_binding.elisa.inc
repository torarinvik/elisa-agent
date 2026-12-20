extern PyTuple_New(size: isize) -> py::Object?
extern PyFloat_FromDouble(value: f64) -> py::Object?
extern PyObject_Type(value: py::Object) -> py::Object?
extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyIter_Check(value: py::Object) -> i32
extern PyIter_Next(value: py::Object) -> py::Object?
extern PyObject_CallOneArg(callback: py::Object, value: py::Object) -> py::Object?
extern PyErr_Occurred() -> py::Object?
@link_name("dlopen")
extern open_python_process(path: u8&?, mode: i32) -> void&?

module FloatRows:
    public:
        # The host owns the two unpublished buffers. A false result leaves
        # general sequence handling and error reporting to the caller.
        def pack_affine(keys: py::Object, labels: py::Object, width: usize, responses: usize, inputs: mutable view[f64], outputs: mutable view[f64]) -> bool can[Abort.Panic]:
            pack_columns(keys, labels, width, responses, inputs, outputs)

        def pack_matrix(rows: py::Object, width: usize, values: mutable view[f64]) -> bool can[Abort.Panic]:
            empty: mutable darray[f64] = []
            pack_columns(rows, null, width, null, values, empty[:])

        def pack_scalar(keys: py::Object, labels: py::Object, inputs: mutable view[f64], outputs: mutable view[f64]) -> bool can[Abort.Panic]:
            pack_columns(keys, labels, null, null, inputs, outputs)

        def pack_regression(rows: py::Object, targets: py::Object, width: usize, design: mutable view[f64], feedback: mutable view[f64]) -> bool can[Abort.Panic]:
            pack_columns(rows, targets, width, null, design, feedback)

        # Each observed row is owned until its validation and copy finish.
        # The caller publishes the design only on success.
        def capture_regression(iterator: py::Object, normalize: py::Object, width: usize, design: mutable view[f64]) -> i64 can[Abort.Panic]:
            return CaptureStatus.Misaligned.i64() if PyIter_Check(iterator) == 0 or width == 0 or design.len % width != 0
            can SnapshotSource with PythonSnapshots(iterator):
                if open_python_process(null, 2) is process:
                    defer block:
                        _ = close_library(process)
                    if lookup_symbol(process, "Py_TYPE") is inspector:
                        can TypeInspection with BorrowedType(inspector):
                            return capture_rows(normalize, width, design).i64()
                can TypeInspection with OwnedType():
                    return capture_rows(normalize, width, design).i64()

    private:
        enum CaptureStatus:
            Complete
            InconsistentWidth
            InvalidObservation
            Misaligned

        effect SnapshotSource:
            def next() -> py::Object?

        handler static PythonSnapshots(iterator: py::Object) for SnapshotSource:
            def next() -> py::Object?:
                PyIter_Next(iterator)

        effect TypeInspection:
            def exact(value: py::Object, expected: py::Object) -> bool

        # Python 3.14 exports the borrowed accessor in the stable ABI.
        handler static BorrowedType(inspector: void&) for TypeInspection:
            def exact(value: py::Object, expected: py::Object) -> bool:
                (inspector.call_as[fn(py::Object) -> py::Object](value) can Unsafe.PointerCast) == expected

        handler static OwnedType() for TypeInspection:
            def exact(value: py::Object, expected: py::Object) -> bool:
                actual: py::Object = get PyObject_Type(value) else return false
                defer block:
                    Py_DecRef(actual)
                actual == expected

        # A malformed observation fails before the next callback. A dimension
        # discrepancy is reported after validating the remaining observations.
        def capture_rows(normalize: py::Object, width: usize, design: mutable view[f64]) -> CaptureStatus can[Abort.Panic, SnapshotSource, TypeInspection]:
            tuple_type: py::Object = get take_type(PyTuple_New(0)) else return CaptureStatus.InvalidObservation
            defer block:
                Py_DecRef(tuple_type)
            float_type: py::Object = get take_type(PyFloat_FromDouble(0.0)) else return CaptureStatus.InvalidObservation
            defer block:
                Py_DecRef(float_type)
            offset, ragged, excess =
                while true |design, offset: usize = 0, ragged: bool = false, excess: bool = false| -> (offset, ragged, excess):
                    value: py::Object = get SnapshotSource.next() else break
                    defer block:
                        Py_DecRef(value)
                    if offset < design.len and TypeInspection.exact(value, tuple_type) and PyTuple_Size(value) == width.isize():
                        return CaptureStatus.InvalidObservation if not pack_values(value, float_type, design[offset:offset + width])
                        offset <- offset + width
                    else:
                        row: py::Object = get PyObject_CallOneArg(normalize, value) else return CaptureStatus.InvalidObservation
                        defer block:
                            Py_DecRef(row)
                        if PyTuple_Size(row) != width.isize():
                            ragged <- true
                        elif offset < design.len:
                            return CaptureStatus.InvalidObservation if not pack_values(row, float_type, design[offset:offset + width])
                            offset <- offset + width
                        else:
                            excess <- true
            return CaptureStatus.InvalidObservation if PyErr_Occurred() != null
            return CaptureStatus.InconsistentWidth if ragged
            return CaptureStatus.Misaligned if excess or offset != design.len
            CaptureStatus.Complete

        def pack_columns(keys: py::Object, labels: py::Object?, width: usize?, responses: usize?, inputs: mutable view[f64], outputs: mutable view[f64]) -> bool can[Abort.Panic]:
            count: isize = PyTuple_Size(keys)
            return false if count <= 0
            if labels is targets:
                return false if PyTuple_Size(targets) != count
            if open_python_process(null, 2) is process:
                defer block:
                    _ = close_library(process)
                if lookup_symbol(process, "Py_TYPE") is inspector:
                    can TypeInspection with BorrowedType(inspector):
                        return pack_typed_columns(keys, labels, count, width, responses, inputs, outputs)
            can TypeInspection with OwnedType():
                return pack_typed_columns(keys, labels, count, width, responses, inputs, outputs)

        def pack_typed_columns(keys: py::Object, labels: py::Object?, count: isize, width: usize?, responses: usize?, inputs: mutable view[f64], outputs: mutable view[f64]) -> bool can[Abort.Panic, TypeInspection]:
            requires count > 0
            tuple_type: py::Object = get take_type(PyTuple_New(0)) else return false
            defer block:
                Py_DecRef(tuple_type)
            float_type: py::Object = get take_type(PyFloat_FromDouble(0.0)) else return false
            defer block:
                Py_DecRef(float_type)
            if width is dimensions:
                return false if not pack_rows(keys, count, dimensions, tuple_type, float_type, inputs)
            else:
                return false if inputs.len != count.usize() or not pack_values(keys, float_type, inputs)
            targets: py::Object = get labels else return outputs.len == 0
            if responses is columns:
                return pack_rows(targets, count, columns, tuple_type, float_type, outputs)
            outputs.len == count.usize() and pack_values(targets, float_type, outputs)

        @inline(always)
        def pack_values(row: py::Object, float_type: py::Object, values: mutable view[f64]) -> bool can[Abort.Panic, TypeInspection]:
            for position in 0..<values.len |values|:
                values[position] <-
                    value: f64 =
                        item: py::Object = get PyTuple_GetItem(row, position.isize()) else return false
                        return false if not TypeInspection.exact(item, float_type)
                        PyFloat_AsDouble(item)
                    return false if value - value != 0.0
                    value
            true

        def take_type(value: py::Object?) -> py::Object?:
            owned: py::Object = get value else return null
            defer block:
                Py_DecRef(owned)
            PyObject_Type(owned)

        def pack_rows(rows: py::Object, count: isize, width: usize, tuple_type: py::Object, float_type: py::Object, values: mutable view[f64]) -> bool can[Abort.Panic, TypeInspection]:
            requires count > 0
            return false if:
                width == 0 and values.len != 0
                width != 0 and (values.len % width != 0 or values.len / width != count.usize())
            for index in 0..<count |values|:
                row: py::Object = get PyTuple_GetItem(rows, index) else return false
                return false if not TypeInspection.exact(row, tuple_type) or PyTuple_Size(row) != width.isize()
                offset: usize = index.usize() * width
                return false if not pack_values(row, float_type, values[offset:offset + width])
            true
