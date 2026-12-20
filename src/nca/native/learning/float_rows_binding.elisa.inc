include "std:python_rows.elisa"

extern PyTuple_New(size: isize) -> py::Object?
extern PyObject_Type(value: py::Object) -> py::Object?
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
            # A pair of zero-width matrices carries no count in either
            # buffer. The host passes a tuple of keys in that case.
            count: usize =
                if width != 0:
                    inputs.len / width
                elif responses != 0:
                    outputs.len / responses
                else:
                    rows: isize = PyTuple_Size(keys)
                    return false if rows <= 0
                    rows.usize()
            PythonRows::matrix(keys, count, width, inputs) and PythonRows::matrix(labels, count, responses, outputs)

        def pack_scalar(keys: py::Object, labels: py::Object, inputs: mutable view[f64], outputs: mutable view[f64]) -> bool can[Abort.Panic]:
            inputs.len == outputs.len and PythonRows::column(keys, inputs) and PythonRows::column(labels, outputs)

        def pack_regression(rows: py::Object, targets: py::Object, width: usize, design: mutable view[f64], feedback: mutable view[f64]) -> bool can[Abort.Panic]:
            PythonRows::matrix(rows, feedback.len, width, design) and PythonRows::column(targets, feedback)

        # One tuple argument per graph step. The outer tuple keeps every
        # borrowed argument alive until both private columns are complete.
        def pack_unary(rows: py::Object, targets: py::Object, width: usize, design: mutable view[f64], ends: mutable view[i64], feedback: mutable view[f64]) -> bool can[Abort.Panic]:
            return false if:
                width == 0 or design.len % width != 0 or design.len / width != ends.len
                feedback.len != ends.len or not PythonRows::column(targets, feedback)
            tuple_type: py::Object = get take_type(PyTuple_New(0)) else return false
            defer block:
                Py_DecRef(tuple_type)
            can TypeInspection with OwnedType():
                return false if not TypeInspection.exact(rows, tuple_type) or PyTuple_Size(rows) != ends.len.isize()
                for index in 0..<ends.len |design, ends|:
                    stop: usize = (index + 1) * width
                    _ =
                        vector: py::Object =
                            arguments: py::Object = get PyTuple_GetItem(rows, index.isize()) else return false
                            return false if not TypeInspection.exact(arguments, tuple_type) or PyTuple_Size(arguments) != 1
                            get PyTuple_GetItem(arguments, 0) else return false
                        return false if not TypeInspection.exact(vector, tuple_type)
                        return false if not PythonRows::column(vector, design[stop - width:stop])
                    ends[index] <- stop.i64() * 8
            true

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
            offset, ragged, excess =
                while true |design, offset: usize = 0, ragged: bool = false, excess: bool = false| -> (offset, ragged, excess):
                    value: py::Object = get SnapshotSource.next() else break
                    defer block:
                        Py_DecRef(value)
                    if offset < design.len and TypeInspection.exact(value, tuple_type) and PyTuple_Size(value) == width.isize():
                        return CaptureStatus.InvalidObservation if not PythonRows::column(value, design[offset:offset + width])
                        offset <- offset + width
                    else:
                        row: py::Object = get PyObject_CallOneArg(normalize, value) else return CaptureStatus.InvalidObservation
                        defer block:
                            Py_DecRef(row)
                        if PyTuple_Size(row) != width.isize():
                            ragged <- true
                        elif offset < design.len:
                            return CaptureStatus.InvalidObservation if not PythonRows::column(row, design[offset:offset + width])
                            offset <- offset + width
                        else:
                            excess <- true
            return CaptureStatus.InvalidObservation if PyErr_Occurred() != null
            return CaptureStatus.InconsistentWidth if ragged
            return CaptureStatus.Misaligned if excess or offset != design.len
            CaptureStatus.Complete

        def take_type(value: py::Object?) -> py::Object?:
            owned: py::Object = get value else return null
            defer block:
                Py_DecRef(owned)
            PyObject_Type(owned)
