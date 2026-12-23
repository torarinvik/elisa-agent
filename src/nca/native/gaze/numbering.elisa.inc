"""Looks of a Python caller as numbers: a dictionary holds the number of each value met, equal ones the same."""
include "./reading.elisa.inc"
include "../credit/values.elisa.inc"

extern PyTuple_New(size: isize) -> py::Object?
extern PyTuple_SetItem(value: py::Object, index: isize, item: py::Object) -> i32
extern PyObject_CallOneArg(function: py::Object, argument: py::Object) -> py::Object?
extern PyDict_Size(value: py::Object) -> isize

module LookNumbers:
    private:
        # Makes a position the tuple that the caller's function takes.
        def fill(tuple: py::Object, position: view[i64]) -> void error[NumberingError] can[Abort.Panic]:
            for axis, coordinate in position.enumerate():
                number: py::Object = get PyLong_FromLongLong(coordinate) else raise NumberingError.Raised
                raise NumberingError.Raised if PyTuple_SetItem(tuple, axis.isize(), number) != 0

        def value_at(look: py::Object, position: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            tuple: py::Object = get PyTuple_New(position.len.isize()) else raise NumberingError.Raised
            defer block:
                Py_DecRef(tuple)
            try fill(tuple, position)
            get PyObject_CallOneArg(look, tuple) else raise NumberingError.Raised

    public:
        # The number of what the caller sees at a position, or -1 for nothing. What was never seen gets the next number.
        def seen(look: py::Object, names: py::Object, position: view[i64]) -> i64 error[NumberingError] can[Abort.Panic]:
            value: py::Object = try value_at(look, position)
            defer block:
                Py_DecRef(value)
            return -1 if Py_IsNone(value) != 0
            try PythonValues::value_number(value, names, PyDict_Size(names).i64())

        # What the caller sees at each position that the frame has not shown, in the scene's order.
        def rest(frame: GazeFrame&, scene: GazeScene&, look: py::Object, names: py::Object, first: i64) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            at: mutable darray[i64] = [0 for _ in scene.shape]
            for place in GazeReading::unseen(frame, scene) |at, numbers: darray[i64] = []| -> numbers:
                for axis in 0..<at.count |at|:
                    at[axis] <- GazeScenes::coordinate(scene, scene.order[place], axis)
                number: i64 = try seen(look, names, at[:])
                numbers.push(number + first if number >= 0 else number)
