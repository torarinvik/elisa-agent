"""
Values of a Python caller as numbers: those that a dictionary of the caller's holds, and those of one call, which are
numbered in the order in which they come, equal ones alike.

What is equal is what Python calls so, and `1`, `1.0` and `True` are one, as they are in a caller's own dictionaries. This is
so at the boundary to Python alone. An algorithm gets the numbers, and callers of Elisa or C tell kinds of values apart.
"""

extern PyErr_Occurred() -> py::Object?
extern PyObject_Repr(value: py::Object) -> py::Object?
extern PyUnicode_Compare(left: py::Object, right: py::Object) -> i32
extern PySequence_Tuple(value: py::Object) -> py::Object?
extern PyTuple_Size(value: py::Object) -> isize
extern PyTuple_GetItem(value: py::Object, index: isize) -> py::Object?
extern PyTuple_GetSlice(value: py::Object, low: isize, high: isize) -> py::Object?
extern PyObject_CallOneArg(function: py::Object, argument: py::Object) -> py::Object?
extern PyObject_CallObject(function: py::Object, arguments: py::Object) -> py::Object?
extern PyList_New(size: isize) -> py::Object?
extern PyList_Size(value: py::Object) -> isize
extern PyList_GetItem(value: py::Object, index: isize) -> py::Object?
extern PyList_Append(value: py::Object, item: py::Object) -> i32
extern PyDict_New() -> py::Object?
extern PyDict_Size(value: py::Object) -> isize
extern PyDict_GetItemWithError(value: py::Object, key: py::Object) -> py::Object?
extern PyDict_SetItem(value: py::Object, key: py::Object, item: py::Object) -> i32
extern PyLong_AsLongLong(value: py::Object) -> i64
extern PyLong_FromLongLong(value: i64) -> py::Object?
extern Py_IsNone(value: py::Object) -> i32
extern Py_DecRef(value: py::Object) -> void

error NumberingError:
    # Python has the error to raise.
    Raised
    # A proposal is not a way and a value, or these and a number.
    Malformed

module PythonValues:
    public:
        const Unnumbered: i64 = -4611686018427387904

        def whole(value: py::Object) -> i64 error[NumberingError]:
            number: i64 = PyLong_AsLongLong(value)
            raise NumberingError.Raised if number == -1 and PyErr_Occurred() != null
            number

        # The number that a dictionary holds for a value, or `Unnumbered`.
        def number_held(known: py::Object, value: py::Object) -> i64 error[NumberingError]:
            if PyDict_GetItemWithError(known, value) is held:
                return try whole(held)
            raise NumberingError.Raised if PyErr_Occurred() != null
            Unnumbered

        def item(values: py::Object, place: isize) -> py::Object error[NumberingError]:
            get PyTuple_GetItem(values, place) else raise NumberingError.Raised

        def append_text(texts: py::Object, value: py::Object) -> void error[NumberingError]:
            text: py::Object = get PyObject_Repr(value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(text)
            raise NumberingError.Raised if PyList_Append(texts, text) != 0

        # The number of a value among those written in this case, `count` for one that is new.
        def value_number(value: py::Object, known: py::Object, count: i64) -> i64 error[NumberingError]:
            _ =
                held: i64 = try number_held(known, value)
                return held if held != Unnumbered
            number: py::Object = get PyLong_FromLongLong(count) else raise NumberingError.Raised
            defer block:
                Py_DecRef(number)
            raise NumberingError.Raised if PyDict_SetItem(known, value, number) != 0
            count

        def text_before(texts: py::Object, left: i64, right: i64) -> bool error[NumberingError]:
            first: py::Object = get PyList_GetItem(texts, left.isize()) else raise NumberingError.Raised
            second: py::Object = get PyList_GetItem(texts, right.isize()) else raise NumberingError.Raised
            PyUnicode_Compare(first, second) < 0

        # Where a text belongs among sorted ones, before any that are equal.
        def text_place(texts: py::Object, order: view[i64], number: i64) -> usize error[NumberingError] can[Abort.Panic]:
            while low < high |low: usize = 0, high: usize = order.len| -> low:
                middle: usize = (low + high) / 2
                if try text_before(texts, order[middle], number):
                    low <- middle + 1
                else:
                    high <- middle

        # The rank of each text, of equal ones the first having the highest.
        def ranks(texts: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            order: darray[i64] =
                for number in 0..<PyList_Size(texts).i64() |order: darray[i64] = []| -> order:
                    place: usize = try text_place(texts, order[:], number)
                    order.push(number)
                    for back in 0..<order.count - 1 - place |order|:
                        order[order.count - 1 - back] <- order[order.count - 2 - back]
                    order[place] <- number
            for rank, number in order.enumerate() |ranks: darray[i64] = [0 for _ in order]| -> ranks:
                ranks[number] <- rank.i64()

        # The number of a value, asked of the caller where it has none.
        def number_of(known: py::Object, value: py::Object, number: fn(py::Object) -> i64) -> i64 error[NumberingError]:
            _ =
                held: i64 = try number_held(known, value)
                return held if held != Unnumbered
            fresh: i64 = number(value)
            raise NumberingError.Raised if PyErr_Occurred() != null
            fresh
