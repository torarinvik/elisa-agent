"""
Values of a Python caller in the form in which JSON stores them (THEORY §36.11): a tuple is a dictionary that has a list of
its items under `$tuple`, and every other value stands for itself. `python_values.elisa.inc` writes the same as text.

`kinds` has the types that `ValueTexts` names, and after them those of dictionaries and lists.
"""
include "./python_values.elisa.inc"
include "../discovery/quotients.elisa.inc"

extern PyTuple_New(size: isize) -> py::Object?
extern PyTuple_SetItem(value: py::Object, index: isize, item: py::Object) -> i32
extern PyTuple_Size(value: py::Object) -> isize
extern PyTuple_GetItem(value: py::Object, index: isize) -> py::Object?
extern PyList_New(size: isize) -> py::Object?
extern PyList_SetItem(value: py::Object, index: isize, item: py::Object) -> i32
extern PyList_Size(value: py::Object) -> isize
extern PyList_GetItem(value: py::Object, index: isize) -> py::Object?
extern PyList_Append(value: py::Object, item: py::Object) -> i32
extern PyDict_New() -> py::Object?
extern PyDict_Size(value: py::Object) -> isize
extern PyDict_SetItem(value: py::Object, key: py::Object, item: py::Object) -> i32
extern PyDict_GetItemWithError(value: py::Object, key: py::Object) -> py::Object?
extern PyUnicode_FromString(text: cstr) -> py::Object?
extern PyErr_Occurred() -> py::Object?
extern Py_IncRef(value: py::Object) -> void
extern Py_DecRef(value: py::Object) -> void

module StoredValues:
    private:
        const Dictionary: usize = 6
        const Listed: usize = 7

        def is_a(value: py::Object, kind: py::Object) -> bool error[ValueTextError]:
            own: py::Object = get PyObject_Type(value) else raise ValueTextError.Raised
            defer block:
                Py_DecRef(own)
            own == kind

        def deeper(level: i32) -> void error[ValueTextError]:
            raise ValueTextError.Deep if ValueTexts::too_large(level)
            raise ValueTextError.Raised if Py_EnterRecursiveCall(" while reading a tuple") != 0

        # A value that is no tuple, once more in use. It must be one that JSON can write.
        def plain(value: py::Object, kinds: view[py::Object]) -> py::Object error[ValueTextError] can[Abort.Panic, Unsafe.PointerCast]:
            try ValueTexts::check(value, kinds)
            Py_IncRef(value)
            value

        def stored_items(value: py::Object, kinds: view[py::Object], level: i32, items: py::Object) -> void error[ValueTextError] can[Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<PyTuple_Size(value):
                item: py::Object = try stored_within((get PyTuple_GetItem(value, at) else raise ValueTextError.Raised), kinds, level + 1)
                raise ValueTextError.Raised if PyList_SetItem(items, at, item) != 0

        def stored_tuple(value: py::Object, kinds: view[py::Object], level: i32, made: py::Object) -> void error[ValueTextError] can[Abort.Panic, Unsafe.PointerCast]:
            items: py::Object = get PyList_New(PyTuple_Size(value)) else raise ValueTextError.Raised
            defer block:
                Py_DecRef(items)
            try stored_items(value, kinds, level, items)
            name: py::Object = get PyUnicode_FromString("$tuple") else raise ValueTextError.Raised
            defer block:
                Py_DecRef(name)
            raise ValueTextError.Raised if PyDict_SetItem(made, name, items) != 0

        # A new object that a function fills, or none where that fails.
        def stored_within(value: py::Object, kinds: view[py::Object], level: i32) -> py::Object error[ValueTextError] can[Abort.Panic, Unsafe.PointerCast]:
            return try plain(value, kinds) if not try is_a(value, kinds[ValueTexts::TupleKind])
            try deeper(level)
            defer block:
                Py_LeaveRecursiveCall()
            made: py::Object = get PyDict_New() else raise ValueTextError.Raised
            catch stored_tuple(value, kinds, level, made):
                _: made
                error reason:
                    Py_DecRef(made)
                    raise reason

        # The items of a stored tuple, or nothing where a dictionary is none.
        def items_of(data: py::Object, kinds: view[py::Object]) -> py::Object error[ValueTextError] can[Abort.Panic]:
            raise ValueTextError.Unsupported if PyDict_Size(data) != 1
            name: py::Object = get PyUnicode_FromString("$tuple") else raise ValueTextError.Raised
            defer block:
                Py_DecRef(name)
            if PyDict_GetItemWithError(data, name) is items:
                raise ValueTextError.Unsupported if not try is_a(items, kinds[Listed])
                return items
            raise ValueTextError.Raised if PyErr_Occurred() != null
            raise ValueTextError.Unsupported

        def restored_items(items: py::Object, kinds: view[py::Object], level: i32, made: py::Object) -> void error[ValueTextError] can[Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<PyTuple_Size(made):
                item: py::Object = try restored_within((get PyList_GetItem(items, at) else raise ValueTextError.Raised), kinds, level + 1)
                raise ValueTextError.Raised if PyTuple_SetItem(made, at, item) != 0

        def restored_within(data: py::Object, kinds: view[py::Object], level: i32) -> py::Object error[ValueTextError] can[Abort.Panic, Unsafe.PointerCast]:
            return try plain(data, kinds) if not try is_a(data, kinds[Dictionary])
            items: py::Object = try items_of(data, kinds)
            try deeper(level)
            defer block:
                Py_LeaveRecursiveCall()
            made: py::Object = get PyTuple_New(PyList_Size(items)) else raise ValueTextError.Raised
            catch restored_items(items, kinds, level, made):
                _: made
                error reason:
                    Py_DecRef(made)
                    raise reason

        # Adds a value to a list, which then has it alone.
        def append(values: py::Object, value: py::Object) -> void error[ValueTextError]:
            defer block:
                Py_DecRef(value)
            raise ValueTextError.Raised if PyList_Append(values, value) != 0

    public:
        # The stored form of a value, and a value by its stored form. Both are the caller's to let go.
        def stored(value: py::Object, kinds: view[py::Object]) -> py::Object error[ValueTextError] can[Abort.Panic, Unsafe.PointerCast]:
            try stored_within(value, kinds, 0)

        def restored(data: py::Object, kinds: view[py::Object]) -> py::Object error[ValueTextError] can[Abort.Panic, Unsafe.PointerCast]:
            try restored_within(data, kinds, 0)

        # Adds the stored form of each value of a tuple to a list, and the other way round.
        def store(values: py::Object, kinds: view[py::Object], given: py::Object) -> void error[ValueTextError] can[Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<PyTuple_Size(values):
                try append(given, (try stored((get PyTuple_GetItem(values, at) else raise ValueTextError.Raised), kinds)))

        def restore(values: py::Object, kinds: view[py::Object], given: py::Object) -> void error[ValueTextError] can[Abort.Panic, Unsafe.PointerCast]:
            for at in 0..<PyTuple_Size(values):
                try append(given, (try restored((get PyTuple_GetItem(values, at) else raise ValueTextError.Raised), kinds)))

        # The places of some keys in the order of the bytes that each is written as (`Quotients::ordered`).
        def order(keys: py::Object, kinds: view[py::Object]) -> darray[i64] error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            written: WrittenKeys =
                for at in 0..<PyTuple_Size(keys) |written: WrittenKeys = WrittenKeys{bytes: [], ends: []}| -> written:
                    try ValueTexts::add((get PyTuple_GetItem(keys, at) else raise ValueTextError.Raised), kinds[0:ValueTexts::Kinds], &written.bytes)
                    written.ends.push(written.bytes.count.i64())
            Quotients::ordered(&written)
