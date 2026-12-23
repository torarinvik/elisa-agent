"""Spelling a Python caller's values by their content (THEORY §28.5)."""
include "./value_digests.elisa.inc"
include "../acting/python_numbers.elisa.inc"

extern PyObject_IsInstance(value: py::Object, kind: py::Object) -> i32
extern PyObject_Str(value: py::Object) -> py::Object?
extern PyObject_Type(value: py::Object) -> py::Object?
extern PyObject_CallNoArgs(function: py::Object) -> py::Object?
extern PyObject_GetItem(value: py::Object, key: py::Object) -> py::Object?
extern PyObject_GetAttr(value: py::Object, name: py::Object) -> py::Object?
extern PySequence_List(values: py::Object) -> py::Object?
extern PyList_Sort(values: py::Object) -> i32
extern PyUnicode_AsUTF8AndSize(value: py::Object, size: mutable isize&) -> uintptr
extern PyBytes_AsString(value: py::Object) -> uintptr
extern PyBytes_Size(value: py::Object) -> isize
extern Py_IsTrue(value: py::Object) -> i32
extern Py_IsFalse(value: py::Object) -> i32
extern Py_EnterRecursiveCall(where: cstr) -> i32
extern Py_LeaveRecursiveCall() -> void

# The caller's kinds of values: integers, numbers, texts, lists, records and alternatives, the names of an alternative's
# index and value, the function that reads an array as what it is and its bytes, or None for any other value, and the name
# of the method that gives a text's bytes.
struct ValueKinds:
    integer: py::Object
    real: py::Object
    text: py::Object
    list: py::Object
    record: py::Object
    alternative: py::Object
    index: py::Object
    value: py::Object
    block: py::Object
    encode: py::Object

module ValueLabels:
    private:
        def attribute(value: py::Object, name: py::Object) -> py::Object error[NumberingError]:
            get PyObject_GetAttr(value, name) else raise NumberingError.Raised

        def is_a(value: py::Object, kind: py::Object) -> bool error[NumberingError]:
            answer: i32 = PyObject_IsInstance(value, kind)
            raise NumberingError.Raised if answer < 0
            answer > 0

        def lent(address: uintptr, size: isize) -> view[u8] error[NumberingError] can[Unsafe.PointerCast]:
            raise NumberingError.Raised if address == 0
            DynArrayView{data: address.cast[u8&], len: size.usize()} can Unsafe.PointerCast

        def read_text(value: py::Object) -> view[u8] error[NumberingError] can[Unsafe.PointerCast]:
            size: mutable isize = 0
            address: uintptr = PyUnicode_AsUTF8AndSize(value, &size)
            try lent(address, size)

        def read_bytes(value: py::Object) -> view[u8] error[NumberingError] can[Unsafe.PointerCast]:
            try lent(PyBytes_AsString(value), PyBytes_Size(value))

        # A text by its bytes. A kind of text of the caller's own may have an encoding of its own.
        def spell_text(output: mutable darray[u8]&, value: py::Object, kinds: ValueKinds) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kind: py::Object = get PyObject_Type(value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(kind)
            if kind == kinds.text:
                ValueSpelling::text(output, try read_text(value))
                return
            method: py::Object = try attribute(value, kinds.encode)
            defer block:
                Py_DecRef(method)
            encoded: py::Object = get PyObject_CallNoArgs(method) else raise NumberingError.Raised
            defer block:
                Py_DecRef(encoded)
            ValueSpelling::text(output, try read_bytes(encoded))

        # The digits of an integer of any size.
        def spell_integer(output: mutable darray[u8]&, value: py::Object, index: bool) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            digits: py::Object = get PyObject_Str(value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(digits)
            if index:
                ValueSpelling::alternative(output, try read_text(digits))
            else:
                ValueSpelling::integer(output, try read_text(digits))

        def spell_items(output: mutable darray[u8]&, value: py::Object, kinds: ValueKinds) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            items: py::Object = get PySequence_Tuple(value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(items)
            ValueSpelling::list(output, PyTuple_Size(items).usize())
            for place in 0..<PyTuple_Size(items) |output| -> true:
                return false if not (try spell(output, (try PythonValues::item(items, place)), kinds))

        def spell_entry(output: mutable darray[u8]&, value: py::Object, key: py::Object, kinds: ValueKinds) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            item: py::Object = get PyObject_GetItem(value, key) else raise NumberingError.Raised
            defer block:
                Py_DecRef(item)
            try spell_text(output, key, kinds)
            try spell(output, item, kinds)

        # A mapping's keys in order, each with its value.
        def spell_record(output: mutable darray[u8]&, value: py::Object, kinds: ValueKinds) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            keys: py::Object = get PySequence_List(value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(keys)
            for place in 0..<PyList_Size(keys):
                return false if not (try is_a((try PythonNumbers::at(keys, place.i64())), kinds.text))
            raise NumberingError.Raised if PyList_Sort(keys) != 0
            ValueSpelling::record(output, PyList_Size(keys).usize())
            for place in 0..<PyList_Size(keys) |output| -> true:
                return false if not (try spell_entry(output, value, (try PythonNumbers::at(keys, place.i64())), kinds))

        def spell_alternative(output: mutable darray[u8]&, value: py::Object, kinds: ValueKinds) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            index: py::Object = try attribute(value, kinds.index)
            defer block:
                Py_DecRef(index)
            held: py::Object = try attribute(value, kinds.value)
            defer block:
                Py_DecRef(held)
            try spell_integer(output, index, true)
            try spell(output, held, kinds)

        def spell_block(output: mutable darray[u8]&, value: py::Object, kinds: ValueKinds) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            read: py::Object = get PyObject_CallOneArg(kinds.block, value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(read)
            return false if Py_IsNone(read) != 0
            ValueSpelling::block(output, (try read_bytes(try PythonValues::item(read, 0))), (try read_bytes(try PythonValues::item(read, 1))))
            true

        def spell_kind(output: mutable darray[u8]&, value: py::Object, kinds: ValueKinds) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if try is_a(value, kinds.integer):
                try spell_integer(output, value, false)
                return true
            return ValueSpelling::real(output, try PythonNumbers::real(value)) if try is_a(value, kinds.real)
            if try is_a(value, kinds.text):
                try spell_text(output, value, kinds)
                return true
            return try spell_items(output, value, kinds) if try is_a(value, kinds.list)
            return try spell_record(output, value, kinds) if try is_a(value, kinds.record)
            return try spell_alternative(output, value, kinds) if try is_a(value, kinds.alternative)
            try spell_block(output, value, kinds)

        # Adds the spelling of a value, or answers false where it has none.
        def spell(output: mutable darray[u8]&, value: py::Object, kinds: ValueKinds) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if Py_IsNone(value) != 0:
                ValueSpelling::nothing(output)
                return true
            if Py_IsTrue(value) != 0 or Py_IsFalse(value) != 0:
                ValueSpelling::truth(output, Py_IsTrue(value) != 0)
                return true
            raise NumberingError.Raised if Py_EnterRecursiveCall(" while spelling a value") != 0
            defer block:
                Py_LeaveRecursiveCall()
            try spell_kind(output, value, kinds)

    public:
        def of(kinds: py::Object) -> ValueKinds error[NumberingError]:
            ValueKinds{integer: try PythonValues::item(kinds, 0), real: try PythonValues::item(kinds, 1), text: try PythonValues::item(kinds, 2), list: try PythonValues::item(kinds, 3), record: try PythonValues::item(kinds, 4), alternative: try PythonValues::item(kinds, 5), index: try PythonValues::item(kinds, 6), value: try PythonValues::item(kinds, 7), block: try PythonValues::item(kinds, 8), encode: try PythonValues::item(kinds, 9)}

        # Adds the spelling of a value, or answers false where it has none.
        def spelled(output: mutable darray[u8]&, value: py::Object, kinds: ValueKinds) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try spell(output, value, kinds)
