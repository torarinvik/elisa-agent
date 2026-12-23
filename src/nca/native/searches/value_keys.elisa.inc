"""
Numbers for a caller's values: two have the same number where they are built alike from nothing, truth values, integers,
finite floating-point numbers, text, bytes, tuples, lists and dictionaries with text for keys. The types count, so `1`,
`1.0` and true differ, and so do a tuple and a list. Other values, and those nested deeper than `MostNested`, have none.
"""
include "../planning_parts/word_table.elisa.inc"

@intrinsic("elisa.f64_to_bits")
extern number_bits(value: f64) -> u64

extern PyObject_Type(value: py::Object) -> py::Object?
extern PyObject_IsTrue(value: py::Object) -> i32
extern PyLong_AsLongLongAndOverflow(value: py::Object, overflow: mutable i32&) -> i64
extern PyNumber_ToBase(value: py::Object, base: i32) -> py::Object?
extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyUnicode_AsEncodedString(value: py::Object, encoding: cstr, errors: cstr) -> py::Object?
extern PyUnicode_AsUTF8AndSize(value: py::Object, size: mutable isize&) -> uintptr
extern PyBytes_AsStringAndSize(value: py::Object, bytes: mutable uintptr&, size: mutable isize&) -> i32
extern PyTuple_Size(value: py::Object) -> isize
extern PyTuple_GetItem(value: py::Object, index: isize) -> py::Object?
extern PyList_Size(value: py::Object) -> isize
extern PyList_GetItem(value: py::Object, index: isize) -> py::Object?
extern PyList_Sort(value: py::Object) -> i32
extern PyDict_Keys(value: py::Object) -> py::Object?
extern PyDict_GetItemWithError(value: py::Object, key: py::Object) -> py::Object?
extern PyErr_Occurred() -> py::Object?
extern PyErr_Clear() -> void
extern Py_DecRef(value: py::Object) -> void

# The numbers given so far, by the words that spell each value.
struct ValueTable:
    memory: owned region
    words: mutable WordTable @memory

module ValueKeys:
    private:
        # What starts the words of each kind of value. The numbers of the first nine are their places among the types
        # that the caller names.
        const enum Kind of i64:
            Nothing = 0
            Truth = 1
            Integer = 2
            Number = 3
            Text = 4
            Bytes = 5
            Tuple = 6
            List = 7
            Dictionary = 8
            LongInteger = 9
            OddText = 10

        const MostNested: i64 = 400

        # The place of the value's own type among `kinds`, or -1.
        def kind_of(value: py::Object, kinds: view[py::Object]) -> i64 can[Abort.Panic]:
            own: py::Object = get PyObject_Type(value) else return -1
            defer block:
                Py_DecRef(own)
            (place.i64() if kind == own else found for place, kind in kinds.enumerate() with found: i64 = -1)

        def lent(address: uintptr, size: isize) -> view[u8] can[Unsafe.PointerCast]:
            DynArrayView{data: address.cast[u8&], len: size.usize()} can Unsafe.PointerCast

        # The contents of bytes, or of text as UTF-8 where it has that, as long as the object lives.
        def bytes_of(value: py::Object) -> view[u8]? can[Unsafe.PointerCast]:
            address: mutable uintptr = 0
            size: mutable isize = 0
            return null if PyBytes_AsStringAndSize(value, &address, &size) != 0
            lent(address, size)

        def text_of(value: py::Object) -> view[u8]? can[Unsafe.PointerCast]:
            size: mutable isize = 0
            address: uintptr = PyUnicode_AsUTF8AndSize(value, &size)
            return null if address == 0
            lent(address, size)

        # An integer that fits, else nothing.
        def small(value: py::Object) -> i64?:
            overflow: mutable i32 = 0
            number: i64 = PyLong_AsLongLongAndOverflow(value, &overflow)
            number if overflow == 0 else null

        # Adds the count of some bytes and the bytes, eight to a word.
        def spell_bytes(bytes: view[u8], words: mutable darray[i64]&) -> void can[Memory.Allocate, Abort.Panic]:
            words.push(bytes.len.i64())
            for first in 0..<(bytes.len + 7) / 8 |words|:
                words.push(((word << 8) | byte.u64() for byte in bytes[8 * first:min(8 * first + 8, bytes.len)] with word: u64 = 0).i64())

        # Text as UTF-8, or where lone surrogates leave it without, in the encoding that passes them.
        def spell_text(value: py::Object, words: mutable darray[i64]&) -> bool can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if text_of(value) is text:
                words.push(Kind.Text.i64())
                spell_bytes(text, words)
                return true
            PyErr_Clear()
            encoded: py::Object = get PyUnicode_AsEncodedString(value, "utf-8", "surrogatepass") else return false
            defer block:
                Py_DecRef(encoded)
            words.push(Kind.OddText.i64())
            spell_bytes((get bytes_of(encoded) else return false), words)
            true

        def spell_integer(value: py::Object, words: mutable darray[i64]&) -> bool can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if small(value) is number:
                words.push(Kind.Integer.i64())
                words.push(number)
                return true
            digits: py::Object = get PyNumber_ToBase(value, 16) else return false
            defer block:
                Py_DecRef(digits)
            words.push(Kind.LongInteger.i64())
            spell_text(digits, words)

        def spell_number(value: f64, words: mutable darray[i64]&) -> bool can[Memory.Allocate, Abort.Panic]:
            return false if not (value - value == 0.0)
            words.push(Kind.Number.i64())
            words.push(number_bits(value).i64())
            true

        def item_of(value: py::Object, place: isize, listed: bool) -> py::Object?:
            return PyList_GetItem(value, place) if listed
            PyTuple_GetItem(value, place)

        # The items of a tuple or, with `listed`, of a list.
        def spell_items(value: py::Object, listed: bool, kinds: view[py::Object], nested: i64, words: mutable darray[i64]&) -> bool can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            count: isize = PyList_Size(value) if listed else PyTuple_Size(value)
            words.push(count.i64())
            for place in 0..<count |words| -> true:
                item: py::Object = get item_of(value, place, listed) else return false
                return false if not spell(item, kinds, nested + 1, words)

        def is_text(value: py::Object?, kinds: view[py::Object]) -> bool can[Abort.Panic]:
            kind_of((get value else return false), kinds) == Kind.Text.i64()

        def spell_entry(value: py::Object, key: py::Object, kinds: view[py::Object], nested: i64, words: mutable darray[i64]&) -> bool can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            item: py::Object = get PyDict_GetItemWithError(value, key) else return false
            spell_text(key, words) and spell(item, kinds, nested + 1, words)

        # A dictionary's keys in order, each with its value.
        def spell_dictionary(value: py::Object, kinds: view[py::Object], nested: i64, words: mutable darray[i64]&) -> bool can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            keys: py::Object = get PyDict_Keys(value) else return false
            defer block:
                Py_DecRef(keys)
            return false if any place in 0..<PyList_Size(keys) where not is_text(PyList_GetItem(keys, place), kinds)
            return false if PyList_Sort(keys) != 0
            words.push(PyList_Size(keys).i64())
            for place in 0..<PyList_Size(keys) |words| -> true:
                return false if not spell_entry(value, (get PyList_GetItem(keys, place) else return false), kinds, nested, words)

        # Adds the words of a value, or tells that it has none.
        def spell(value: py::Object, kinds: view[py::Object], nested: i64, words: mutable darray[i64]&) -> bool can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return false if nested > MostNested
            kind: i64 = kind_of(value, kinds)
            if kind == Kind.Integer.i64():
                spell_integer(value, words)
            elif kind == Kind.Number.i64():
                spell_number(PyFloat_AsDouble(value), words)
            elif kind == Kind.Text.i64():
                spell_text(value, words)
            elif kind < 0:
                false
            else:
                words.push(kind)
                if kind == Kind.Truth.i64():
                    words.push(PyObject_IsTrue(value).i64())
                    true
                elif kind == Kind.Bytes.i64():
                    spell_bytes((get bytes_of(value) else return false), words)
                    true
                elif kind == Kind.Dictionary.i64():
                    spell_dictionary(value, kinds, nested, words)
                elif kind == Kind.Nothing.i64():
                    true
                else:
                    spell_items(value, kind == Kind.List.i64(), kinds, nested, words)

    public:
        def table() -> ValueTable can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            ValueTable{memory: move memory, words: WordTables::empty()}

        # The value's number, or -1. `kinds` has the types of nothing, truth values, integers, floating-point numbers,
        # text, bytes, tuples, lists and dictionaries.
        def number(table: mutable ValueTable&, value: py::Object, kinds: view[py::Object]) -> i64 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            words: mutable darray[i64] = []
            if not spell(value, kinds, 0, &words):
                PyErr_Clear()
                return -1
            WordTables::intern(&table.words, words[:])
