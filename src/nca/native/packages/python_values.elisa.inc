"""
Values of a Python caller as canonical JSON (THEORY §36.11): nothing, truth values, numbers and strings stand for themselves,
and a tuple is an object with its items under `$tuple`.
"""
include "./canonical.elisa.inc"

extern PyObject_Type(value: py::Object) -> py::Object?
extern PyObject_Str(value: py::Object) -> py::Object?
extern PyLong_AsLongLongAndOverflow(value: py::Object, overflow: mutable i32&) -> i64
extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyUnicode_AsUTF8AndSize(value: py::Object, size: mutable isize&) -> uintptr
extern Py_IsTrue(value: py::Object) -> i32
extern Py_EnterRecursiveCall(place: cstr) -> i32
extern Py_LeaveRecursiveCall() -> void
extern Py_GetRecursionLimit() -> i32

error ValueTextError:
    # Python has the error to raise.
    Raised
    # The value is none of those above.
    Unsupported
    # A number is not finite.
    Infinite
    # Tuples lie in one another too deeply.
    Deep

module ValueTexts:
    private:
        # The places of the types among those that the caller names.
        const enum Kind of i64:
            Text = 0
            Whole = 1
            Real = 2
            Truth = 3
            Nothing = 4
            Tuple = 5

        def kind_of(value: py::Object, kinds: view[py::Object]) -> i64 error[ValueTextError] can[Abort.Panic]:
            own: py::Object = get PyObject_Type(value) else raise ValueTextError.Raised
            defer block:
                Py_DecRef(own)
            for place, kind in kinds.enumerate():
                return place.i64() if kind == own
            raise ValueTextError.Unsupported

        def bytes_of(value: py::Object) -> view[u8] error[ValueTextError] can[Unsafe.PointerCast]:
            size: mutable isize = 0
            address: uintptr = PyUnicode_AsUTF8AndSize(value, &size)
            raise ValueTextError.Raised if address == 0
            DynArrayView{data: address.cast[u8&], len: size.usize()} can Unsafe.PointerCast

        # The letter that escapes a control character, or 0 where it has none.
        def letter(byte: u8) -> u8:
            match byte:
                8: 98
                9: 116
                10: 110
                12: 102
                13: 114
                _: 0

        def hexadecimal(digit: u8) -> u8:
            48 + digit if digit < 10 else 87 + digit

        def escape(byte: u8, text: mutable darray[u8]&) -> void can[Memory.Allocate]:
            text.push(92)
            if byte >= 32:
                text.push(byte)
            elif letter(byte) != 0:
                text.push(letter(byte))
            else:
                text.extend("u00"[:])
                text.push(hexadecimal(byte / 16))
                text.push(hexadecimal(byte % 16))

        # An integer that fits, else nothing.
        def small(value: py::Object) -> i64?:
            overflow: mutable i32 = 0
            number: i64 = PyLong_AsLongLongAndOverflow(value, &overflow)
            number if overflow == 0 else null

        def add_whole(value: py::Object, text: mutable darray[u8]&) -> void error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if small(value) is number:
                add_number(number, text)
                return
            digits: py::Object = get PyObject_Str(value) else raise ValueTextError.Raised
            defer block:
                Py_DecRef(digits)
            text.extend(try bytes_of(digits))

        def add_number(number: i64, text: mutable darray[u8]&) -> void can[Memory.Allocate, Abort.Panic]:
            text.push(45) if number < 0
            text.extend(CanonicalJson::whole_digits(number.u64() if number >= 0 else (-(number + 1)).u64() + 1)[:])

        def add_real(value: py::Object, text: mutable darray[u8]&) -> void error[ValueTextError] can[Memory.Allocate, Abort.Panic]:
            digits: darray[u8] = CanonicalJson::shortest(PyFloat_AsDouble(value))
            raise ValueTextError.Infinite if digits.count == 0
            text.extend(digits[:])

        def add_tuple(value: py::Object, kinds: view[py::Object], level: i32, text: mutable darray[u8]&) -> void error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise ValueTextError.Deep if too_deep(level)
            raise ValueTextError.Raised if Py_EnterRecursiveCall(" while writing a tuple") != 0
            defer block:
                Py_LeaveRecursiveCall()
            text.extend("{\"$tuple\":["[:])
            for at in 0..<PyTuple_Size(value) |text|:
                text.push(44) if at > 0
                try add_within((get PyTuple_GetItem(value, at) else raise ValueTextError.Raised), kinds, level + 1, text)
            text.extend("]}"[:])

        # Adds a value that lies in `level` tuples.
        def add_within(value: py::Object, kinds: view[py::Object], level: i32, text: mutable darray[u8]&) -> void error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kind: i64 = try kind_of(value, kinds)
            if kind == Kind.Text.i64():
                try add_text(value, text)
            elif kind == Kind.Whole.i64():
                try add_whole(value, text)
            elif kind == Kind.Real.i64():
                try add_real(value, text)
            elif kind == Kind.Tuple.i64():
                try add_tuple(value, kinds, level, text)
            else:
                text.extend("null"[:] if kind == Kind.Nothing.i64() else "true"[:] if Py_IsTrue(value) != 0 else "false"[:])

    public:
        # How many types `kinds` names, and the place of that of tuples.
        const Kinds: usize = 6
        const TupleKind: usize = 5

        # Whether a tuple lies in so many others that a reader in Python, which takes two calls for each, could not take it in.
        def too_deep(level: i32) -> bool:
            level >= Py_GetRecursionLimit() / 2

        # Refuses a value that is no tuple and that JSON cannot write.
        def check(value: py::Object, kinds: view[py::Object]) -> void error[ValueTextError] can[Abort.Panic, Unsafe.PointerCast]:
            kind: i64 = try kind_of(value, kinds[0:Kinds])
            raise ValueTextError.Unsupported if kind == Kind.Tuple.i64()
            if kind == Kind.Text.i64():
                _ = try bytes_of(value)
            raise ValueTextError.Infinite if kind == Kind.Real.i64() and PyFloat_AsDouble(value) - PyFloat_AsDouble(value) != 0.0

        def add_text(value: py::Object, text: mutable darray[u8]&) -> void error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            text.push(34)
            for byte in try bytes_of(value) |text|:
                if byte < 32 or byte == 34 or byte == 92:
                    escape(byte, text)
                else:
                    text.push(byte)
            text.push(34)

        # Adds a value. `kinds` has the types of strings, integers, floating-point numbers, truth values, nothing and tuples.
        def add(value: py::Object, kinds: view[py::Object], text: mutable darray[u8]&) -> void error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            try add_within(value, kinds, 0, text)
