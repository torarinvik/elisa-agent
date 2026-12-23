"""Values of a Python caller by the canonical JSON that `python_values.elisa.inc` writes for them (THEORY §36.11)."""
include "./python_values.elisa.inc"

extern PyBool_FromLong(value: i64) -> py::Object?
extern PyFloat_FromDouble(value: f64) -> py::Object?
extern PyLong_FromLongLong(value: i64) -> py::Object?
extern PyLong_FromString(digits: u8&, end: uintptr, base: i32) -> py::Object?
extern PyUnicode_DecodeUTF8(bytes: u8&, size: isize, errors: cstr) -> py::Object?
extern PyTuple_New(size: isize) -> py::Object?
extern PyTuple_SetItem(value: py::Object, index: isize, item: py::Object) -> i32
extern Py_IncRef(value: py::Object) -> void
extern Py_DecRef(value: py::Object) -> void

module ReadValues:
    private:
        # As many digits as any number of 64 bits can have.
        const Digits: usize = 18

        # A number that is not whole.
        def real(document: JsonDocument&, place: usize) -> py::Object error[ValueTextError] can[Memory.Allocate, Abort.Panic]:
            get PyFloat_FromDouble(CanonicalJson::number(document, place)) else raise ValueTextError.Raised

        # A whole number of many digits, which a zero ends for Python.
        def long_whole(spelling: view[u8]) -> py::Object error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerArithmetic]:
            digits: mutable darray[u8] = spelling.clone()
            _ = |digits|
                digits.push(0)
            get PyLong_FromString(&digits[0], 0, 10) else raise ValueTextError.Raised

        def small(spelling: view[u8]) -> i64 can[Abort.Panic]:
            negative: bool = spelling[0] == 45
            size: i64 =
                for byte in spelling[(1 if negative else 0):spelling.len] |size: i64 = 0| -> size:
                    size <- 10 * size + (byte - 48).i64()
            -size if negative else size

        def whole(document: JsonDocument&, place: usize) -> py::Object error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerArithmetic]:
            spelling: view[u8] = document.bytes[document.nodes[place].start:document.nodes[place].end]
            return try long_whole(spelling) if spelling.len > Digits
            get PyLong_FromLongLong(small(spelling)) else raise ValueTextError.Raised

        # The items of a tuple, which a dictionary has under `$tuple` and nothing else.
        def items(document: JsonDocument&, place: usize) -> darray[usize] error[ValueTextError] can[Memory.Allocate, Abort.Panic]:
            under: usize = get CanonicalJson::member(document, place, "$tuple") else raise ValueTextError.Unsupported
            raise ValueTextError.Unsupported if CanonicalJson::held(document, place).count != 2 or document.nodes[under].shape != JsonShape.List
            CanonicalJson::held(document, under)

        def fill(document: JsonDocument&, places: view[usize], nothing: py::Object, made: py::Object) -> void error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerArithmetic]:
            for at, place in places.enumerate():
                raise ValueTextError.Raised if PyTuple_SetItem(made, at.isize(), (try value(document, place, nothing))) != 0

        def tuple_of(document: JsonDocument&, places: view[usize], nothing: py::Object) -> py::Object error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerArithmetic]:
            made: py::Object = get PyTuple_New(places.len.isize()) else raise ValueTextError.Raised
            catch fill(document, places, nothing, made):
                _: made
                error reason:
                    Py_DecRef(made)
                    raise reason

    public:
        # A text, which is the caller's to let go.
        def text(document: JsonDocument&, place: usize) -> py::Object error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerArithmetic]:
            bytes: mutable darray[u8] = CanonicalJson::text(document, place)
            _ = |bytes|
                bytes.push(0)
            get PyUnicode_DecodeUTF8(&bytes[0], bytes.count.isize() - 1, "strict") else raise ValueTextError.Raised

        # The value at a place, which is the caller's to let go. `nothing` is None.
        def value(document: JsonDocument&, place: usize, nothing: py::Object) -> py::Object error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerArithmetic]:
            match document.nodes[place].shape:
                JsonShape.Null:
                    Py_IncRef(nothing)
                    nothing
                JsonShape.Boolean: get PyBool_FromLong(1 if document.bytes[document.nodes[place].start] == 116 else 0) else raise ValueTextError.Raised
                JsonShape.Whole: try whole(document, place)
                JsonShape.Real: try real(document, place)
                JsonShape.Text: try text(document, place)
                JsonShape.List: raise ValueTextError.Unsupported
                JsonShape.Object: try tuple_of(document, (try items(document, place))[:], nothing)
