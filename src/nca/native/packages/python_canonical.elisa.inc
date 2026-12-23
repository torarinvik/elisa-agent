"""
The canonical encoding of what a Python caller builds of dictionaries, lists, tuples and plain values (THEORY §28.1). A tuple
is written as a list. `kinds` has the types that `StoredValues` names; a value of a type derived from one counts as that.
"""
include "./python_stored.elisa.inc"

extern PyObject_IsInstance(value: py::Object, kind: py::Object) -> i32
extern PySequence_Tuple(value: py::Object) -> py::Object?
extern PyDict_Items(value: py::Object) -> py::Object?

error CanonicalObjectError:
    # Python has the error to raise.
    Raised
    # Something is none of these types.
    Unsupported
    # A number is not finite.
    Infinite
    # A field's name is no string.
    Name

module CanonicalObjects:
    public:
        def written(value: py::Object, kinds: view[py::Object]) -> darray[u8] error[CanonicalObjectError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            requires kinds.len == Listed + 1
            text: mutable darray[u8] = []
            _ = |text|
                try add(value, kinds, &text)
            text

    private:
        const Text: usize = 0
        const Whole: usize = 1
        const Real: usize = 2
        const Truth: usize = 3
        const Nothing: usize = 4
        const Dictionary: usize = 6
        const Listed: usize = 7

        # A field's name, and the place of the pair that it is in.
        struct NamedPair:
            name: view[u8]
            place: isize

        # The place of a value's type, or of one that it is derived from.
        def kind_of(value: py::Object, kinds: view[py::Object]) -> usize error[CanonicalObjectError] can[Abort.Panic]:
            own: py::Object = get PyObject_Type(value) else raise CanonicalObjectError.Raised
            defer block:
                Py_DecRef(own)
            for place, kind in kinds.enumerate():
                return place if kind == own
            for place, kind in kinds.enumerate():
                return place if PyObject_IsInstance(value, kind) == 1
            raise CanonicalObjectError.Unsupported

        def add(value: py::Object, kinds: view[py::Object], text: mutable darray[u8]&) -> void error[CanonicalObjectError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            kind: usize = try kind_of(value, kinds)
            if kind <= Real:
                try add_plain(value, kind, text)
            elif kind == Truth:
                text.extend("true"[:] if Py_IsTrue(value) != 0 else "false"[:])
            elif kind == Nothing:
                text.extend("null"[:])
            else:
                try add_nested(value, kinds, kind == Dictionary, text)

        def plain(value: py::Object, kind: usize, text: mutable darray[u8]&) -> void error[ValueTextError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if kind == Text:
                try ValueTexts::add_text(value, text)
            elif kind == Whole:
                try ValueTexts::add_whole(value, text)
            else:
                try ValueTexts::add_real(value, text)

        # Adds a string or a number.
        def add_plain(value: py::Object, kind: usize, text: mutable darray[u8]&) -> void error[CanonicalObjectError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            catch plain(value, kind, text):
                _: pass
                error reason:
                    raise CanonicalObjectError.Infinite if reason == ValueTextError.Infinite
                    raise CanonicalObjectError.Raised

        # What holds others may hold itself, which Python's own limit then ends.
        def add_nested(value: py::Object, kinds: view[py::Object], named: bool, text: mutable darray[u8]&) -> void error[CanonicalObjectError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise CanonicalObjectError.Raised if Py_EnterRecursiveCall(" while writing a value") != 0
            defer block:
                Py_LeaveRecursiveCall()
            if named:
                try add_fields(value, kinds, text)
            else:
                try add_items(value, kinds, text)

        def add_items(value: py::Object, kinds: view[py::Object], text: mutable darray[u8]&) -> void error[CanonicalObjectError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            items: py::Object = get PySequence_Tuple(value) else raise CanonicalObjectError.Raised
            defer block:
                Py_DecRef(items)
            text.push(91)
            for place in 0..<PyTuple_Size(items) |text|:
                text.push(44) if place > 0
                try add((get PyTuple_GetItem(items, place) else raise CanonicalObjectError.Raised), kinds, text)
            text.push(93)

        def add_fields(value: py::Object, kinds: view[py::Object], text: mutable darray[u8]&) -> void error[CanonicalObjectError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            pairs: py::Object = get PyDict_Items(value) else raise CanonicalObjectError.Raised
            defer block:
                Py_DecRef(pairs)
            text.push(123)
            for named in try in_order(pairs, kinds) |text|:
                CanonicalJson::add_key(named.name.sview(), text)
                try add(try part(pairs, named.place, 1), kinds, text)
            text.push(125)

        # The pairs of a dictionary in ascending order of their names.
        def in_order(pairs: py::Object, kinds: view[py::Object]) -> darray[NamedPair] error[CanonicalObjectError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for place in 0..<PyList_Size(pairs) |order: mutable darray[NamedPair] = []| -> sorted(order):
                name: py::Object = try part(pairs, place, 0)
                raise CanonicalObjectError.Name if PyObject_IsInstance(name, kinds[Text]) != 1
                order.push(NamedPair{name: (try ValueTexts::bytes_of(name) else raise CanonicalObjectError.Raised), place: place})

        def sorted(order: mutable darray[NamedPair]) -> darray[NamedPair] can[Abort.Panic]:
            sort[NamedPair](order, earlier)
            order

        def earlier(left: NamedPair, right: NamedPair) -> bool can[Abort.Panic]:
            CanonicalJson::before(left.name, right.name)

        def part(pairs: py::Object, place: isize, column: isize) -> py::Object error[CanonicalObjectError]:
            pair: py::Object = get PyList_GetItem(pairs, place) else raise CanonicalObjectError.Raised
            get PyTuple_GetItem(pair, column) else raise CanonicalObjectError.Raised
