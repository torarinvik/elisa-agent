"""
Numbers that a Python caller gives: in an object that lends its memory (the buffer protocol), in one that shows itself as such an
object through `__array__`, or in sequences of numbers and of sequences.

What lends contiguous memory of the wanted kind is given back as a view of that memory. All else is read into memory of its own.
"""
include "../credit/calls.elisa.inc"

# CPython's stable `Py_buffer` (Python 3.11 and later).
struct LentBuffer:
    data: uintptr
    owner: uintptr
    length: isize
    item_size: isize
    readonly: i32
    dimensions: i32
    format: uintptr
    shape: uintptr
    strides: uintptr
    suboffsets: uintptr
    internal: uintptr

extern nextafter(value: f64, toward: f64) -> f64
extern PyObject_Type(value: py::Object) -> py::Object?
extern PyObject_CheckBuffer(value: py::Object) -> i32
extern PyObject_GetBuffer(value: py::Object, buffer: mutable LentBuffer&, flags: i32) -> i32
extern PyBuffer_Release(buffer: mutable LentBuffer&) -> void
extern PyMemoryView_GetContiguous(value: py::Object, access: i32, order: i8) -> py::Object?
extern PyMemoryView_FromBuffer(buffer: LentBuffer&) -> py::Object?
extern PyByteArray_FromStringAndSize(bytes: uintptr, size: isize) -> py::Object?
extern PyObject_CallNoArgs(function: py::Object) -> py::Object?
extern PyObject_HasAttrString(value: py::Object, name: cstr) -> i32
extern PyObject_RichCompareBool(first: py::Object, second: py::Object, operation: i32) -> i32
extern PySequence_Check(value: py::Object) -> i32
extern PyNumber_Index(value: py::Object) -> py::Object?
extern PyIndex_Check(value: py::Object) -> i32
extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?
extern PyErr_Clear() -> void
extern Py_EnterRecursiveCall(where: cstr) -> i32
extern Py_LeaveRecursiveCall() -> void

error GivenNumbersError:
    # The rows are not equally long, or numbers stand beside rows.
    Ragged
    # Something is no real number, or no whole one where these are asked for.
    Unreal

# What a caller wants of numbers.
const enum WantedNumbers of i64:
    # Binary64.
    Real = 0
    # Whole numbers of 64 bits. A truth value is none.
    Whole = 1
    # Binary32, binary64 or whole numbers of 64 bits with or without a sign, as they are given, and binary64 or whole for all else.
    # Whole numbers beyond 64 bits are refused, not rounded.
    Given = 2
    # Truth values, each a byte.
    Truth = 3

# Where a number goes that binary64 doesn't hold.
const enum RoundedTo of i64:
    Below = -1
    Nearest = 0
    Above = 1

# What is wanted, and Python's types of numbers, truth values, texts and bytes, whose values are the commonest and are told by their type alone.
struct NumbersAsked:
    wanted: WantedNumbers
    toward: RoundedTo
    real: py::Object
    integer: py::Object
    truth: py::Object
    text: py::Object
    bytes: py::Object

# Numbers in the order of their rows. All stand in `wholes` as long as each is whole, and then in `reals`.
struct NumbersRead:
    reals: mutable darray[f64]
    wholes: mutable darray[i64]
    shape: mutable darray[i64]
    whole: mutable bool
    # Whether the depth of the rows is known.
    settled: mutable bool

# What the bytes are that a caller gets.
const enum GivenAs of i64:
    Real = 0
    Whole = 1
    Truth = 2

# What single numbers in lent memory are.
const enum LentKind of u8:
    # Of none of the other kinds, so that they are asked for one by one.
    Other
    Narrow
    Real
    Signed
    Unsigned
    Truth

module LentMemory:
    private:
        const FullRead: i32 = 0x11c
        const ReadAccess: i32 = 0x100
        const RowOrder: i8 = 67
        # The letters b, h, i, l and q, and B, H, I, L and Q.
        const SignedLetters: u8[5] = [98, 104, 105, 108, 113]
        const UnsignedLetters: u8[5] = [66, 72, 73, 76, 81]

        # The letter of a format of one, in the order of bytes of this machine, and 0 for another. Complex numbers have two letters.
        def letter_of(buffer: LentBuffer&) -> u8 error[GivenNumbersError] can[Unsafe.PointerCast]:
            return 66 if buffer.format == 0
            letters: view[u8] =
                text: view[u8] = DynArrayView{data: buffer.format.cast[u8&], len: 3} can Unsafe.PointerCast
                text[1:3] if text[0] == 60 or text[0] == 61 or text[0] == 64 else text[0:2]
            raise GivenNumbersError.Unreal if letters[0] == 90
            0 if letters[0] == 0 or letters[1] != 0 else letters[0]

    public:
        # A view of a value's memory with the numbers of its rows side by side, copied where they are not, which is the caller's to
        # let go; or null where a value lends none. Memory that its owner has no format for holds no numbers.
        def of(value: py::Object) -> py::Object? error[GivenNumbersError]:
            return null if PyObject_CheckBuffer(value) == 0
            view: py::Object? = PyMemoryView_GetContiguous(value, ReadAccess, RowOrder)
            if view is null:
                PyErr_Clear()
                raise GivenNumbersError.Unreal
            view

        def borrow(view: py::Object) -> LentBuffer error[NumberingError]:
            buffer: mutable LentBuffer = zeroed
            raise NumberingError.Raised if PyObject_GetBuffer(view, &buffer, FullRead) != 0
            buffer

        def numbers[T](buffer: LentBuffer&) -> view[T] can[Unsafe.PointerCast]:
            return [] if buffer.length <= 0 or buffer.data == 0
            DynArrayView{data: buffer.data.cast[T&], len: (buffer.length / buffer.item_size).usize()} can Unsafe.PointerCast

        def dimensions(buffer: LentBuffer&) -> view[isize] can[Unsafe.PointerCast]:
            return [] if buffer.dimensions <= 0 or buffer.shape == 0
            DynArrayView{data: buffer.shape.cast[isize&], len: buffer.dimensions.usize()} can Unsafe.PointerCast

        # By the format's letter.
        def kind(buffer: LentBuffer&) -> LentKind error[GivenNumbersError] can[Unsafe.PointerCast]:
            letter: u8 = try letter_of(buffer)
            return LentKind.Real if letter == 100
            return LentKind.Narrow if letter == 102
            return LentKind.Truth if letter == 63
            return LentKind.Signed if any known in SignedLetters where known == letter
            LentKind.Unsigned if (any known in UnsignedLetters where known == letter) else LentKind.Other

module GivenNumbers:
    private:
        const Below: i32 = 0
        const Above: i32 = 4

        # Settles that numbers begin at a depth, below rows of the lengths known so far.
        def settle(read: mutable NumbersRead&, depth: usize) -> void error[GivenNumbersError]:
            raise GivenNumbersError.Ragged if read.shape.count != depth
            read.settled <- true

        # Takes a row of a length at a depth.
        def enter(read: mutable NumbersRead&, depth: usize, length: i64) -> void error[GivenNumbersError] can[Memory.Allocate, Abort.Panic]:
            if depth < read.shape.count:
                raise GivenNumbersError.Ragged if read.shape[depth] != length
                return
            raise GivenNumbersError.Ragged if read.settled
            read.shape.push(length)

        def add_reals[T](read: mutable NumbersRead&, values: view[T]) -> void can[Memory.Allocate, Abort.Panic]:
            if read.whole:
                read.reals.extend([value.f64() for value in read.wholes])
                read.whole <- false
            read.reals.extend([value.f64() for value in values])

        def add_wholes[T](read: mutable NumbersRead&, values: view[T]) -> void can[Memory.Allocate, Abort.Panic]:
            if read.whole:
                read.wholes.extend([value.i64() for value in values])
            else:
                add_reals(read, values)

        def add_sized[S, U](read: mutable NumbersRead&, buffer: LentBuffer&, signed: bool) -> void can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if signed:
                add_wholes(read, LentMemory::numbers[S](buffer))
            else:
                add_wholes(read, LentMemory::numbers[U](buffer))

        def add_numbers(read: mutable NumbersRead&, buffer: LentBuffer&, kind: LentKind) -> void can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if kind == LentKind.Real:
                add_reals(read, LentMemory::numbers[f64](buffer))
            elif kind == LentKind.Narrow:
                add_reals(read, LentMemory::numbers[f32](buffer))
            elif buffer.item_size == 1:
                add_sized[i8, u8](read, buffer, kind == LentKind.Signed)
            elif buffer.item_size == 2:
                add_sized[i16, u16](read, buffer, kind == LentKind.Signed)
            elif buffer.item_size == 4:
                add_sized[i32, u32](read, buffer, kind == LentKind.Signed)
            else:
                add_sized[i64, u64](read, buffer, kind == LentKind.Signed)

        # Whether numbers are read from memory as they are asked for. Binary64 may not hold a whole number of 64 bits, nor one of
        # these with a sign what has none: such numbers are asked for one by one. Of none at all only the lengths of the rows are read.
        def readable(read: NumbersRead&, buffer: LentBuffer&, kind: LentKind, asked: NumbersAsked) -> bool error[GivenNumbersError]:
            return buffer.length == 0 if kind == LentKind.Other
            raise GivenNumbersError.Unreal if asked.wanted == WantedNumbers.Truth and kind != LentKind.Truth and buffer.length > 0
            raise GivenNumbersError.Unreal if asked.wanted == WantedNumbers.Whole and kind == LentKind.Truth and buffer.length > 0
            if kind == LentKind.Real or kind == LentKind.Narrow:
                raise GivenNumbersError.Unreal if asked.wanted == WantedNumbers.Whole and buffer.length > 0
                return true
            buffer.item_size < 8 or (asked.toward == RoundedTo.Nearest and not (kind == LentKind.Unsigned and read.whole))

        # Adds the numbers of lent memory. Whether they were of a kind that is read here.
        def add_lent(read: mutable NumbersRead&, buffer: LentBuffer&, kind: LentKind, depth: usize, asked: NumbersAsked) -> bool error[GivenNumbersError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return false if not (try readable(read, buffer, kind, asked))
            _ = |read|
                lengths: view[isize] = LentMemory::dimensions(buffer)
                for place, length in lengths.enumerate():
                    try enter(read, depth + place, length.i64())
                try settle(read, depth + lengths.len)
            add_numbers(read, buffer, kind)
            true

        def add_shown(read: mutable NumbersRead&, value: py::Object, depth: usize, asked: NumbersAsked) -> bool error[NumberingError, GivenNumbersError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            view: py::Object = get (try LentMemory::of(value)) else return false
            defer block:
                Py_DecRef(view)
            buffer: mutable LentBuffer = try LentMemory::borrow(view)
            defer block:
                PyBuffer_Release(&buffer)
            try add_lent(read, &buffer, (try LentMemory::kind(&buffer)), depth, asked)

        # Whether the nearest number lies on the other side of what is given than the one asked for.
        def passed_over(value: py::Object, near: f64, toward: RoundedTo) -> bool error[NumberingError]:
            return false if toward == RoundedTo.Nearest
            number: py::Object = get PyFloat_FromDouble(near) else raise NumberingError.Raised
            defer block:
                Py_DecRef(number)
            beyond: i32 = PyObject_RichCompareBool(value, number, Below if toward == RoundedTo.Below else Above)
            raise NumberingError.Raised if beyond < 0
            beyond > 0

        # The nearest number, or the next one below or above where that lies on the other side of what is given.
        def rounded(value: py::Object, toward: RoundedTo) -> f64 error[NumberingError]:
            near: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if near == -1.0 and PyErr_Occurred() != null
            return near if not (try passed_over(value, near, toward))
            nextafter(near, -1.0 / 0.0 if toward == RoundedTo.Below else 1.0 / 0.0)

        def add_real(read: mutable NumbersRead&, value: py::Object, depth: usize, asked: NumbersAsked) -> void error[NumberingError, GivenNumbersError] can[Memory.Allocate, Abort.Panic]:
            raise GivenNumbersError.Unreal if asked.wanted == WantedNumbers.Whole or asked.wanted == WantedNumbers.Truth
            try settle(read, depth)
            number: f64[1] = [try rounded(value, asked.toward)]
            add_reals(read, number[:])

        # Adds a whole number, which a truth value is too where numbers of any kind are asked for, and nothing else is one where these are.
        def add_whole(read: mutable NumbersRead&, value: py::Object, depth: usize, asked: NumbersAsked) -> void error[NumberingError, GivenNumbersError] can[Memory.Allocate, Abort.Panic]:
            index: py::Object = get PyNumber_Index(value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(index)
            return try add_real(read, index, depth, asked) if asked.wanted == WantedNumbers.Real
            number: i64[1] = [try PythonValues::whole(index)]
            try settle(read, depth)
            add_wholes(read, number[:])

        def add_items(read: mutable NumbersRead&, value: py::Object, depth: usize, asked: NumbersAsked) -> void error[NumberingError, GivenNumbersError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            items: py::Object = get PySequence_Tuple(value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(items)
            count: isize = PyTuple_Size(items)
            try enter(read, depth, count.i64())
            if count == 0:
                try settle(read, depth + 1)
            raise NumberingError.Raised if Py_EnterRecursiveCall(" while numbers are read") != 0
            defer block:
                Py_LeaveRecursiveCall()
            for place in 0..<count:
                try add(read, (try PythonValues::item(items, place)), depth + 1, asked)

        def is_row(value: py::Object) -> bool:
            return false if PySequence_Check(value) == 0
            return true if PyObject_Size(value) >= 0
            PyErr_Clear()
            false

        # Adds a value of Python's own types of numbers. Whether it was one.
        def add_plain(read: mutable NumbersRead&, value: py::Object, depth: usize, asked: NumbersAsked) -> bool error[NumberingError, GivenNumbersError] can[Memory.Allocate, Abort.Panic]:
            kind: py::Object = get PyObject_Type(value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(kind)
            raise GivenNumbersError.Unreal if kind == asked.text or kind == asked.bytes
            if kind == asked.real:
                try add_real(read, value, depth, asked)
            elif kind == asked.integer or kind == asked.truth:
                raise GivenNumbersError.Unreal if asked.wanted == WantedNumbers.Truth and kind == asked.integer
                raise GivenNumbersError.Unreal if asked.wanted == WantedNumbers.Whole and kind == asked.truth
                try add_whole(read, value, depth, asked)
            kind == asked.real or kind == asked.integer or kind == asked.truth

        def add(read: mutable NumbersRead&, value: py::Object, depth: usize, asked: NumbersAsked) -> void error[NumberingError, GivenNumbersError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            return if try add_plain(read, value, depth, asked)
            shown: py::Object = as_shown(value)
            defer block:
                Py_DecRef(shown)
            return if try add_shown(read, shown, depth, asked)
            if is_row(shown):
                try add_items(read, shown, depth, asked)
            elif PyIndex_Check(shown) != 0 and asked.wanted != WantedNumbers.Truth:
                try add_whole(read, shown, depth, asked)
            else:
                try add_real(read, shown, depth, asked)

        # What a method of a value's answers, or null where it has none or this refuses. The error of either is left standing.
        def answered(value: py::Object, name: cstr) -> py::Object?:
            method: py::Object = get PyObject_GetAttrString(value, name) else return null
            defer block:
                Py_DecRef(method)
            PyObject_CallNoArgs(method)

        # What a value that lends no memory shows of itself: an array, or a list where it refuses that. Otherwise the value itself. The
        # caller lets it go.
        def as_shown(value: py::Object) -> py::Object:
            if PyObject_CheckBuffer(value) == 0 and PyObject_HasAttrString(value, "__array__") != 0:
                if answered(value, "__array__") is array:
                    return array if PyObject_CheckBuffer(array) != 0
                    Py_DecRef(array)
                PyErr_Clear()
                if answered(value, "tolist") is listed:
                    return listed
                PyErr_Clear()
            Py_IncRef(value)
            value

        # Whether lent memory is given on as it is.
        def fits(buffer: LentBuffer&, asked: NumbersAsked) -> bool error[GivenNumbersError] can[Unsafe.PointerCast]:
            kind: LentKind = try LentMemory::kind(buffer)
            long: bool = buffer.item_size == 8
            return kind == LentKind.Truth if asked.wanted == WantedNumbers.Truth
            return kind == LentKind.Real if asked.wanted == WantedNumbers.Real
            return kind == LentKind.Signed and long if asked.wanted == WantedNumbers.Whole
            kind == LentKind.Real or kind == LentKind.Narrow or (long and (kind == LentKind.Signed or kind == LentKind.Unsigned))

        # Gives the caller a view of a value's own memory. Whether there is one that fits.
        def give_lent(value: py::Object, asked: NumbersAsked, found: py::Object) -> bool error[NumberingError, GivenNumbersError] can[Unsafe.PointerCast]:
            view: py::Object = get (try LentMemory::of(value)) else return false
            defer block:
                Py_DecRef(view)
            buffer: mutable LentBuffer = try LentMemory::borrow(view)
            defer block:
                PyBuffer_Release(&buffer)
            return false if not (try fits(&buffer, asked))
            raise NumberingError.Raised if PyList_Append(found, view) != 0
            true

        # Adds the bytes of some values to what the caller gets.
        def give[T](values: view[T], size: usize, found: py::Object) -> void error[NumberingError] can[Abort.Panic, Unsafe.PointerCast]:
            address: uintptr = 0 if values.len == 0 else (&values[0]).cast[uintptr]
            try PythonCalls::append_new(found, (get PyByteArray_FromStringAndSize(address, (values.len * size).isize()) else raise NumberingError.Raised))

        # Adds the bytes of the numbers read, and says as what.
        def give_numbers(read: NumbersRead&, wanted: WantedNumbers, found: py::Object) -> GivenAs error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            if wanted == WantedNumbers.Truth:
                _ =
                    truths: darray[u8] = [whole.u8() for whole in read.wholes]
                    try give(truths[:], 1, found)
                return GivenAs.Truth
            if read.whole and (read.wholes.count > 0 or wanted == WantedNumbers.Whole):
                try give(read.wholes[:], 8, found)
                return GivenAs.Whole
            try give(read.reals[:], 8, found)
            GivenAs.Real

        def greatest_of(row: py::Object, asked: NumbersAsked) -> i64 error[NumberingError, GivenNumbersError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            read: mutable NumbersRead = NumbersRead{reals: [], wholes: [], shape: [], whole: true, settled: false}
            _ = |read|
                try add(&read, row, 0, asked)
            raise GivenNumbersError.Ragged if read.shape.count != 1 or read.shape[0] == 0
            first_greatest(read.wholes[:]) if read.whole else first_greatest(read.reals[:])

        def first_greatest[T](numbers: view[T]) -> i64 can[Abort.Panic]:
            for place, number in numbers.enumerate() |best: i64 = 0| -> best:
                return place.i64() if number != number
                best <- place.i64() if number > numbers[best] else best

    public:
        # Gives the caller, in a list, a view of the memory that holds the numbers as they are wanted; or bytes that hold them, what
        # they are (`GivenAs`), and the lengths of the rows from the outermost in.
        def read(value: py::Object, asked: NumbersAsked, found: py::Object) -> void error[NumberingError, GivenNumbersError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            shown: py::Object = as_shown(value)
            defer block:
                Py_DecRef(shown)
            return if try give_lent(shown, asked, found)
            read: mutable NumbersRead = NumbersRead{reals: [], wholes: [], shape: [], whole: asked.wanted != WantedNumbers.Real, settled: false}
            _ = |read|
                try add(&read, shown, 0, asked)
            try PythonCalls::append_new(found, (try PythonCalls::integer((try give_numbers(&read, asked.wanted, found)).i64())))
            for length in read.shape:
                try PythonCalls::append_new(found, (try PythonCalls::integer(length)))

        # Where the greatest number of each row stands, the first of equal ones, and of a row with something that is no number the
        # first such place. Each row is read by itself, so that none is rounded for another's sake.
        def greatest(rows: py::Object, asked: NumbersAsked) -> darray[i64] error[NumberingError, GivenNumbersError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            items: py::Object = get PySequence_Tuple(rows) else raise NumberingError.Raised
            defer block:
                Py_DecRef(items)
            [try greatest_of((try PythonValues::item(items, place)), asked) for place in 0..<PyTuple_Size(items)]

def numbers_asked(wanted: i64, toward: i64, kinds: py::Object) -> NumbersAsked error[NumberingError, GivenNumbersError]:
    NumbersAsked{
        wanted: (get WantedNumbers.from_value(wanted) else raise GivenNumbersError.Unreal),
        toward: (get RoundedTo.from_value(toward) else raise GivenNumbersError.Unreal),
        real: (try PythonValues::item(kinds, 0)),
        integer: (try PythonValues::item(kinds, 1)),
        truth: (try PythonValues::item(kinds, 2)),
        text: (try PythonValues::item(kinds, 3)),
        bytes: (try PythonValues::item(kinds, 4))}

# `numbers` as they are `wanted` (`WantedNumbers`), rounded `toward` one side (`RoundedTo`), where `kinds` has Python's own types
# of real numbers, whole numbers, truth values, texts and bytes.
def read_numbers(numbers: py::Object, wanted: i64, toward: i64, kinds: py::Object, found: py::Object) -> void error[NumberingError, GivenNumbersError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
    try GivenNumbers::read(numbers, (try numbers_asked(wanted, toward, kinds)), found)

# Gives a view of no numbers in rows of some lengths, one of them 0. Its numbers are of the kind that `like`, a buffer of Python's own
# `array`, lends: their names are the interpreter's, so that the view needs no memory of its own.
def empty_rows(like: py::Object, lengths: view[i64], found: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
    requires lengths.len > 0 and any length in lengths where length == 0
    lent: mutable LentBuffer = try LentMemory::borrow(like)
    defer block:
        PyBuffer_Release(&lent)
    shape: darray[isize] = [length.isize() for length in lengths]
    empty: LentBuffer = LentBuffer{
        data: lent.format, owner: 0, length: 0, item_size: lent.item_size, readonly: 0, dimensions: lengths.len.i32(), format: lent.format,
        shape: (&shape[0]).cast[uintptr], strides: (&shape[0]).cast[uintptr], suboffsets: 0, internal: 0}
    try PythonCalls::append_new(found, (get PyMemoryView_FromBuffer(&empty) else raise NumberingError.Raised))

def greatest_places(rows: py::Object, kinds: py::Object) -> darray[i64] error[NumberingError, GivenNumbersError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
    try GivenNumbers::greatest(rows, (try numbers_asked(WantedNumbers.Given.i64(), RoundedTo.Nearest.i64(), kinds)))
