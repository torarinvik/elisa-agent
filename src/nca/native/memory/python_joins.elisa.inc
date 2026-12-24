"""Teaching for a new expert on a library of blocks by a function of a Python caller, which keeps the blocks."""
include "../credit/python_refusals.elisa.inc"
include "../public/memory/joining_blocks.elisa"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyBool_FromLong(value: i64) -> py::Object?
extern PyUnicode_DecodeUTF8(bytes: cstr, count: isize, errors: uintptr) -> py::Object?

# The reading of a new expert: the blocks it reads, and the number of the teaching that made its own.
struct KeptTeaching:
    names: ShelfNames
    teaching: i64

module PythonJoins:
    private:
        # The function that teaches, and a list that keeps what each teaching made.
        struct Lessons:
            teach: py::Object
            made: py::Object

        def text(name: sview) -> py::Object error[NumberingError] can[Unsafe.PointerCast]:
            get PyUnicode_DecodeUTF8(name[:].data.cast[cstr], name.len.isize(), 0) else raise NumberingError.Raised

        def named(reads: view[sview]) -> py::Object error[NumberingError] can[Unsafe.PointerCast]:
            names: py::Object = get PyTuple_New(reads.len.isize()) else raise NumberingError.Raised
            for place, name in reads.enumerate():
                raise NumberingError.Raised if PyTuple_SetItem(names, place.isize(), try text(name)) != 0
            names

        # The loss of a teaching, the second of what the function answers.
        def taught(lessons: Lessons, reads: view[sview], fresh: bool) -> f64 error[NumberingError] can[Unsafe.PointerCast]:
            names: py::Object = try named(reads)
            defer block:
                Py_DecRef(names)
            asked: py::Object = get PyBool_FromLong(1 if fresh else 0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(asked)
            answer: py::Object = try PythonCalls::called(lessons.teach, names, asked)
            defer block:
                Py_DecRef(answer)
            try PythonCalls::append_new(lessons.made, get PySequence_Tuple(answer) else raise NumberingError.Raised)
            loss: f64 = PyFloat_AsDouble(try PythonValues::item(try PythonCalls::listed(lessons.made, PyList_Size(lessons.made).i64() - 1), 1))
            raise NumberingError.Raised if PyErr_Occurred() != null
            loss

        handler static CalledTeaching(lessons: Lessons) for BlockTeaching:
            def teach(teaching: i64, reads: view[sview], fresh: bool) -> TaughtReading?:
                catch taught(lessons, reads, fresh) can Unsafe.PointerCast:
                    loss: TaughtReading{block: [], loss: loss}
                    error _: null

        def best(lessons: Lessons, offered: view[darray[u8]], most: usize) -> KeptReading error[JoiningError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            can BlockTeaching with CalledTeaching(lessons):
                return try JoinedExperts::best(offered, most)

        def end_to_end(names: view[darray[u8]]) -> ShelfNames can[Memory.Allocate, Abort.Panic]:
            for name in names |texts: mutable darray[u8] = [], ends: mutable darray[i64] = []| -> ShelfNames{texts: texts, ends: ends}:
                texts.extend(name[:])
                ends.push(texts.count.i64())

    public:
        # Has a function teach a new expert as `JoinedExperts::best` says. `made` is a list that gets what the function
        # answers to each teaching. `refusal` is raised where a loss is no number.
        def kept(offered: view[darray[u8]], most: usize, teach: py::Object, made: py::Object, refusal: py::Object) -> KeptTeaching error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            catch best(Lessons{teach: teach, made: made}, offered, most):
                found: KeptTeaching{names: end_to_end(found.reads[:]), teaching: found.teaching}
                error reason:
                    if reason == JoiningError.Loss:
                        try PythonRefusals::refuse(refusal)
                    raise NumberingError.Raised
