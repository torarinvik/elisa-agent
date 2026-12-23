"""Probes as a Python caller has them: tuples that begin with the name of their kind."""
include "./moving.elisa.inc"
include "../credit/calls.elisa.inc"

extern Py_EnterRecursiveCall(place: cstr) -> i32
extern Py_LeaveRecursiveCall() -> void
extern PyErr_SetObject(kind: py::Object, value: py::Object) -> void
extern PyBool_FromLong(value: i64) -> py::Object?
extern PyObject_RichCompareBool(first: py::Object, second: py::Object, operation: i32) -> i32

# What the tuple of a caller holds who names slots and probes.
const enum ProbesHeld of i64:
    # The names of the kinds of probes in the order of `Probes`: a tuple.
    Kinds = 0
    # The numbers of the slots, a dictionary, and the slots by these, a list.
    Numbers = 1
    Slots = 2
    # What is raised for each reason not to compose probes (`ProbeError`), but that the caller stopped: a tuple of pairs of a
    # kind of error and a text.
    Refusals = 3
    # A list for what is answered.
    Answer = 4

module PythonProbes:
    private:
        # The place of a kind by its name, or less than 0.
        def kind_place(kinds: py::Object, name: py::Object) -> i64 error[NumberingError]:
            for place in 0..<PyTuple_Size(kinds).i64():
                return place if (try PythonValues::item(kinds, place.isize())) == name
            for place in 0..<PyTuple_Size(kinds).i64():
                alike: i32 = PyObject_RichCompareBool((try PythonValues::item(kinds, place.isize())), name, 2)
                raise NumberingError.Raised if alike < 0
                return place if alike != 0
            -1

        def refusal_place(reason: ProbeError) -> isize:
            match reason:
                ProbeError.Malformed: 0
                ProbeError.Unplaced: 1
                ProbeError.Unlike: 2
                _: 3

        # The number that goes with a probe.
        def detail_of(caller: py::Object, kind: i64, probe: py::Object) -> i64 error[NumberingError]:
            return try slot_number(caller, (try PythonValues::item(probe, 1))) if kind == Value
            return Probes::taking(try melding(probe)) if kind == Meld
            return try PythonValues::whole(try PythonValues::item(probe, 1)) if kind == Turn
            0

        # Whether a probe of a kind may have so many items.
        def fits(kind: i64, size: i64) -> bool:
            size >= first_part(kind) and (part_count(kind) < 0 or size == first_part(kind) + part_count(kind))

        # How many parts a probe of a kind has, or less than 0 where it may have any number.
        def part_count(kind: i64) -> i64:
            -1 if kind == Bag else 0 if kind == Value else 1 if kind == Count else 2

        # The word of a probe of a kind.
        def word_of(caller: py::Object, book: mutable ProbeBook&, probe: py::Object, kind: i64) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            detail: i64 = try detail_of(caller, kind, probe)
            for part in first_part(kind)..<PyTuple_Size(probe).i64() |book, word: darray[i64] = [kind, detail]| -> word:
                word.push(try probe_number(caller, book, (try PythonValues::item(probe, part.isize()))))

        def spelled(caller: py::Object, book: mutable ProbeBook&, probe: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            word: darray[i64] = |book|
                kind: i64 = try kind_of(caller, probe)
                try word_of(caller, book, probe, kind)
            WordTables::intern(&book.words, word[:])

        def name_of(caller: py::Object, kind: i64) -> py::Object error[NumberingError]:
            name: py::Object = try PythonValues::item((try held(caller, ProbesHeld.Kinds)), kind.isize())
            Py_IncRef(name)
            name

        def put(tuple: py::Object, place: i64, value: py::Object) -> void error[NumberingError]:
            raise NumberingError.Raised if PyTuple_SetItem(tuple, place.isize(), value) != 0

        # What a meld takes, as a tuple of truth values.
        def ways(detail: i64) -> py::Object error[NumberingError]:
            how: py::Object = get PyTuple_New(3) else raise NumberingError.Raised
            for place in 0..<3:
                try put(how, place, (get PyBool_FromLong((detail >> place) & 1) else raise NumberingError.Raised))
            how

        # What a list has at a place, which then has one holder more.
        def shared(values: py::Object, place: i64) -> py::Object error[NumberingError]:
            value: py::Object = try PythonCalls::listed(values, place)
            Py_IncRef(value)
            value

        # The slot of a value, what a meld takes, or the places of a ring.
        def detail_shown(caller: py::Object, kind: i64, detail: i64) -> py::Object error[NumberingError]:
            return try shared((try held(caller, ProbesHeld.Slots)), detail) if kind == Value
            return try ways(detail) if kind == Meld
            get PyLong_FromLongLong(detail) else raise NumberingError.Raised

        # The tuple of a probe, where `made` has those of the probes before it.
        def tuple_of(caller: py::Object, book: ProbeBook&, made: py::Object, probe: i64) -> py::Object error[NumberingError] can[Abort.Panic]:
            word: view[i64] = WordTables::entry(&book.words, probe)
            tuple: py::Object = get PyTuple_New((first_part(word[0]) + word.len.i64() - 2).isize()) else raise NumberingError.Raised
            try put(tuple, 0, (try name_of(caller, word[0])))
            if first_part(word[0]) == 2:
                try put(tuple, 1, (try detail_shown(caller, word[0], word[1])))
            for at, part in word[2:].enumerate():
                try put(tuple, first_part(word[0]) + at.i64(), (try shared(made, part)))
            tuple

        # A list of the tuples of some probes and all that they are made of, by their numbers, with None for the others.
        def tuples(caller: py::Object, book: ProbeBook&, probes: view[i64], nothing: py::Object) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            made: py::Object = get PyList_New(0) else raise NumberingError.Raised
            for probe, wanted in Probes::needed(book, probes).enumerate():
                Py_IncRef(nothing) if not wanted
                try PythonCalls::append_new(made, ((try tuple_of(caller, book, made, probe.i64())) if wanted else nothing))
            made

    public:
        const Value: i64 = 0
        const Meld: i64 = 4
        const Turn: i64 = 5
        const Count: i64 = 7
        const Bag: i64 = 8

        def held(caller: py::Object, what: ProbesHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, what.i64().isize())

        # Where the parts of a probe of a kind begin.
        def first_part(kind: i64) -> i64:
            2 if kind == Meld or kind == Turn or kind == Value else 1

        # The place of the kind of a probe, which has as many parts as this kind does.
        def kind_of(caller: py::Object, probe: py::Object) -> i64 error[NumberingError]:
            kind: i64 = try kind_place((try held(caller, ProbesHeld.Kinds)), (try PythonValues::item(probe, 0)))
            if kind < 0 or not fits(kind, PyTuple_Size(probe).i64()):
                try refuse(caller, ProbeError.Malformed)
            kind

        # What a meld takes, by a tuple of three truth values.
        def melding(probe: py::Object) -> Melding error[NumberingError]:
            how: py::Object = try PythonValues::item(probe, 1)
            second_alone: bool = try PythonCalls::truth(try PythonValues::item(how, 0))
            first_alone: bool = try PythonCalls::truth(try PythonValues::item(how, 1))
            Melding{second_alone: second_alone, first_alone: first_alone, both: (try PythonCalls::truth(try PythonValues::item(how, 2)))}

        # Has Python raise what the caller has for a reason, or what it raises already where the caller stopped.
        def refuse(caller: py::Object, reason: ProbeError) -> void error[NumberingError]:
            if reason != ProbeError.Stopped:
                refusal: py::Object = try PythonValues::item((try held(caller, ProbesHeld.Refusals)), refusal_place(reason))
                PyErr_SetObject((try PythonValues::item(refusal, 0)), (try PythonValues::item(refusal, 1)))
            raise NumberingError.Raised

        def slot_number(caller: py::Object, slot: py::Object) -> i64 error[NumberingError]:
            numbers: py::Object = try held(caller, ProbesHeld.Numbers)
            try PythonCalls::numbered(slot, numbers, (try held(caller, ProbesHeld.Slots)))

        # The number of a probe given as a tuple.
        def probe_number(caller: py::Object, book: mutable ProbeBook&, probe: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            raise NumberingError.Raised if Py_EnterRecursiveCall(" while reading a probe") != 0
            defer block:
                Py_LeaveRecursiveCall()
            try spelled(caller, book, probe)

        # The numbers of a tuple of probes.
        def numbers(caller: py::Object, book: mutable ProbeBook&, probes: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyTuple_Size(probes) |book, found: darray[i64] = []| -> found:
                found.push(try probe_number(caller, book, (try PythonValues::item(probes, at))))

        # Adds the probes of a tuple to a book that is kept.
        def add(book: mutable ProbeBook&, probes: py::Object, caller: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            try numbers(caller, book, probes)

        # The numbers of the slots of a sequence.
        def slot_numbers(caller: py::Object, slots: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            held_slots: py::Object = get PySequence_Tuple(slots) else raise NumberingError.Raised
            defer block:
                Py_DecRef(held_slots)
            for at in 0..<PyTuple_Size(held_slots) |found: darray[i64] = []| -> found:
                found.push(try slot_number(caller, (try PythonValues::item(held_slots, at))))

        # Answers the caller with a tuple of the tuples of some probes.
        def answer(caller: py::Object, book: ProbeBook&, probes: view[i64], nothing: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            made: py::Object = try tuples(caller, book, probes, nothing)
            defer block:
                Py_DecRef(made)
            all_probes: py::Object = get PyTuple_New(probes.len.isize()) else raise NumberingError.Raised
            for at, probe in probes.enumerate():
                try put(all_probes, at.i64(), (try shared(made, probe)))
            try PythonCalls::append_new((try held(caller, ProbesHeld.Answer)), all_probes)
