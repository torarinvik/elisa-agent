"""Cuts of slots as tuples of a Python caller's."""
include "../public/relations/slot_cuts.elisa"
include "../credit/calls.elisa.inc"

extern PyList_AsTuple(value: py::Object) -> py::Object?
extern PyList_SetSlice(value: py::Object, low: isize, high: isize, items: uintptr) -> i32

# What the tuple of a caller holds who has slots cut: lists that the kernel fills.
const enum CutsHeld of i64:
    # The tuple of each listed order of each line in hand, or None.
    Kept = 0
    # The tuples of the lines of the cut in hand, and the two parts of this.
    Lines = 1
    Parts = 2
    # The cuts given last, in a list of one place.
    Given = 3

module PythonCuts:
    private:
        # How many cuts are given at once.
        const AtOnce: i64 = 256

        # A tuple of the slots at `count` places of the cut in hand, by the caller's tuple of slots.
        def line(cutting: Cutting&, slots: py::Object, start: i64, count: i64) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(count.isize()) else raise NumberingError.Raised
            for at in 0..<count:
                slot: py::Object = try PythonValues::item(slots, Cuts::slot(cutting, start + at).isize())
                Py_IncRef(slot)
                raise NumberingError.Raised if PyTuple_SetItem(made, at.isize(), slot) != 0
            made

        # The tuple kept at a place of a list, which is made of the slots at `count` places of the cut where there is none.
        def kept_line(cutting: Cutting&, slots: py::Object, kept: py::Object, place: i64, start: i64, count: i64) -> py::Object error[NumberingError] can[Abort.Panic]:
            _ =
                held: py::Object = try PythonCalls::listed(kept, place)
                return held if Py_IsNone(held) == 0
            made: py::Object = try line(cutting, slots, start, count)
            raise NumberingError.Raised if PyList_SetItem(kept, place.isize(), made) != 0
            made

        # Forgets the tuples kept at some places.
        def forget(kept: py::Object, first: i64, end: i64, nothing: py::Object) -> void error[NumberingError]:
            for place in first..<end:
                Py_IncRef(nothing)
                raise NumberingError.Raised if PyList_SetItem(kept, place.isize(), nothing) != 0

        def list_of(held: py::Object, what: CutsHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(held, what.i64().isize())

        # Puts the tuples of the lines from `first` on into the list of those in hand. Cuts that have a line in the same order
        # share its tuple.
        def put_lines(cutting: Cutting&, slots: py::Object, kept: py::Object, lines: py::Object, first: i64) -> void error[NumberingError] can[Abort.Panic]:
            for number in first..<cutting.lines:
                one: py::Object = try kept_line(cutting, slots, kept, number * cutting.listed + cutting.turns[number], number * cutting.long, cutting.long)
                Py_IncRef(one)
                raise NumberingError.Raised if PyList_SetItem(lines, number.isize(), one) != 0

        # Steps to another order of the lines, or says that there is none.
        def reordered(cutting: mutable Cutting&, slots: py::Object, kept: py::Object, lines: py::Object, nothing: py::Object) -> bool error[NumberingError] can[Abort.Panic]:
            return false if not Cuts::reorder(cutting)
            if cutting.listed == 1:
                try forget(kept, cutting.changed, cutting.lines, nothing)
            try put_lines(cutting, slots, kept, lines, cutting.changed)
            true

        # Goes on to other lines, or says that there are none.
        def chosen(cutting: mutable Cutting&, slots: py::Object, held: py::Object, nothing: py::Object) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            return false if not Cuts::choose(cutting)
            _ =
                kept: py::Object = try list_of(held, CutsHeld.Kept)
                try forget(kept, 0, PyList_Size(kept).i64(), nothing)
            _ =
                before: py::Object = try line(cutting, slots, cutting.lines * cutting.long, cutting.long - 1)
                raise NumberingError.Raised if PyList_SetItem((try list_of(held, CutsHeld.Parts)), 1, before) != 0
            try put_lines(cutting, slots, (try list_of(held, CutsHeld.Kept)), (try list_of(held, CutsHeld.Lines)), 0)
            true

        # Puts the cut in hand at a place of a list.
        def put(lines: py::Object, parts: py::Object, cuts: py::Object, place: i64) -> void error[NumberingError]:
            _ =
                all_lines: py::Object = get PyList_AsTuple(lines) else raise NumberingError.Raised
                raise NumberingError.Raised if PyList_SetItem(parts, 0, all_lines) != 0
            cut: py::Object = get PyList_AsTuple(parts) else raise NumberingError.Raised
            raise NumberingError.Raised if PyList_SetItem(cuts, place.isize(), cut) != 0

        # Puts the next cuts into a list with room for them, and takes away the room that is left.
        def fill(cutting: mutable Cutting&, slots: py::Object, nothing: py::Object, held: py::Object, cuts: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            count: i64 = try put_next(cutting, slots, nothing, held, cuts)
            raise NumberingError.Raised if PyList_SetSlice(cuts, count.isize(), AtOnce.isize(), 0) != 0

        def put_next(cutting: mutable Cutting&, slots: py::Object, nothing: py::Object, held: py::Object, cuts: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            lines: py::Object = try list_of(held, CutsHeld.Lines)
            parts: py::Object = try list_of(held, CutsHeld.Parts)
            kept: py::Object = try list_of(held, CutsHeld.Kept)
            for given in 0..<AtOnce |cutting| -> AtOnce:
                if not try reordered(cutting, slots, kept, lines, nothing):
                    return given if not try chosen(cutting, slots, held, nothing)
                try put(lines, parts, cuts, given)

        # A list of the next cuts, which is the caller's to let go.
        def taken(cutting: mutable Cutting&, slots: py::Object, nothing: py::Object, held: py::Object) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            room: py::Object = get PyList_New(AtOnce.isize()) else raise NumberingError.Raised
            catch fill(cutting, slots, nothing, held, room):
                _: room
                error reason:
                    Py_DecRef(room)
                    raise reason

    public:
        # A list of the next cuts, empty after the last of them, which the caller's `held` keeps until the next call.
        def next(cutting: mutable Cutting&, slots: py::Object, nothing: py::Object, held: py::Object) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            cuts: py::Object = try taken(cutting, slots, nothing, held)
            raise NumberingError.Raised if PyList_SetItem((try list_of(held, CutsHeld.Given)), 0, cuts) != 0
            cuts

        # Writes the next cuts as rows of the caller's, and says how many there were.
        def take(cutting: mutable Cutting&, most: i64, rows: mutable view[i64]) -> i64 error[RelationError] can[Memory.Allocate, Abort.Panic]:
            raise RelationError.Malformed if most < 0 or rows.len.i64() != most * cutting.slots
            Cuts::take(cutting, most, rows)

        def line_count(cutting: Cutting&) -> i64:
            cutting.lines

        def kept_lines(cutting: Cutting&) -> i64:
            cutting.lines * cutting.listed
