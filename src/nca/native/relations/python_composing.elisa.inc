"""Composing, moving, finding and reading probes for a Python caller. What is composed is a tuple of probes in the caller's list."""
include "./python_readings.elisa.inc"
include "../public/relations/relation_finding.elisa"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyObject_IsInstance(value: py::Object, kinds: py::Object) -> i32
extern PySequence_Contains(values: py::Object, value: py::Object) -> i32
extern PyObject_GetItem(value: py::Object, key: py::Object) -> py::Object?

module PythonComposing:
    private:
        # A tuple of what an iterable holds, which is the caller's to let go.
        def items(values: py::Object) -> py::Object error[NumberingError]:
            get PySequence_Tuple(values) else raise NumberingError.Raised

        # Adds the slots of a sequence as a row.
        def add_slots(caller: py::Object, row: py::Object, rows: mutable NumberRows&) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            slots: darray[i64] = try PythonProbes::slot_numbers(caller, row)
            Rows::add(rows, slots[:])

        # The slots of each of some sequences.
        def slot_rows(caller: py::Object, given: py::Object) -> NumberRows error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyTuple_Size(given) |rows: NumberRows = Rows::empty()| -> rows:
                try add_slots(caller, (try PythonValues::item(given, at)), &rows)

        # Adds the probes of a sequence as a row.
        def add_probes(caller: py::Object, book: mutable ProbeBook&, row: py::Object, rows: mutable NumberRows&) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            held: py::Object = try items(row)
            defer block:
                Py_DecRef(held)
            probes: darray[i64] = try PythonProbes::numbers(caller, book, held)
            Rows::add(rows, probes[:])

        # The probes of each of some sequences.
        def probe_rows(caller: py::Object, book: mutable ProbeBook&, given: py::Object) -> NumberRows error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyTuple_Size(given) |book, rows: NumberRows = Rows::empty()| -> rows:
                try add_probes(caller, book, (try PythonValues::item(given, at)), &rows)

        # The rows as one, where all have the same length.
        def levelled(caller: py::Object, rows: NumberRows&) -> usize error[NumberingError] can[Abort.Panic]:
            return 0 if rows.ends.count == 0
            size: i64 = Rows::size(rows, 0)
            if any row in 0..<rows.ends.count.i64() where Rows::size(rows, row) != size:
                try PythonProbes::refuse(caller, ProbeError.Malformed)
            size.usize()

        # The numbers of a sequence of whole numbers.
        def add_place(place: py::Object, places: mutable NumberRows&) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            held: py::Object = try items(place)
            defer block:
                Py_DecRef(held)
            numbers: darray[i64] =
                [try PythonValues::whole(try PythonValues::item(held, at)) for at in 0..<PyTuple_Size(held)]
            Rows::add(places, numbers[:])

        # Where slots stand, by pairs of a slot and its place. The slots get the next numbers.
        def places_of(caller: py::Object, given: py::Object) -> NumberRows error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyTuple_Size(given) |places: NumberRows = Rows::empty()| -> places:
                pair: py::Object = try PythonValues::item(given, at)
                _ = try PythonProbes::slot_number(caller, (try PythonValues::item(pair, 0)))
                try add_place((try PythonValues::item(pair, 1)), &places)

        def lines_of(book: mutable ProbeBook&, slots: view[i64], reading: i64) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            try ProbeComposing::lines(book, slots, (get LineReading.from_value(reading) else raise ProbeError.Malformed))

        # What a caller has of an observation, for whose slots `names` is the list.
        def read_from(book: ProbeBook&, probes: view[i64], caller: py::Object) -> darray[i64] error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            can SlotReadings with AskedReadings(caller):
                return try Reading::of(book, probes)

        def kept_from(book: ProbeBook&, lines: ReadLines&, caller: py::Object) -> KeptReadings error[ProbeError] can[Memory.Allocate, Abort.Panic]:
            can SlotReadings with AskedReadings(caller):
                return try Reading::kept(book, lines)

        # What an observation reads, as a tuple in the list of answers.
        def read_one(book: ProbeBook&, probes: view[i64], seen: py::Object, nothing: py::Object, answers: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            catch read_from(book, probes, seen):
                readings: try PythonReadings::answer(seen, readings[:], nothing, answers)
                error _: raise NumberingError.Raised

        # What the last line keeps in an observation, as a tuple of three counts in the caller's list of answers.
        def keep_one(book: ProbeBook&, lines: ReadLines&, seen: py::Object, answers: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            catch kept_from(book, lines, seen):
                kept:
                    counts: i64[3] = [kept.fixing, kept.counting, kept.loose]
                    try PythonCalls::append_new(answers, (try counts_of(counts[:])))
                error _: raise NumberingError.Raised

        # A tuple of some counts.
        def counts_of(counts: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(counts.len.isize()) else raise NumberingError.Raised
            for at, count in counts.enumerate():
                raise NumberingError.Raised if PyTuple_SetItem(made, at.isize(), (get PyLong_FromLongLong(count) else raise NumberingError.Raised)) != 0
            made

        # What there is to read of the lines of a caller.
        def lines_read(caller: py::Object, book: mutable ProbeBook&, rows: NumberRows&, sets: bool, ring: i64) -> ReadLines error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            _ = try levelled(caller, rows)
            catch Reading::lines_of(book, rows.values[:], rows.ends.count, sets, ring):
                lines: lines
                error reason:
                    try PythonProbes::refuse(caller, reason)
                    raise NumberingError.Raised

        # The three groups of readings of a line, one answer for each.
        def answer_groups(caller: py::Object, book: ProbeBook&, read: LineReadings&, nothing: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            try PythonProbes::answer(caller, book, read.fixing[:], nothing)
            try PythonProbes::answer(caller, book, read.counting[:], nothing)
            try PythonProbes::answer(caller, book, read.loose[:], nothing)

        # Whether each kind of slots is among the ordered.
        def ordered_flags(kinds: py::Object, ordered: py::Object) -> darray[bool] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyTuple_Size(kinds) |flags: darray[bool] = []| -> flags:
                held: i32 = PySequence_Contains(ordered, (try PythonValues::item((try PythonValues::item(kinds, at)), 0)))
                raise NumberingError.Raised if held < 0
                flags.push(held != 0)

        # The slots of each kind.
        def kind_rows(kinds: py::Object, caller: py::Object) -> NumberRows error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyTuple_Size(kinds) |rows: NumberRows = Rows::empty()| -> rows:
                try add_slots(caller, (try PythonValues::item((try PythonValues::item(kinds, at)), 1)), &rows)

        # The number at each slot of a situation, or none where its value is no number.
        def add_situation(situation: py::Object, slots: py::Object, kinds: py::Object, numbers: mutable darray[f64]&) -> void error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(slots) |numbers|:
                value: py::Object = get PyObject_CallOneArg(situation, (try PythonValues::item(slots, at))) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(value)
                numbers.push(try number_at(value, kinds))

        # `kinds` has the types of numbers and that of truth values, which are none.
        def is_number(value: py::Object, kinds: py::Object) -> bool error[NumberingError]:
            counted: i32 = PyObject_IsInstance(value, (try PythonValues::item(kinds, 0)))
            raise NumberingError.Raised if counted < 0
            counted != 0 and PyObject_IsInstance(value, (try PythonValues::item(kinds, 1))) == 0

        # The number that a value is, or NaN.
        def number_at(value: py::Object, kinds: py::Object) -> f64 error[NumberingError]:
            return log2(0.0) - log2(0.0) if not (try is_number(value, kinds))
            number: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if number == -1.0 and PyErr_Occurred() != null
            number

        # Where the slots of each move go, a row for each.
        def move_rows(moves: py::Object, caller: py::Object, slots: i64) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyTuple_Size(moves) |rows: darray[i64] = []| -> rows:
                rows.extend([try moved_slot((try PythonValues::item(moves, at)), caller, slot) for slot in 0..<slots])

        # The slot that a move takes another to, which gets a number.
        def moved_slot(mapping: py::Object, caller: py::Object, slot: i64) -> i64 error[NumberingError]:
            there: py::Object = get PyObject_GetItem(mapping, (try PythonCalls::listed((try PythonProbes::held(caller, ProbesHeld.Slots)), slot))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(there)
            try PythonProbes::slot_number(caller, there)

    public:
        # Whether each two slots of a kind hold the same value, and which the greater for the kinds that are `ordered`.
        def pool(kinds: py::Object, ordered: py::Object, nothing: py::Object, caller: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            book: mutable ProbeBook = Probes::empty()
            _ = |book|
                rows: NumberRows = try kind_rows(kinds, caller)
                flags: darray[bool] = try ordered_flags(kinds, ordered)
                catch ProbeComposing::pool(&book, NumberGroups{numbers: rows.values[:], ends: rows.ends[:]}, flags[:]):
                    probes: try PythonProbes::answer(caller, &book, probes[:], nothing)
                    error reason: try PythonProbes::refuse(caller, reason)

        # The analogies between steps of slots that stand alike or, with a ring, whether they are turned alike. `places` has pairs of
        # a slot and its place; `readings`, where it is not None, the probe that is read at each.
        def analogies(places: py::Object, readings: py::Object, ring: i64, nothing: py::Object, caller: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            book: mutable ProbeBook = Probes::empty()
            _ = |book|
                standing: NumberRows = try places_of(caller, places)
                stand: SlotPlaces = SlotPlaces{width: (try levelled(caller, &standing)), numbers: standing.values[:]}
                read: darray[i64] = (try PythonProbes::numbers(caller, &book, readings)) if Py_IsNone(readings) == 0 else ProbeComposing::slot_values(&book, standing.ends.count.i64())
                pairs: PairReading = PairReading.Turn(ring) if ring >= 0 else PairReading.Step
                catch ProbeComposing::analogies(&book, stand, read[:], pairs):
                    probes: try PythonProbes::answer(caller, &book, probes[:], nothing)
                    error reason: try PythonProbes::refuse(caller, reason)

        # A reading of each line of three slots: 0 for sums, 1 for excesses and 2 for melds.
        def lines(given: py::Object, reading: i64, nothing: py::Object, caller: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            book: mutable ProbeBook = Probes::empty()
            _ = |book|
                rows: NumberRows = try slot_rows(caller, given)
                if rows.ends.count > 0 and (try levelled(caller, &rows)) != 3:
                    try PythonProbes::refuse(caller, ProbeError.Malformed)
                catch lines_of(&book, rows.values[:], reading):
                    probes: try PythonProbes::answer(caller, &book, probes[:], nothing)
                    error reason: try PythonProbes::refuse(caller, reason)

        def agreeing(groups: py::Object, nothing: py::Object, caller: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            book: mutable ProbeBook = Probes::empty()
            _ = |book|
                rows: NumberRows = try probe_rows(caller, &book, groups)
                catch ProbeComposing::agreeing(&book, NumberGroups{numbers: rows.values[:], ends: rows.ends[:]}):
                    probes: try PythonProbes::answer(caller, &book, probes[:], nothing)
                    error reason: try PythonProbes::refuse(caller, reason)

        # The three groups of readings of a line, one answer for each.
        def told(line: py::Object, sets: bool, ring: i64, nothing: py::Object, caller: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            book: mutable ProbeBook = Probes::empty()
            _ = |book|
                slots: darray[i64] = try PythonProbes::slot_numbers(caller, line)
                catch ProbeComposing::told(&book, slots[:], sets, ring):
                    read: try answer_groups(caller, &book, &read, nothing)
                    error reason: try PythonProbes::refuse(caller, reason)

        def lifted(held: py::Object, places: py::Object, nothing: py::Object, caller: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            book: mutable ProbeBook = Probes::empty()
            _ = |book|
                standing: NumberRows = try places_of(caller, places)
                stand: SlotPlaces = SlotPlaces{width: (try levelled(caller, &standing)), numbers: standing.values[:]}
                below: darray[i64] = try PythonProbes::numbers(caller, &book, held)
                catch ProbeComposing::lifted(&book, below[:], stand):
                    probes: try PythonProbes::answer(caller, &book, probes[:], nothing)
                    error reason: try PythonProbes::refuse(caller, reason)

        # `moves` has mappings from slots to slots.
        def moved(probes: py::Object, moves: py::Object, nothing: py::Object, caller: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            book: mutable ProbeBook = Probes::empty()
            _ = |book|
                given: darray[i64] = try PythonProbes::numbers(caller, &book, probes)
                slots: i64 = PyList_Size(try PythonProbes::held(caller, ProbesHeld.Slots)).i64()
                rows: darray[i64] = try move_rows(moves, caller, slots)
                catch ProbeComposing::moved(&book, given[:], rows[:], slots.usize()):
                    images: try PythonProbes::answer(caller, &book, images[:], nothing)
                    error reason: try PythonProbes::refuse(caller, reason)

        # The relations that judgements pay for. `situations` has what gives the value at a slot of each, `kinds` the types of
        # numbers and that of truth values.
        def found(situations: py::Object, verdicts: view[u8], slots: py::Object, kinds: py::Object, margin: f64, most: i64, deep: bool, nothing: py::Object, caller: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            book: mutable ProbeBook = Probes::empty()
            _ = |book|
                numbers: darray[f64] =
                    for at in 0..<PyTuple_Size(situations) |numbers: darray[f64] = []| -> numbers:
                        try add_situation((try PythonValues::item(situations, at)), slots, kinds, &numbers)
                names: darray[i64] = try PythonProbes::slot_numbers(caller, slots)
                judged: JudgedSituations = JudgedSituations{slots: names[:], numbers: numbers[:], good: verdicts}
                catch Finding::relations(&book, judged, FindingRule{margin: margin, most: most, deep: deep}):
                    probes: try PythonProbes::answer(caller, &book, probes[:], nothing)
                    error reason: try PythonProbes::refuse(caller, reason)

        # How many readings of each group the lines before the last agree on and the last keeps, in each of some observations.
        def kept(lines: py::Object, sets: bool, ring: i64, observations: py::Object, reserved: py::Object, caller: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            book: mutable ProbeBook = Probes::empty()
            _ = |book|
                rows: NumberRows = try slot_rows(caller, lines)
                read: ReadLines = try lines_read(caller, &book, &rows, sets, ring)
                names: py::Object = try PythonProbes::held(caller, ProbesHeld.Slots)
                for at in 0..<PyTuple_Size(observations):
                    seen: py::Object = try PythonReadings::opened((try PythonValues::item(observations, at)), names, reserved)
                    defer block:
                        Py_DecRef(seen)
                    try keep_one(&book, &read, seen, (try PythonProbes::held(caller, ProbesHeld.Answer)))

        # The readings of some probes of a book in each of some observations, as tuples in a list of answers.
        def read(book: ProbeBook&, probes: view[i64], observations: py::Object, names: py::Object, reserved: py::Object, nothing: py::Object, answers: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyTuple_Size(observations):
                seen: py::Object = try PythonReadings::opened((try PythonValues::item(observations, at)), names, reserved)
                defer block:
                    Py_DecRef(seen)
                try read_one(book, probes, seen, nothing, answers)
