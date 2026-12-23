"""What probes read of the observations of a Python caller, whose values know their own equality, order, steps and sets."""
include "./python_probes.elisa.inc"
include "./reading.elisa.inc"
include "./turning.elisa.inc"

extern PyObject_GetAttrString(value: py::Object, name: cstr) -> py::Object?
extern PySequence_List(value: py::Object) -> py::Object?
extern PyFrozenSet_New(items: py::Object?) -> py::Object?
extern PyIter_Next(iterator: py::Object) -> py::Object?
extern PyNumber_And(first: py::Object, second: py::Object) -> py::Object?
extern PyNumber_Or(first: py::Object, second: py::Object) -> py::Object?
extern PyNumber_Subtract(first: py::Object, second: py::Object) -> py::Object?
extern PyObject_GetIter(value: py::Object) -> py::Object?
extern PyObject_Size(value: py::Object) -> isize

# What readings do. Each gives a value that is the caller's to let go.
module PythonOperations:
    private:
        const LessThan: i32 = 0
        const Equal: i32 = 2
        const GreaterThan: i32 = 4

        def add_members(iterator: py::Object, members: mutable darray[i64]&) -> void error[NumberingError] can[Memory.Allocate]:
            while PyIter_Next(iterator) is member |members|:
                defer block:
                    Py_DecRef(member)
                members.push(try PythonValues::whole(member))
            raise NumberingError.Raised if PyErr_Occurred() != null

        def members(value: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            iterator: py::Object = get PyObject_GetIter(value) else raise NumberingError.Raised
            defer block:
                Py_DecRef(iterator)
            found: mutable darray[i64] = []
            _ = |found|
                try add_members(iterator, &found)
            found

        # A set with the members of another and those of a new one, which both are let go.
        def joined(made: py::Object, part: py::Object?) -> py::Object error[NumberingError]:
            defer block:
                Py_DecRef(made)
            more: py::Object = get part else raise NumberingError.Raised
            defer block:
                Py_DecRef(more)
            get PyNumber_Or(made, more) else raise NumberingError.Raised

        def melded(first: py::Object, second: py::Object, how: Melding) -> py::Object error[NumberingError]:
            nothing: py::Object = get PyFrozenSet_New(null) else raise NumberingError.Raised
            one: py::Object = (try joined(nothing, PyNumber_Subtract(second, first))) if how.second_alone else nothing
            two: py::Object = (try joined(one, PyNumber_Subtract(first, second))) if how.first_alone else one
            (try joined(two, PyNumber_And(first, second))) if how.both else two

        # A frozen set of some numbers.
        def set_of(numbers: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            listed: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(listed)
            for number in numbers:
                try PythonCalls::append_new(listed, (get PyLong_FromLongLong(number) else raise NumberingError.Raised))
            get PyFrozenSet_New(listed) else raise NumberingError.Raised

        # A value that is new, or nothing where it is None.
        def something(value: py::Object) -> py::Object?:
            return value if Py_IsNone(value) == 0
            Py_DecRef(value)
            null

        def compared(first: py::Object, second: py::Object, operation: i32) -> bool error[NumberingError]:
            told: py::Object = get PyObject_RichCompare(first, second, operation) else raise NumberingError.Raised
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

    public:
        def step(first: py::Object, second: py::Object) -> py::Object error[NumberingError]:
            get PyNumber_Subtract(second, first) else raise NumberingError.Raised

        def meld(how: Melding, first: py::Object, second: py::Object) -> py::Object error[NumberingError]:
            nothing: py::Object = get PyFrozenSet_New(null) else raise NumberingError.Raised
            one: py::Object = (try joined(nothing, PyNumber_Subtract(second, first))) if how.second_alone else nothing
            two: py::Object = (try joined(one, PyNumber_Subtract(first, second))) if how.first_alone else one
            (try joined(two, PyNumber_And(first, second))) if how.both else two

        def turn(ring: i64, first: py::Object, second: py::Object) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            turns: darray[i64] =
                from_places: darray[i64] = (try members(first)) if ring > 0 else []
                to_places: darray[i64] = (try members(second)) if ring > 0 else []
                Turning::turns(ring, from_places[:], to_places[:])
            try set_of(turns[:])

        def count(held: py::Object) -> py::Object error[NumberingError]:
            size: isize = PyObject_Size(held)
            raise NumberingError.Raised if size < 0
            get PyLong_FromLongLong(size.i64()) else raise NumberingError.Raised

        # The set of the items of a tuple.
        def bag(held: py::Object) -> py::Object error[NumberingError]:
            get PyFrozenSet_New(held) else raise NumberingError.Raised

        def same(first: py::Object, second: py::Object) -> bool error[NumberingError]:
            try compared(first, second, Equal)

        def share(first: py::Object, second: py::Object) -> bool error[NumberingError]:
            both: py::Object = get PyNumber_And(first, second) else raise NumberingError.Raised
            defer block:
                Py_DecRef(both)
            try PythonCalls::truth(both)

        def order(first: py::Object, second: py::Object) -> i64 error[NumberingError]:
            above: i64 = 1 if (try compared(second, first, GreaterThan)) else 0
            above - (1 if (try compared(second, first, LessThan)) else 0)

        # What a caller finds at a slot, or nothing.
        def value(look: py::Object, slot: py::Object) -> py::Object? error[NumberingError]:
            something(get PyObject_CallOneArg(look, slot) else raise NumberingError.Raised)

# What the tuple of a caller holds who has an observation read.
const enum ObservationHeld of i64:
    # What gives the value at a slot, or None, and the slots by their numbers: a list.
    Look = 0
    Names = 1
    # The readings by their numbers: a list that begins with False, True, -1, 0 and 1.
    Readings = 2

# Readings by their numbers, for the algorithms.
module PythonReadings:
    private:
        def held(caller: py::Object, what: ObservationHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, what.i64().isize())

        def reading(caller: py::Object, number: i64) -> py::Object error[NumberingError]:
            try PythonCalls::listed((try held(caller, ObservationHeld.Readings)), number)

        # Keeps a new reading, and gives its number.
        def keep(caller: py::Object, value: py::Object) -> i64 error[NumberingError]:
            readings: py::Object = try held(caller, ObservationHeld.Readings)
            try PythonCalls::append_new(readings, value)
            PyList_Size(readings).i64() - 1

        # A tuple of some readings, with `nothing` for those that are none.
        def tuple_of(caller: py::Object, readings: view[i64], nothing: py::Object?) -> py::Object error[NumberingError] can[Abort.Panic]:
            made: py::Object = get PyTuple_New(readings.len.isize()) else raise NumberingError.Raised
            for at, number in readings.enumerate():
                one: py::Object = (try reading(caller, number)) if number >= 0 else (get nothing else raise NumberingError.Raised)
                Py_IncRef(one)
                raise NumberingError.Raised if PyTuple_SetItem(made, at.isize(), one) != 0
            made

    public:
        def value(caller: py::Object, slot: i64) -> i64 error[NumberingError]:
            name: py::Object = try PythonCalls::listed((try held(caller, ObservationHeld.Names)), slot)
            found: py::Object = get (try PythonOperations::value((try held(caller, ObservationHeld.Look)), name)) else return Reading::Nothing
            try keep(caller, found)

        def step(caller: py::Object, first: i64, second: i64) -> i64 error[NumberingError]:
            one: py::Object = try reading(caller, first)
            try keep(caller, (try PythonOperations::step(one, (try reading(caller, second)))))

        def meld(caller: py::Object, how: Melding, first: i64, second: i64) -> i64 error[NumberingError]:
            one: py::Object = try reading(caller, first)
            try keep(caller, (try PythonOperations::meld(how, one, (try reading(caller, second)))))

        def turn(caller: py::Object, ring: i64, first: i64, second: i64) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            one: py::Object = try reading(caller, first)
            try keep(caller, (try PythonOperations::turn(ring, one, (try reading(caller, second)))))

        def count(caller: py::Object, held_set: i64) -> i64 error[NumberingError]:
            try keep(caller, (try PythonOperations::count(try reading(caller, held_set))))

        def bag(caller: py::Object, held_readings: view[i64]) -> i64 error[NumberingError] can[Abort.Panic]:
            all_readings: py::Object = try tuple_of(caller, held_readings, null)
            defer block:
                Py_DecRef(all_readings)
            try keep(caller, (try PythonOperations::bag(all_readings)))

        def same(caller: py::Object, first: i64, second: i64) -> i64 error[NumberingError]:
            one: py::Object = try reading(caller, first)
            1 if (try PythonOperations::same(one, (try reading(caller, second)))) else 0

        def share(caller: py::Object, first: i64, second: i64) -> i64 error[NumberingError]:
            one: py::Object = try reading(caller, first)
            1 if (try PythonOperations::share(one, (try reading(caller, second)))) else 0

        def order(caller: py::Object, first: i64, second: i64) -> i64 error[NumberingError]:
            one: py::Object = try reading(caller, first)
            try PythonOperations::order(one, (try reading(caller, second)))

        # An observation of a caller, for whose slots `names` is the list and whose readings begin with those of `reserved`. It
        # is the caller's to let go.
        def opened(observation: py::Object, names: py::Object, reserved: py::Object) -> py::Object error[NumberingError]:
            made: py::Object = get PyTuple_New(3) else raise NumberingError.Raised
            Py_IncRef(names)
            raise NumberingError.Raised if PyTuple_SetItem(made, ObservationHeld.Look.i64().isize(), (get PyObject_GetAttrString(observation, "get") else raise NumberingError.Raised)) != 0
            raise NumberingError.Raised if PyTuple_SetItem(made, ObservationHeld.Names.i64().isize(), names) != 0
            raise NumberingError.Raised if PyTuple_SetItem(made, ObservationHeld.Readings.i64().isize(), (get PySequence_List(reserved) else raise NumberingError.Raised)) != 0
            made

        # Answers the caller with a tuple of some readings.
        def answer(caller: py::Object, readings: view[i64], nothing: py::Object, answers: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            try PythonCalls::append_new(answers, (try tuple_of(caller, readings, nothing)))

# What Python raises ends the reading.
handler static AskedReadings(caller: py::Object) for ReadingCaller:
    def value(slot: i64) -> i64:
        catch PythonReadings::value(caller, slot):
            number: number
            error _: -2

    def step(first: i64, second: i64) -> i64:
        catch PythonReadings::step(caller, first, second):
            number: number
            error _: -2

    def meld(how: Melding, first: i64, second: i64) -> i64:
        catch PythonReadings::meld(caller, how, first, second):
            number: number
            error _: -2

    def turn(ring: i64, first: i64, second: i64) -> i64:
        catch PythonReadings::turn(caller, ring, first, second):
            number: number
            error _: -2

    def count(held: i64) -> i64:
        catch PythonReadings::count(caller, held):
            number: number
            error _: -2

    def bag(held: view[i64]) -> i64:
        catch PythonReadings::bag(caller, held):
            number: number
            error _: -2

    def same(first: i64, second: i64) -> i64:
        catch PythonReadings::same(caller, first, second):
            told: told
            error _: -2

    def share(first: i64, second: i64) -> i64:
        catch PythonReadings::share(caller, first, second):
            told: told
            error _: -2

    def order(first: i64, second: i64) -> i64:
        catch PythonReadings::order(caller, first, second):
            sign: sign
            error _: -2

# One probe read of one observation, straight from its tuple: for this a book and numbers would take longer than the reading.
module PythonReading:
    private:
        def truth(held: bool) -> py::Object error[NumberingError]:
            get PyBool_FromLong(1 if held else 0) else raise NumberingError.Raised

        # What a probe made of two reads, by what these do.
        def pair(kind: i64, probe: py::Object, first: py::Object, second: py::Object) -> py::Object error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            match kind:
                1: try truth(try PythonOperations::same(first, second))
                2: get PyLong_FromLongLong(try PythonOperations::order(first, second)) else raise NumberingError.Raised
                3: try PythonOperations::step(first, second)
                4: try PythonOperations::meld((try PythonProbes::melding(probe)), first, second)
                5: try PythonOperations::turn((try PythonValues::whole(try PythonValues::item(probe, 1))), first, second)
                _: try truth(try PythonOperations::share(first, second))

        def let_go(value: py::Object?) -> void:
            if value is held:
                Py_DecRef(held)

        # What a part of a probe reads.
        def part_read(caller: py::Object, look: py::Object, kind: i64, probe: py::Object, part: i64) -> py::Object? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            try read(caller, look, (try PythonValues::item(probe, (PythonProbes::first_part(kind) + part).isize())))

        def pair_of(caller: py::Object, look: py::Object, kind: i64, probe: py::Object) -> py::Object? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            first: py::Object? = try part_read(caller, look, kind, probe, 0)
            defer block:
                let_go(first)
            second: py::Object? = try part_read(caller, look, kind, probe, 1)
            defer block:
                let_go(second)
            try pair(kind, probe, (get first else return null), (get second else return null))

        def count_of(caller: py::Object, look: py::Object, probe: py::Object) -> py::Object? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            held: py::Object = get (try read(caller, look, (try PythonValues::item(probe, 1)))) else return null
            defer block:
                Py_DecRef(held)
            try PythonOperations::count(held)

        # Adds a reading to a list, or says that there is none.
        def add(readings: py::Object, found: py::Object?) -> bool error[NumberingError]:
            try PythonCalls::append_new(readings, (get found else return false))
            true

        # Lists what the parts of a bag read, and says whether each reads something.
        def parts_read(caller: py::Object, look: py::Object, probe: py::Object, readings: py::Object) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for part in 1..<PyTuple_Size(probe) |every: bool = true| -> every:
                every <- (try add(readings, (try read(caller, look, (try PythonValues::item(probe, part)))))) and every

        def bag_of(caller: py::Object, look: py::Object, probe: py::Object) -> py::Object? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            readings: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(readings)
            return null if not try parts_read(caller, look, probe, readings)
            try PythonOperations::bag(readings)

        def read_kind(caller: py::Object, look: py::Object, probe: py::Object) -> py::Object? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            kind: i64 = try PythonProbes::kind_of(caller, probe)
            return try PythonOperations::value(look, (try PythonValues::item(probe, 1))) if kind == PythonProbes::Value
            return try bag_of(caller, look, probe) if kind == PythonProbes::Bag
            return try count_of(caller, look, probe) if kind == PythonProbes::Count
            try pair_of(caller, look, kind, probe)

    public:
        # What a probe reads, which is the caller's to let go, or nothing.
        def read(caller: py::Object, look: py::Object, probe: py::Object) -> py::Object? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            raise NumberingError.Raised if Py_EnterRecursiveCall(" while reading a probe") != 0
            defer block:
                Py_LeaveRecursiveCall()
            try read_kind(caller, look, probe)

        # Puts what a probe reads into a list of one place, which has None for nothing.
        def answer(look: py::Object, probe: py::Object, caller: py::Object, answers: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            found: py::Object = get (try read(caller, look, probe)) else return
            raise NumberingError.Raised if PyList_SetItem(answers, 0, found) != 0
