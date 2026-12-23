"""The readings of a Python caller's inputs as numbers, equal ones the same."""
include "./unmet.elisa.inc"
include "./values.elisa.inc"

struct ReadInputs:
    readings: mutable darray[i64]
    ends: mutable darray[i64]
    # For each reading what it is a reading of, whether it was met, and the last input that had it.
    things: mutable darray[i64]
    met: mutable darray[bool]
    last: mutable darray[i64]

# What is read of an input and what of, or None, and the dictionaries that number readings and things.
struct ReadingCaller:
    read: py::Object
    where: py::Object
    readings: py::Object
    things: py::Object

module CallerReadings:
    private:
        # The number of what a reading is a reading of.
        def thing_of(caller: ReadingCaller, reading: py::Object) -> i64 error[NumberingError]:
            return 0 if Py_IsNone(caller.where) != 0
            thing: py::Object = get PyObject_CallOneArg(caller.where, reading) else raise NumberingError.Raised
            defer block:
                Py_DecRef(thing)
            try PythonValues::value_number(thing, caller.things, PyDict_Size(caller.things).i64())

        # Numbers a reading. What one that was met is a reading of is never asked.
        def reading_number(inputs: mutable ReadInputs&, caller: ReadingCaller, reading: py::Object, met: bool) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            number: i64 = try PythonValues::value_number(reading, caller.readings, inputs.met.count.i64())
            if number == inputs.met.count.i64():
                inputs.things.push(0 if met else try thing_of(caller, reading))
                inputs.met.push(met)
                inputs.last.push(-1)
            number

        def add_reading(inputs: mutable ReadInputs&, number: i64, input: i64) -> void can[Memory.Allocate, Abort.Panic]:
            return if inputs.last[number] == input
            inputs.last[number] <- input
            inputs.readings.push(number)

        def add_input(inputs: mutable ReadInputs&, caller: ReadingCaller, given: py::Object, met: bool) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            result: py::Object = get PyObject_CallOneArg(caller.read, given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(result)
            readings: py::Object = get PySequence_Tuple(result) else raise NumberingError.Raised
            defer block:
                Py_DecRef(readings)
            for place in 0..<PyTuple_Size(readings) |inputs|:
                reading: i64 = try reading_number(inputs, caller, (try PythonValues::item(readings, place)), met)
                add_reading(inputs, reading, inputs.ends.count.i64()) if not met
            inputs.ends.push(inputs.readings.count.i64()) if not met

    public:
        def nothing() -> ReadInputs can[Memory.Allocate]:
            ReadInputs{readings: [], ends: [], things: [], met: [], last: []}

        # Reads each of a tuple of inputs, which were met or are to be chosen from.
        def add_inputs(inputs: mutable ReadInputs&, caller: ReadingCaller, given: py::Object, met: bool) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<PyTuple_Size(given) |inputs|:
                try add_input(inputs, caller, (try PythonValues::item(given, place)), met)
