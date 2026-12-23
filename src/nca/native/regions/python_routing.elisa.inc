"""A Python caller who has routers learned: its expert in use, its signals and its measurements."""
include "./routing.elisa.inc"
include "./python_experts.elisa.inc"
include "../intervals/python_cases.elisa.inc"

extern PyBool_FromLong(value: i64) -> py::Object?
extern PySequence_GetSlice(value: py::Object, low: isize, high: isize) -> py::Object?

# What the tuple of a caller holds who has routers learned.
const enum RoutingHeld of i64:
    # A function of an expert and the inputs of a case, one of an answer and a target, and the expert in use.
    Invoke = 0
    Correct = 1
    Incumbent = 2
    # The cases as tuples of inputs and as they came, and their targets: tuples.
    Inputs = 3
    Rows = 4
    Targets = 5
    # What makes a signal of a case, an answer and a target, or None for whether the answer is wrong.
    Signal = 6
    # The signals of the cases, the numbers of those that differ, a dictionary, and these in order.
    Signals = 7
    Numbers = 8
    Names = 9
    # What learns measurements from the cases, their signals and how many may come, or None.
    Learn = 10
    # The measurements, and the proposals they came with: lists.
    Measurements = 11
    Proposals = 12
    # Whether a contract takes the inputs of an expert.
    Fits = 13
    Contract = 14
    # Python's type of numbers.
    Float = 15
    # The name of what a proposal proposes.
    Expert = 16

module PythonRouting:
    private:
        def held(caller: py::Object, place: RoutingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        def answer(caller: py::Object, expert: py::Object, row: i64) -> py::Object error[NumberingError]:
            invoke: py::Object = try held(caller, RoutingHeld.Invoke)
            inputs: py::Object = try held(caller, RoutingHeld.Inputs)
            case: py::Object = try PythonValues::item(inputs, row.isize())
            try PythonCalls::said(invoke, expert, case)

        # The signal of a case that got an answer.
        def signalled(caller: py::Object, row: i64, given: py::Object, target: py::Object, fails: bool) -> py::Object error[NumberingError]:
            signal: py::Object = try held(caller, RoutingHeld.Signal)
            if Py_IsNone(signal) != 0:
                return get PyBool_FromLong(1 if fails else 0) else raise NumberingError.Raised
            told: py::Object = try PythonCalls::pair(given, target)
            defer block:
                Py_DecRef(told)
            rows: py::Object = try held(caller, RoutingHeld.Rows)
            try PythonCalls::said(signal, (try PythonValues::item(rows, row.isize())), told)

        def tuple_of(values: py::Object) -> py::Object error[NumberingError]:
            get PySequence_Tuple(values) else raise NumberingError.Raised

        # Keeps the measurements that were learned, the first `most` of them.
        def kept(caller: py::Object, given: py::Object, most: i64) -> void error[NumberingError]:
            first: py::Object = get PySequence_GetSlice(given, 0, most.isize()) else raise NumberingError.Raised
            defer block:
                Py_DecRef(first)
            proposals: py::Object = try tuple_of(first)
            defer block:
                Py_DecRef(proposals)
            name: py::Object = try held(caller, RoutingHeld.Expert)
            for at in 0..<PyTuple_Size(proposals):
                measurement: py::Object =
                    proposal: py::Object = try PythonValues::item(proposals, at)
                    raise NumberingError.Raised if PyList_Append((try held(caller, RoutingHeld.Proposals)), proposal) != 0
                    get PyObject_GetAttr(proposal, name) else raise NumberingError.Raised
                try PythonCalls::append_new((try held(caller, RoutingHeld.Measurements)), measurement)

        # Has a function learn measurements from the cases and their signals.
        def learned(caller: py::Object, function: py::Object, most: i64) -> void error[NumberingError]:
            signals: py::Object = try tuple_of(try held(caller, RoutingHeld.Signals))
            defer block:
                Py_DecRef(signals)
            count: py::Object = get PyLong_FromLongLong(most) else raise NumberingError.Raised
            defer block:
                Py_DecRef(count)
            rest: py::Object = try PythonCalls::pair(signals, count)
            defer block:
                Py_DecRef(rest)
            given: py::Object = try PythonCalls::said(function, (try held(caller, RoutingHeld.Rows)), rest)
            defer block:
                Py_DecRef(given)
            try kept(caller, given, most)

    public:
        def signal(caller: py::Object, row: i64, output: mutable bool&) -> i64 error[NumberingError]:
            given: py::Object = try answer(caller, (try held(caller, RoutingHeld.Incumbent)), row)
            defer block:
                Py_DecRef(given)
            targets: py::Object = try held(caller, RoutingHeld.Targets)
            target: py::Object = try PythonValues::item(targets, row.isize())
            told: py::Object = try PythonCalls::called((try held(caller, RoutingHeld.Correct)), given, target)
            defer block:
                Py_DecRef(told)
            output <- not (try PythonCalls::truth(told))
            signal: py::Object = try signalled(caller, row, given, target, output)
            defer block:
                Py_DecRef(signal)
            raise NumberingError.Raised if PyList_Append((try held(caller, RoutingHeld.Signals)), signal) != 0
            numbers: py::Object = try held(caller, RoutingHeld.Numbers)
            try PythonCalls::numbered(signal, numbers, (try held(caller, RoutingHeld.Names)))

        def learn(caller: py::Object, most: i64) -> i64 error[NumberingError]:
            _ =
                function: py::Object = try held(caller, RoutingHeld.Learn)
                if Py_IsNone(function) == 0:
                    try learned(caller, function, most)
            PyList_Size(try held(caller, RoutingHeld.Measurements)).i64()

        def fits(caller: py::Object, measurement: i64) -> i64 error[NumberingError]:
            measurements: py::Object = try held(caller, RoutingHeld.Measurements)
            contract: py::Object = try held(caller, RoutingHeld.Contract)
            told: py::Object = try PythonCalls::called((try held(caller, RoutingHeld.Fits)), contract, (try PythonCalls::listed(measurements, measurement)))
            defer block:
                Py_DecRef(told)
            1 if (try PythonCalls::truth(told)) else 0

        def measured(caller: py::Object, measurement: i64, row: i64, value: mutable f64&) -> i64 error[NumberingError]:
            measurements: py::Object = try held(caller, RoutingHeld.Measurements)
            given: py::Object = try answer(caller, (try PythonCalls::listed(measurements, measurement)), row)
            defer block:
                Py_DecRef(given)
            try PythonIntervals::float_of((try held(caller, RoutingHeld.Float)), given, value)

handler static AskedRouting(caller: py::Object) for RoutingCaller:
    def signal(row: i64, fails: mutable bool&) -> i64:
        catch PythonRouting::signal(caller, row, fails):
            number: number
            error _: -1

    def learn(most: i64) -> i64:
        catch PythonRouting::learn(caller, most):
            count: count
            error _: -1

    def fits(measurement: i64) -> i64:
        catch PythonRouting::fits(caller, measurement):
            told: told
            error _: -1

    def measured(measurement: i64, row: i64, value: mutable f64&) -> i64:
        catch PythonRouting::measured(caller, measurement, row, value):
            answer: answer
            error _: -1
