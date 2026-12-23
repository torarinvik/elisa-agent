"""
Histories of a Python caller as numbers. A dictionary holds the number of each observation or action met before, equal
ones the same, and the caller's function numbers those it does not hold.
"""
include "./lessons.elisa.inc"
include "./apprentices.elisa.inc"

extern PyErr_Occurred() -> py::Object?
extern PySequence_Tuple(value: py::Object) -> py::Object?
extern PyTuple_Size(value: py::Object) -> isize
extern PyTuple_GetItem(value: py::Object, index: isize) -> py::Object?
extern PyDict_GetItemWithError(value: py::Object, key: py::Object) -> py::Object?
extern PyLong_AsLongLong(value: py::Object) -> i64
extern Py_DecRef(value: py::Object) -> void

# What the caller has numbered: the observations and the actions, and the functions that number another.
struct NumberedValues:
    symbols: py::Object
    actions: py::Object

module Numbering:
    private:
        const Unnumbered: i64 = -4611686018427387904

        # Histories as `Lessons::merged` takes them.
        struct NumberedHistories:
            seen: mutable darray[i64]
            ends: mutable darray[i64]
            told: mutable darray[i64]
            told_ends: mutable darray[i64]

        # The number that a value has, or `Unnumbered`. An error is left as Python's.
        def number_held(known: py::Object, value: py::Object) -> i64 error[TeachingError]:
            if PyDict_GetItemWithError(known, value) is held:
                return PyLong_AsLongLong(held)
            raise TeachingError.Stopped if PyErr_Occurred() != null
            Unnumbered

        # The number of a value, asked of the caller where it has none.
        def number_of(value: py::Object, known: py::Object, number: fn(py::Object) -> i64) -> i64 error[TeachingError]:
            _ =
                held: i64 = try number_held(known, value)
                return held if held != Unnumbered
            fresh: i64 = number(value)
            raise TeachingError.Stopped if PyErr_Occurred() != null
            fresh

        def item(values: py::Object, place: isize) -> py::Object error[TeachingError]:
            get PyTuple_GetItem(values, place) else raise TeachingError.Stopped

        # Adds an episode, which is a pair of the observations and the action after each.
        def add_episode(histories: mutable NumberedHistories&, seen: py::Object, actions: py::Object, values: NumberedValues, symbol: fn(py::Object) -> i64, choice: fn(py::Object) -> i64) -> void error[TeachingError] can[Memory.Allocate, Abort.Panic]:
            raise TeachingError.Malformed if PyTuple_Size(seen) != PyTuple_Size(actions)
            for place in 0..<PyTuple_Size(seen) |histories|:
                histories.seen.push(try number_of((try item(seen, place)), values.symbols, symbol))
                histories.told.extend([1, 1, 0, (try number_of((try item(actions, place)), values.actions, choice))])
                histories.told_ends.push(histories.told.count.i64())
            histories.ends.push(histories.seen.count.i64())

        def add_pair(histories: mutable NumberedHistories&, pair: py::Object, values: NumberedValues, symbol: fn(py::Object) -> i64, choice: fn(py::Object) -> i64) -> void error[TeachingError] can[Memory.Allocate, Abort.Panic]:
            parts: py::Object = get PySequence_Tuple(pair) else raise TeachingError.Stopped
            defer block:
                Py_DecRef(parts)
            raise TeachingError.Malformed if PyTuple_Size(parts) != 2
            seen: py::Object = get PySequence_Tuple(try item(parts, 0)) else raise TeachingError.Stopped
            defer block:
                Py_DecRef(seen)
            actions: py::Object = get PySequence_Tuple(try item(parts, 1)) else raise TeachingError.Stopped
            defer block:
                Py_DecRef(actions)
            try add_episode(histories, seen, actions, values, symbol, choice)

    public:
        # The machine left by merging the states of a caller's episodes, each a pair of observations and right actions.
        def merged(episodes: py::Object, symbols: py::Object, actions: py::Object, symbol: fn(py::Object) -> i64, choice: fn(py::Object) -> i64) -> FinishedMachine error[TeachingError] can[Memory.Allocate, Abort.Panic]:
            pairs: py::Object = get PySequence_Tuple(episodes) else raise TeachingError.Stopped
            defer block:
                Py_DecRef(pairs)
            histories: NumberedHistories =
                for place in 0..<PyTuple_Size(pairs) |histories: NumberedHistories = NumberedHistories{seen: [], ends: [], told: [], told_ends: []}| -> histories:
                    try add_pair(&histories, (try item(pairs, place)), NumberedValues{symbols: symbols, actions: actions}, symbol, choice)
            try Lessons::merged(histories.seen[:], histories.ends[:], histories.told[:], histories.told_ends[:])

        # The choice of the learner's machine after some observations, or 0, as after one that was never numbered.
        def action(learner: Apprenticeship&, known: py::Object, seen: py::Object) -> i64 error[TeachingError] can[Abort.Panic]:
            state: i64 =
                for place in 0..<PyTuple_Size(seen) |state: i64 = 0| -> state:
                    state <-
                        symbol: i64 = try number_held(known, (try item(seen, place)))
                        Machines::moved(&learner.machine, state, symbol) if symbol >= 0 else -1
                    return 0 if state < 0
            learner.machine.answers[state]
