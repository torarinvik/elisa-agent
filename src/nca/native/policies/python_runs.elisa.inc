"""
Runs of refining and open items as a Python caller holds them, read for the policies.
"""
include "../public/decoding/stopping_rules.elisa"
include "../credit/values.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PySequence_Size(value: py::Object) -> isize
extern PySequence_GetItem(value: py::Object, place: isize) -> py::Object?
extern PyObject_GetItem(value: py::Object, key: py::Object) -> py::Object?
extern PyObject_GetAttr(value: py::Object, name: py::Object) -> py::Object?

struct OpenItems:
    numbers: mutable darray[i64]
    charges: mutable darray[f64]
    costs: mutable darray[f64]

# The open items of a Python caller, who has a charge for each, its steps with their costs and how many of these it took.
module PythonItems:
    private:
        def at(values: py::Object, place: i64) -> py::Object error[NumberingError]:
            get PySequence_GetItem(values, place.isize()) else raise NumberingError.Raised

        def count(values: py::Object) -> i64 error[NumberingError]:
            size: i64 = PySequence_Size(values).i64()
            raise NumberingError.Raised if size < 0
            size

        def real(value: py::Object) -> f64 error[NumberingError]:
            number: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if number == -1.0 and PyErr_Occurred() != null
            number

        def charge(charges: py::Object, item: py::Object) -> f64 error[NumberingError]:
            value: py::Object = get PyObject_GetItem(charges, item) else raise NumberingError.Raised
            defer block:
                Py_DecRef(value)
            try real(value)

        def level(levels: py::Object, item: i64) -> i64 error[NumberingError]:
            value: py::Object = try at(levels, item)
            defer block:
                Py_DecRef(value)
            try PythonValues::whole(value)

        # What the step after so many costs.
        def step_cost(steps: py::Object, level: i64, name: py::Object) -> f64 error[NumberingError]:
            step: py::Object = try at(steps, level + 1)
            defer block:
                Py_DecRef(step)
            cost: py::Object = get PyObject_GetAttr(step, name) else raise NumberingError.Raised
            defer block:
                Py_DecRef(cost)
            try real(cost)

        def next_cost(ladders: py::Object, levels: py::Object, item: i64, name: py::Object) -> f64 error[NumberingError]:
            steps: py::Object = try at(ladders, item)
            defer block:
                Py_DecRef(steps)
            try step_cost(steps, (try level(levels, item)), name)

        def add(open: py::Object, place: i64, charges: py::Object, ladders: py::Object, levels: py::Object, name: py::Object, items: mutable OpenItems&) -> void error[NumberingError] can[Memory.Allocate]:
            item: py::Object = try at(open, place)
            defer block:
                Py_DecRef(item)
            number: i64 = try PythonValues::whole(item)
            items.numbers.push(number)
            items.charges.push(try charge(charges, item))
            items.costs.push(try next_cost(ladders, levels, number, name))

    public:
        # The first item with the most charge for the cost of its next step, or -1 where a charge or a cost cannot be.
        def chosen(open: py::Object, charges: py::Object, ladders: py::Object, levels: py::Object, name: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            items: mutable OpenItems = OpenItems{numbers: [], charges: [], costs: []}
            _ = |items|
                for place in 0..<(try count(open)) |items|:
                    try add(open, place, charges, ladders, levels, name, &items)
            catch RefiningOrder::chosen(items.charges[:], items.costs[:]):
                place: items.numbers[place]
                error _: -1

# Runs of refining as tuples of a Python caller's.
module PythonRuns:
    private:
        # A tuple of what a sequence holds, which is the caller's to let go.
        def items(values: py::Object) -> py::Object error[NumberingError]:
            get PySequence_Tuple(values) else raise NumberingError.Raised

        def real_at(values: py::Object, place: isize) -> f64 error[NumberingError]:
            value: f64 = PyFloat_AsDouble(try PythonValues::item(values, place))
            raise NumberingError.Raised if value == -1.0 and PyErr_Occurred() != null
            value

        # A bound, the charge of the items that are open and a cost.
        def state_of(state: py::Object) -> RefiningState error[NumberingError]:
            bound: f64 = try real_at(state, 0)
            open_charge: f64 = try real_at(state, 1)
            RefiningState{bound: bound, open_charge: open_charge, cost: (try real_at(state, 2))}

        # Learns by a run: its states, whether it answered, and what it cost.
        def learn_run(rule: mutable StoppingRule&, run: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            answered: f64 = try real_at(run, 1)
            cost: f64 = try real_at(run, 2)
            states: py::Object = try items(try PythonValues::item(run, 0))
            defer block:
                Py_DecRef(states)
            for at in 0..<PyTuple_Size(states) |rule|:
                Stopping::learn(rule, (try state_of(try PythonValues::item(states, at))), answered, cost)

    public:
        def learn(rule: mutable StoppingRule&, runs: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyTuple_Size(runs) |rule|:
                run: py::Object = try items(try PythonValues::item(runs, at))
                defer block:
                    Py_DecRef(run)
                try learn_run(rule, run)

        def stops(rule: StoppingRule&, state: py::Object) -> bool error[NumberingError] can[Abort.Panic]:
            Stopping::stops(rule, (try state_of(state)))
