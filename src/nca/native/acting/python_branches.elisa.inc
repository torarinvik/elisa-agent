"""
A Python caller's beliefs: mappings from pairs of a world and a state to weights. Dictionaries hold the numbers of the
pairs, the outcomes and the actions, and lists these by number.
"""
include "./branches.elisa.inc"
include "./python_numbers.elisa.inc"

extern PyTuple_New(size: isize) -> py::Object?
extern PyTuple_SetItem(value: py::Object, index: isize, item: py::Object) -> i32

# Labels by number and their numbers.
struct NumberedLabels:
    numbers: py::Object
    labels: py::Object

# What the caller answers: where actions lead, and the value at the horizon or the policy.
struct BranchObjects:
    step: py::Object
    belief: py::Object
    pairs: NumberedLabels
    outcomes: NumberedLabels
    actions: NumberedLabels
    # Python's None, for a plan that does nothing.
    nothing: py::Object

# A belief read from the caller.
struct ReadBelief:
    places: mutable darray[usize]
    weights: mutable darray[f64]

module BranchLabels:
    private:
        def labels(asked: py::Object, place: isize) -> NumberedLabels error[NumberingError]:
            NumberedLabels{numbers: try PythonValues::item(asked, place), labels: try PythonValues::item(asked, place + 1)}

        # A new tuple of two labels.
        def paired(first: py::Object, second: py::Object) -> py::Object error[NumberingError]:
            pair: py::Object = get PyTuple_New(2) else raise NumberingError.Raised
            Py_IncRef(first)
            Py_IncRef(second)
            raise NumberingError.Raised if PyTuple_SetItem(pair, 0, first) != 0 or PyTuple_SetItem(pair, 1, second) != 0
            pair

        def numbered(held: NumberedLabels, label: py::Object) -> i64 error[NumberingError]:
            number: i64 = try PythonValues::value_number(label, held.numbers, PyList_Size(held.labels).i64())
            raise NumberingError.Raised if number == PyList_Size(held.labels).i64() and PyList_Append(held.labels, label) != 0
            number

        def label(held: NumberedLabels, number: i64) -> py::Object error[NumberingError]:
            get PyList_GetItem(held.labels, number.isize()) else raise NumberingError.Raised

        def stepped(asked: BranchObjects, pair: py::Object, act: i64) -> py::Object error[NumberingError]:
            raise NumberingError.Malformed if PyTuple_Size(pair) != 2
            arguments: py::Object[3] = [try PythonValues::item(pair, 0), try PythonValues::item(pair, 1), try label(asked.actions, act)]
            told: py::Object = get PyObject_Vectorcall(asked.step, &arguments[0], 3, null) else raise NumberingError.Raised
            defer block:
                Py_DecRef(told)
            get PySequence_Tuple(told) else raise NumberingError.Raised

    public:
        def of(asked: py::Object) -> BranchObjects error[NumberingError]:
            BranchObjects{step: try PythonValues::item(asked, 0), belief: try PythonValues::item(asked, 1), pairs: try labels(asked, 2), outcomes: try labels(asked, 4), actions: try labels(asked, 6), nothing: try PythonValues::item(asked, 8)}

        def moved(asked: BranchObjects, place: usize, act: usize) -> ShownMove error[NumberingError] can[Abort.Panic]:
            pair: py::Object = try label(asked.pairs, place.i64())
            told: py::Object = try stepped(asked, pair, act.i64())
            defer block:
                Py_DecRef(told)
            raise NumberingError.Malformed if PyTuple_Size(told) != 3
            after: py::Object = try paired((try PythonValues::item(pair, 0)), (try PythonValues::item(told, 0)))
            defer block:
                Py_DecRef(after)
            leads: i64 = try numbered(asked.pairs, after)
            outcome: i64 = try numbered(asked.outcomes, (try PythonValues::item(told, 1)))
            ShownMove{leads: leads.usize(), outcome: outcome.usize(), paid: try PythonNumbers::real(try PythonValues::item(told, 2))}

        # Writes a belief into a dictionary.
        def write(asked: BranchObjects, places: view[usize], weights: view[f64], into: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            for place, number in places.enumerate():
                weight: py::Object = get PyFloat_FromDouble(weights[place]) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(weight)
                raise NumberingError.Raised if PyDict_SetItem(into, (try label(asked.pairs, number.i64())), weight) != 0

        def read(asked: BranchObjects, belief: py::Object) -> ReadBelief error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            items: py::Object = get PyMapping_Items(belief) else raise NumberingError.Raised
            defer block:
                Py_DecRef(items)
            for place in 0..<PyList_Size(items) |read: ReadBelief = ReadBelief{places: [], weights: []}| -> read:
                item: py::Object = get PyList_GetItem(items, place) else raise NumberingError.Raised
                read.places.push((try numbered(asked.pairs, (try PythonValues::item(item, 0)))).usize())
                read.weights.push(try PythonNumbers::real(try PythonValues::item(item, 1)))

        # What the caller's function of a belief answers, a new reference.
        def asked_of(asked: BranchObjects, places: view[usize], weights: view[f64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            given: py::Object = get PyDict_New() else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            try write(asked, places, weights, given)
            get PyObject_CallOneArg(asked.belief, given) else raise NumberingError.Raised

        def horizon(asked: BranchObjects, places: view[usize], weights: view[f64]) -> f64 error[NumberingError] can[Abort.Panic]:
            said: py::Object = try asked_of(asked, places, weights)
            defer block:
                Py_DecRef(said)
            try PythonNumbers::real(said)

        def followed(asked: BranchObjects, places: view[usize], weights: view[f64]) -> i64 error[NumberingError] can[Abort.Panic]:
            act: py::Object = try asked_of(asked, places, weights)
            defer block:
                Py_DecRef(act)
            try numbered(asked.actions, act)

        def action_number(asked: BranchObjects, act: py::Object) -> i64 error[NumberingError]:
            try numbered(asked.actions, act)

        def outcome_number(asked: BranchObjects, outcome: py::Object) -> i64 error[NumberingError]:
            try numbered(asked.outcomes, outcome)

        def outcome(asked: BranchObjects, number: i64) -> py::Object error[NumberingError]:
            try label(asked.outcomes, number)

        def action(asked: BranchObjects, number: i64) -> py::Object error[NumberingError]:
            try label(asked.actions, number)

        # A new tuple of a number and what belongs to it.
        def with_number(number: f64, other: py::Object) -> py::Object error[NumberingError]:
            first: py::Object = get PyFloat_FromDouble(number) else raise NumberingError.Raised
            defer block:
                Py_DecRef(first)
            try paired(first, other)

handler static PythonMoves(asked: BranchObjects) for BranchingWorld:
    def moved(place: usize, action: usize) -> ShownMove error[BranchingError]:
        catch BranchLabels::moved(asked, place, action):
            told: told
            error _: raise BranchingError.Stopped

handler static PythonHorizon(asked: BranchObjects) for BranchingHorizon:
    def worth(places: view[usize], weights: view[f64]) -> f64 error[BranchingError]:
        catch BranchLabels::horizon(asked, places, weights):
            worth: worth
            error _: raise BranchingError.Stopped

handler static PythonPolicy(asked: BranchObjects) for BranchingPolicy:
    def action(places: view[usize], weights: view[f64]) -> usize error[BranchingError]:
        catch BranchLabels::followed(asked, places, weights):
            action: action.usize()
            error _: raise BranchingError.Stopped
