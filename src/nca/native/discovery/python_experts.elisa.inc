"""
Features and experts of a Python caller, asked here about its cases, and what they say as numbers.

`invoke` is the caller's function of an expert and the inputs of a case, which come as a tuple.
"""
include "./trees.elisa.inc"
include "./corrections.elisa.inc"
include "./selecting.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyObject_GetAttr(value: py::Object, name: py::Object) -> py::Object?
extern PyDict_Contains(value: py::Object, key: py::Object) -> i32

# What the tuple of a caller holds who has a tree grown.
const enum GrowingHeld of i64:
    # The features, a list that may grow, their costs, and the cases, each a tuple of inputs.
    Features = 0
    Costs = 1
    Cases = 2
    # For each feature a list of what it said and a dictionary of the numbers of these.
    Columns = 3
    Numbers = 4
    Invoke = 5
    # What proposes features for a list of the numbers of cases and says how many there are then.
    Propose = 6

# What the tuple of a caller holds who has experts compared.
const enum SelectingHeld of i64:
    # The expert in use and those proposed, the cases and their labels: tuples.
    Experts = 0
    Rows = 1
    Labels = 2
    Invoke = 3
    # What says whether an answer is right for a label.
    Correct = 4

module PythonExperts:
    public:
        def held(caller: py::Object, place: i64) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.isize())

        # What an expert says of a case, which is the caller's to let go.
        def said(invoke: py::Object, expert: py::Object, inputs: py::Object) -> py::Object error[NumberingError]:
            arguments: py::Object = get PyTuple_New(PyTuple_Size(inputs) + 1) else raise NumberingError.Raised
            defer block:
                Py_DecRef(arguments)
            Py_IncRef(expert)
            raise NumberingError.Raised if PyTuple_SetItem(arguments, 0, expert) != 0
            for at in 0..<PyTuple_Size(inputs):
                input: py::Object = try PythonValues::item(inputs, at)
                Py_IncRef(input)
                raise NumberingError.Raised if PyTuple_SetItem(arguments, at + 1, input) != 0
            get PyObject_CallObject(invoke, arguments) else raise NumberingError.Raised

        # Adds what an expert says of each case to a list.
        def ask(invoke: py::Object, expert: py::Object, cases: py::Object, answers: py::Object) -> void error[NumberingError]:
            for at in 0..<PyTuple_Size(cases):
                try PythonCalls::append_new(answers, (try said(invoke, expert, (try PythonValues::item(cases, at)))))

        def value(caller: py::Object, feature: i64, case: i64) -> i64 error[NumberingError]:
            given: py::Object = try said((try held(caller, GrowingHeld.Invoke.i64())), (try PythonCalls::listed((try held(caller, GrowingHeld.Features.i64())), feature)), (try PythonValues::item((try held(caller, GrowingHeld.Cases.i64())), case.isize())))
            defer block:
                Py_DecRef(given)
            raise NumberingError.Raised if PyList_Append((try PythonCalls::listed((try held(caller, GrowingHeld.Columns.i64())), feature)), given) != 0
            numbers: py::Object = try PythonCalls::listed((try held(caller, GrowingHeld.Numbers.i64())), feature)
            try PythonValues::value_number(given, numbers, PyDict_Size(numbers).i64())

        def propose(caller: py::Object, cases: view[i64]) -> i64 error[NumberingError]:
            places: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(places)
            for case in cases:
                number: py::Object = get PyLong_FromLongLong(case) else raise NumberingError.Raised
                try PythonCalls::append_new(places, number)
            count: py::Object = get PyObject_CallOneArg((try held(caller, GrowingHeld.Propose.i64())), places) else raise NumberingError.Raised
            defer block:
                Py_DecRef(count)
            try PythonValues::whole(count)

        def cost(caller: py::Object, feature: i64) -> f64 error[NumberingError]:
            cost: f64 = PyFloat_AsDouble(try PythonCalls::listed((try held(caller, GrowingHeld.Costs.i64())), feature))
            raise NumberingError.Raised if PyErr_Occurred() != null
            cost

        # The child of a node for what its feature says of a case, or null where there is none. `names` are those of the
        # node's feature and children.
        def child(invoke: py::Object, features: py::Object, node: py::Object, feature: py::Object, inputs: py::Object, names: py::Object) -> py::Object? error[NumberingError]:
            given: py::Object = try said(invoke, (try PythonValues::item(features, (try PythonValues::whole(feature)).isize())), inputs)
            defer block:
                Py_DecRef(given)
            children: py::Object = get PyObject_GetAttr(node, (try PythonValues::item(names, 1))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(children)
            found: py::Object? = PyDict_GetItemWithError(children, given)
            raise NumberingError.Raised if found == null and PyErr_Occurred() != null
            found

        # The node that a case comes to from `root`, whose tree holds every other.
        def followed(invoke: py::Object, features: py::Object, root: py::Object, inputs: py::Object, names: py::Object) -> py::Object error[NumberingError]:
            reached: py::Object =
                while true |node: py::Object = root| -> node:
                    feature: py::Object = get PyObject_GetAttr(node, (try PythonValues::item(names, 0))) else raise NumberingError.Raised
                    defer block:
                        Py_DecRef(feature)
                    break if Py_IsNone(feature) != 0
                    node <- get (try child(invoke, features, node, feature, inputs, names)) else break
            Py_IncRef(reached)
            reached

        def right(caller: py::Object, expert: i64, case: i64) -> i64 error[NumberingError]:
            answer: py::Object = try said((try held(caller, SelectingHeld.Invoke.i64())), (try PythonValues::item((try held(caller, SelectingHeld.Experts.i64())), expert.isize())), (try PythonValues::item((try held(caller, SelectingHeld.Rows.i64())), case.isize())))
            defer block:
                Py_DecRef(answer)
            told: py::Object = try PythonCalls::called((try held(caller, SelectingHeld.Correct.i64())), answer, (try PythonValues::item((try held(caller, SelectingHeld.Labels.i64())), case.isize())))
            defer block:
                Py_DecRef(told)
            1 if (try PythonCalls::truth(told)) else 0

# What a function raises ends the call.
handler static AskedFeatures(caller: py::Object) for FeatureCaller:
    def value(feature: i64, case: i64) -> i64:
        catch PythonExperts::value(caller, feature, case):
            number: number
            error _: -1

    def propose(cases: view[i64]) -> i64:
        catch PythonExperts::propose(caller, cases):
            count: count
            error _: -1

    def cost(feature: i64) -> f64:
        catch PythonExperts::cost(caller, feature):
            cost: cost
            error _: -1.0

handler static AskedExperts(caller: py::Object) for ExpertJudge:
    def right(expert: i64, case: i64) -> i64:
        catch PythonExperts::right(caller, expert, case):
            told: told
            error _: -1
