"""A Python caller who has experts proposed for regions: its cases, its experts and those who propose more."""
include "./proposing.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyObject_GetAttr(value: py::Object, name: py::Object) -> py::Object?
extern Py_Is(first: py::Object, second: py::Object) -> i32

# What the tuple of a caller holds who has experts proposed.
const enum RegionHeld of i64:
    # A function of an expert and the inputs of a case, and one of an answer and a target.
    Invoke = 0
    Correct = 1
    # The feature, a dictionary of the numbers of what it says, and the cases as tuples of inputs.
    Feature = 2
    Regions = 3
    Inputs = 4
    # The cases and their targets as they are given to those who propose, tuples.
    Rows = 5
    Targets = 6
    Propose = 7
    Refine = 8
    # The experts by their numbers and the proposals they came with, lists.
    Experts = 9
    Proposals = 10
    # The names of attributes that are read, and the contract of the expert in use.
    Names = 11
    Contract = 12

module PythonRegions:
    private:
        def held(caller: py::Object, place: RegionHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        # An attribute by the place of its name, which is the caller's to let go.
        def attribute(caller: py::Object, value: py::Object, place: isize) -> py::Object error[NumberingError]:
            names: py::Object = try held(caller, RegionHeld.Names)
            get PyObject_GetAttr(value, (try PythonValues::item(names, place))) else raise NumberingError.Raised

        # What an expert says of a case.
        def answer(caller: py::Object, expert: py::Object, row: i64) -> py::Object error[NumberingError]:
            invoke: py::Object = try held(caller, RegionHeld.Invoke)
            inputs: py::Object = try held(caller, RegionHeld.Inputs)
            case: py::Object = try PythonValues::item(inputs, row.isize())
            try PythonCalls::said(invoke, expert, case)

        # A tuple of some of a tuple's values.
        def chosen(values: py::Object, places: view[i64]) -> py::Object error[NumberingError]:
            made: py::Object = get PyTuple_New(places.len.isize()) else raise NumberingError.Raised
            for at, place in places.enumerate():
                value: py::Object = try PythonValues::item(values, place.isize())
                Py_IncRef(value)
                raise NumberingError.Raised if PyTuple_SetItem(made, at.isize(), value) != 0
            made

        # Keeps what was proposed, and says how many experts there are beside the one in use.
        def kept(caller: py::Object, given: py::Object) -> i64 error[NumberingError]:
            proposals: py::Object = get PySequence_Tuple(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(proposals)
            experts: py::Object = try held(caller, RegionHeld.Experts)
            for at in 0..<PyTuple_Size(proposals):
                proposal: py::Object = try PythonValues::item(proposals, at)
                raise NumberingError.Raised if PyList_Append((try held(caller, RegionHeld.Proposals)), proposal) != 0
                try PythonCalls::append_new(experts, (try attribute(caller, proposal, 0)))
            PyList_Size(experts).i64() - 1

        def cost(caller: py::Object, manifest: py::Object) -> f64 error[NumberingError]:
            value: py::Object = try attribute(caller, manifest, 2)
            defer block:
                Py_DecRef(value)
            number: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if PyErr_Occurred() != null
            number

        def fits(caller: py::Object, manifest: py::Object) -> bool error[NumberingError]:
            contract: py::Object = try attribute(caller, manifest, 3)
            defer block:
                Py_DecRef(contract)
            told: py::Object = try PythonCalls::equality(contract, (try held(caller, RegionHeld.Contract)))
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

    public:
        def region(caller: py::Object, row: i64) -> i64 error[NumberingError]:
            given: py::Object = try answer(caller, (try held(caller, RegionHeld.Feature)), row)
            defer block:
                Py_DecRef(given)
            numbers: py::Object = try held(caller, RegionHeld.Regions)
            try PythonValues::value_number(given, numbers, PyDict_Size(numbers).i64())

        def right(caller: py::Object, expert: i64, row: i64) -> i64 error[NumberingError]:
            experts: py::Object = try held(caller, RegionHeld.Experts)
            given: py::Object = try answer(caller, (try PythonCalls::listed(experts, expert)), row)
            defer block:
                Py_DecRef(given)
            targets: py::Object = try held(caller, RegionHeld.Targets)
            target: py::Object = try PythonValues::item(targets, row.isize())
            told: py::Object = try PythonCalls::called((try held(caller, RegionHeld.Correct)), given, target)
            defer block:
                Py_DecRef(told)
            1 if (try PythonCalls::truth(told)) else 0

        # Has experts proposed for some cases, or an expert refined on them where it is not negative.
        def propose(caller: py::Object, expert: i64, rows: view[i64]) -> i64 error[NumberingError]:
            cases: py::Object = try chosen((try held(caller, RegionHeld.Rows)), rows)
            defer block:
                Py_DecRef(cases)
            targets: py::Object = try chosen((try held(caller, RegionHeld.Targets)), rows)
            defer block:
                Py_DecRef(targets)
            given: py::Object =
                if expert < 0:
                    try PythonCalls::called((try held(caller, RegionHeld.Propose)), cases, targets)
                else:
                    pair: py::Object = try PythonCalls::pair(cases, targets)
                    defer block:
                        Py_DecRef(pair)
                    experts: py::Object = try held(caller, RegionHeld.Experts)
                    try PythonCalls::said((try held(caller, RegionHeld.Refine)), (try PythonCalls::listed(experts, expert)), pair)
            defer block:
                Py_DecRef(given)
            try kept(caller, given)

        def describe(caller: py::Object, expert: i64, output: mutable f64&) -> i64 error[NumberingError]:
            experts: py::Object = try held(caller, RegionHeld.Experts)
            described: py::Object = try PythonCalls::listed(experts, expert)
            manifest: py::Object = try attribute(caller, described, 1)
            defer block:
                Py_DecRef(manifest)
            return 2 if not try fits(caller, manifest)
            output <- try cost(caller, manifest)
            1 if Py_Is(described, (try PythonCalls::listed(experts, 0))) == 0 else 0

handler static AskedRegions(caller: py::Object) for RegionCaller:
    def region(row: i64) -> i64:
        catch PythonRegions::region(caller, row):
            number: number
            error _: -1

    def right(expert: i64, row: i64) -> i64:
        catch PythonRegions::right(caller, expert, row):
            told: told
            error _: -1

    def propose(rows: view[i64]) -> i64:
        catch PythonRegions::propose(caller, -1, rows):
            count: count
            error _: -1

    def refine(expert: i64, rows: view[i64]) -> i64:
        catch PythonRegions::propose(caller, expert, rows):
            count: count
            error _: -1

    def describe(expert: i64, cost: mutable f64&) -> i64:
        catch PythonRegions::describe(caller, expert, cost):
            answer: answer
            error _: -1
