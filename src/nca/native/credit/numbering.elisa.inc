"""
Proposals of a Python caller as numbers. A dictionary holds the number of each way named before; the values written in one
case are numbered here, equal ones alike, and those with the later text have the larger number where it matters.
"""
include "./taking.elisa.inc"
include "./values.elisa.inc"

# What is proposed for a case, as `Cases::add` takes it, and the number of its right value.
struct NumberedCase:
    proposals: darray[i64]
    right: i64

# A caller's function that proposes ways, the numbers of its places and ways, and what numbers those that have none.
struct ProposingCaller:
    propose: py::Object
    places: py::Object
    ways: py::Object
    number_place: fn(py::Object) -> i64
    name_ways: fn(py::Object) -> i64

module Proposals:
    private:
        # The number of a right value that nothing proposed writes.
        const Unwritten: i64 = -2

        # A proposal's way, or `Unnumbered`, its value, and how many times it was borne out. The text of a new value is added
        # to `texts` where values are ordered.
        def read(proposal: py::Object, ways: py::Object, known: py::Object, texts: py::Object, ordered: bool, values: i64) -> (way: i64, value: i64, borne: i64) error[NumberingError]:
            parts: py::Object = get PySequence_Tuple(proposal) else raise NumberingError.Raised
            defer block:
                Py_DecRef(parts)
            size: isize = PyTuple_Size(parts)
            raise NumberingError.Malformed if size < 2
            way: i64 = try PythonValues::number_held(ways, (try PythonValues::item(parts, 0)))
            value: i64 = try PythonValues::value_number((try PythonValues::item(parts, 1)), known, values)
            _ =
                if ordered and value == values:
                    try PythonValues::append_text(texts, (try PythonValues::item(parts, 1)))
            (way, value, (try PythonValues::whole(try PythonValues::item(parts, 2))) if size > 2 else 0)

        # The proposals in numbers, or none where a way has no number.
        def numbered(proposals: py::Object, ways: py::Object, known: py::Object, texts: py::Object, ordered: bool) -> darray[i64]? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<PyTuple_Size(proposals) |row: darray[i64] = [], values: i64 = 0| -> row:
                way, value, borne = try read((try PythonValues::item(proposals, place)), ways, known, texts, ordered, values)
                return null if way == PythonValues::Unnumbered
                row.push(way)
                row.push(value)
                row.push(borne)
                values <- values + 1 if value == values else values

        # The number of the right value among those written, or `Nothing` for `None` where no way is proposed.
        def right_number(right: py::Object?, known: py::Object, proposals: usize) -> i64 error[NumberingError]:
            if right is value:
                _ =
                    number: i64 = try PythonValues::number_held(known, value)
                    return number if number != PythonValues::Unnumbered
                return Cases::Nothing if proposals == 0 and Py_IsNone(value) != 0
            Unwritten

        # Reads what a caller proposes for a case.
        def case_numbers(found: py::Object, right: py::Object?, ways: py::Object, ordered: bool) -> NumberedCase? error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            proposals: py::Object = get PySequence_Tuple(found) else raise NumberingError.Raised
            defer block:
                Py_DecRef(proposals)
            known: py::Object = get PyDict_New() else raise NumberingError.Raised
            defer block:
                Py_DecRef(known)
            texts: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(texts)
            row: darray[i64] = get (try numbered(proposals, ways, known, texts, ordered)) else return null
            value: i64 = try right_number(right, known, row.count)
            return NumberedCase{proposals: row, right: value} if not ordered
            order: darray[i64] = try PythonValues::ranks(texts)
            NumberedCase{proposals: [order[number] if at % 3 == 1 else number for at, number in row.enumerate()], right: order[value] if value >= 0 else value}

        def add_numbered(cases: mutable CaseTable&, place: i64, right: py::Object?, found: py::Object, ways: py::Object, ordered: bool) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            _ = |cases|
                one: NumberedCase = get (try case_numbers(found, right, ways, ordered)) else return false
                Cases::add(cases, place, one.right, one.proposals[:])
            true

        # Asks the caller for the ways of a case, which is a place, what was met there and the right value.
        def add_case(cases: mutable CaseTable&, one: py::Object, caller: ProposingCaller, ordered: bool) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            parts: py::Object = get PySequence_Tuple(one) else raise NumberingError.Raised
            defer block:
                Py_DecRef(parts)
            raise NumberingError.Malformed if PyTuple_Size(parts) != 3
            asked: py::Object = get PyTuple_GetSlice(parts, 0, 2) else raise NumberingError.Raised
            defer block:
                Py_DecRef(asked)
            given: py::Object = get PyObject_CallObject(caller.propose, asked) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            found: py::Object = get PySequence_Tuple(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(found)
            place: i64 = try PythonValues::number_of(caller.places, (try PythonValues::item(parts, 0)), caller.number_place)
            return if try add_numbered(cases, place, (try PythonValues::item(parts, 2)), found, caller.ways, ordered)
            _ =
                named: i64 = caller.name_ways(found)
                raise NumberingError.Raised if PyErr_Occurred() != null
                raise NumberingError.Malformed if named < 0
            raise NumberingError.Malformed if not try add_numbered(cases, place, (try PythonValues::item(parts, 2)), found, caller.ways, ordered)

    public:
        # Adds a list of cases with the ways that the caller proposes for them. With `ordered` the numbers of values decide
        # between those believed alike.
        def add_cases(cases: mutable CaseTable&, given: py::Object, caller: ProposingCaller, ordered: bool) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<PyList_Size(given) |cases|:
                one: py::Object = get PyList_GetItem(given, place) else raise NumberingError.Raised
                try add_case(cases, one, caller, ordered)

        # The first of the proposals that write the value believed most, -1 where nothing is proposed, or -2 where the place
        # or a way has no number yet.
        def written(learner: CreditLearner&, home: py::Object, found: py::Object, places: py::Object, ways: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            place: i64 = try PythonValues::number_held(places, home)
            return -2 if place == PythonValues::Unnumbered
            raise NumberingError.Malformed if place < 0 or place >= Places::count(&learner.names)
            cases: mutable CaseTable = Cases::empty()
            return -2 if not try add_numbered(&cases, place, null, found, ways, true)
            CreditLearning::written(learner, place, cases.proposals.values[:])
