"""
Cases of a Python caller as numbers. Dictionaries hold the numbers of the parts and signs named before, and the caller's
functions number those that have none.
"""
include "./learner.elisa.inc"
include "../credit/values.elisa.inc"

# The numbers of parts and signs, and what numbers a part that has none.
struct SignNumbers:
    parts: py::Object
    signs: py::Object
    number_part: fn(py::Object) -> i64

module SignReading:
    private:
        # A right value that no way gives.
        const Unwritten: i64 = -2

        # The values of one case, by a dictionary of their numbers and a list of their texts.
        struct SaidValues:
            known: py::Object
            texts: py::Object
            ordered: bool

        def add_way(boards: mutable SignBoards&, way: py::Object, numbers: SignNumbers) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            parts: py::Object = get PySequence_Tuple(way) else raise NumberingError.Raised
            defer block:
                Py_DecRef(parts)
            boards.ways.values.extend([try PythonValues::number_of(numbers.parts, (try PythonValues::item(parts, place)), numbers.number_part)
                                       for place in 0..<PyTuple_Size(parts)])
            boards.ways.ends.push(boards.ways.values.count.i64())

        # Adds a way with the number of its value, and gives the value if it is new, or -1; one that gives none is noted.
        def add_proposal(boards: mutable SignBoards&, proposal: py::Object, numbers: SignNumbers, values: SaidValues, count: i64) -> (value: i64, silent: bool) error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            pair: py::Object = get PySequence_Tuple(proposal) else raise NumberingError.Raised
            defer block:
                Py_DecRef(pair)
            raise NumberingError.Malformed if PyTuple_Size(pair) != 2
            try add_way(boards, (try PythonValues::item(pair, 0)), numbers)
            given: py::Object = try PythonValues::item(pair, 1)
            value: i64 = try PythonValues::value_number(given, values.known, count)
            _ =
                if values.ordered and value == count:
                    try PythonValues::append_text(values.texts, given)
            (value, Py_IsNone(given) != 0)

        # The number of the right value among those that the ways give.
        def right_number(right: py::Object?, known: py::Object, none: i64) -> i64 error[NumberingError]:
            if right is value:
                number: i64 = try PythonValues::number_held(known, value)
                return number if number != PythonValues::Unnumbered and number != none
            Unwritten

        # Marks the last ways that give no value, whose number is `none`, and puts the others in order where there is one.
        def order_values(boards: mutable SignBoards&, first: usize, none: i64, order: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            for place in first..<boards.values.count |boards|:
                value: i64 = boards.values[place]
                boards.values[place] <- SignCase::Silent if value == none else order[value] if order.len > 0 else value
            boards.nothing.push(order[none] if none >= 0 and order.len > 0 else none)

        # Reads the ways proposed for a case and its right value.
        def add_found(boards: mutable SignBoards&, found: py::Object, right: py::Object?, numbers: SignNumbers, values: SaidValues) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            proposals: py::Object = get PySequence_Tuple(found) else raise NumberingError.Raised
            defer block:
                Py_DecRef(proposals)
            _ = |boards|
                first: usize = boards.values.count
                none: i64 =
                    for place in 0..<PyTuple_Size(proposals) |boards, count: i64 = 0, none: i64 = -1| -> none:
                        value, silent = try add_proposal(boards, (try PythonValues::item(proposals, place)), numbers, values, count)
                        boards.values.push(value)
                        none <- value if silent else none
                        count <- count + 1 if value == count else count
                boards.right.push(try right_number(right, values.known, none))
                order_values(boards, first, none, (try PythonValues::ranks(values.texts))[:])
            boards.ends.push(boards.values.count.i64())

        def add_ways(boards: mutable SignBoards&, found: py::Object, right: py::Object?, numbers: SignNumbers, ordered: bool) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            known: py::Object = get PyDict_New() else raise NumberingError.Raised
            defer block:
                Py_DecRef(known)
            texts: py::Object = get PyList_New(0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(texts)
            try add_found(boards, found, right, numbers, SaidValues{known: known, texts: texts, ordered: ordered})

        # Adds the signs that a case to learn from shows, each once.
        def add_signs(boards: mutable SignBoards&, shown: py::Object, numbers: SignNumbers, number_sign: fn(py::Object) -> i64) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            signs: py::Object = get PySequence_Tuple(shown) else raise NumberingError.Raised
            defer block:
                Py_DecRef(signs)
            _ = |boards|
                met: mutable NumberMap = NumberMaps::empty()
                for place in 0..<PyTuple_Size(signs) |boards, met|:
                    sign: i64 = try PythonValues::number_of(numbers.signs, (try PythonValues::item(signs, place)), number_sign)
                    continue if NumberMaps::holds(&met, sign)
                    NumberMaps::put(&met, sign, 0)
                    boards.signs.values.push(sign)
            boards.signs.ends.push(boards.signs.values.count.i64())

        # Asks the caller for the ways and the signs of a case, which is what was met and the right value.
        def add_case(boards: mutable SignBoards&, one: py::Object, propose: py::Object, signs: py::Object, numbers: SignNumbers, number_sign: fn(py::Object) -> i64) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            pair: py::Object = get PySequence_Tuple(one) else raise NumberingError.Raised
            defer block:
                Py_DecRef(pair)
            raise NumberingError.Malformed if PyTuple_Size(pair) != 2
            met: py::Object = get PyTuple_GetSlice(pair, 0, 1) else raise NumberingError.Raised
            defer block:
                Py_DecRef(met)
            found: py::Object = get PyObject_CallObject(propose, met) else raise NumberingError.Raised
            defer block:
                Py_DecRef(found)
            try add_ways(boards, found, (try PythonValues::item(pair, 1)), numbers, false)
            shown: py::Object = get PyObject_CallObject(signs, met) else raise NumberingError.Raised
            defer block:
                Py_DecRef(shown)
            try add_signs(boards, shown, numbers, number_sign)

    public:
        # Adds a list of cases with the ways and signs that the caller's functions give.
        def add_cases(boards: mutable SignBoards&, given: py::Object, propose: py::Object, signs: py::Object, numbers: SignNumbers, number_sign: fn(py::Object) -> i64) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<PyList_Size(given) |boards|:
                one: py::Object = get PyList_GetItem(given, place) else raise NumberingError.Raised
                try add_case(boards, one, propose, signs, numbers, number_sign)

        # Adds a case that is asked about. The numbers of values decide between those believed alike, and signs that no
        # case showed are -1.
        def add_asked(boards: mutable SignBoards&, found: py::Object, shown: py::Object, numbers: SignNumbers) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            try add_ways(boards, found, null, numbers, true)
            signs: py::Object = get PySequence_Tuple(shown) else raise NumberingError.Raised
            defer block:
                Py_DecRef(signs)
            for place in 0..<PyTuple_Size(signs) |boards|:
                sign: i64 = try PythonValues::number_held(numbers.signs, (try PythonValues::item(signs, place)))
                boards.signs.values.push(sign if sign != PythonValues::Unnumbered else -1)
            boards.signs.ends.push(boards.signs.values.count.i64())
