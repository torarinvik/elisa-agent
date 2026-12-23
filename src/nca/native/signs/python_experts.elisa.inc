"""
Experts as a Python caller holds them, each a pair of its leading parts and a list of its ways' other parts, every one of
these with how many values the expert's ways holding it give, and beliefs in parts by a dictionary.
"""
include "./numbering.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64

# The experts as one case, the beliefs in their parts and the first way of each expert.
struct HeldExperts:
    cases: mutable SignCases
    beliefs: mutable darray[f64]
    firsts: mutable darray[i64]

# What says how much parts are believed: a dictionary, what one that is not there is left with, and the parts' numbers.
struct HeldTable:
    beliefs: py::Object
    unseen: f64
    numbers: py::Object

module PythonWays:
    private:
        def belief(table: HeldTable, part: py::Object) -> f64 error[NumberingError]:
            if PyDict_GetItemWithError(table.beliefs, part) is held:
                belief: f64 = PyFloat_AsDouble(held)
                raise NumberingError.Raised if PyErr_Occurred() != null
                return belief
            raise NumberingError.Raised if PyErr_Occurred() != null
            table.unseen

        # The number of a part, whose belief is looked up when it is met first.
        def part_number(experts: mutable HeldExperts&, table: HeldTable, part: py::Object) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            number: i64 = try PythonValues::value_number(part, table.numbers, experts.beliefs.count.i64())
            if number == experts.beliefs.count.i64():
                experts.beliefs.push(try belief(table, part))
            number

        def add_way(experts: mutable HeldExperts&, table: HeldTable, rest: py::Object, expert: i64) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for at in 0..<PyTuple_Size(rest) |experts|:
                pair: py::Object = try PythonValues::item(rest, at)
                experts.cases.rests.values.push(try part_number(experts, table, (try PythonValues::item(pair, 0))))
                experts.cases.rests.values.push(try PythonValues::whole(try PythonValues::item(pair, 1)))
            experts.cases.rests.ends.push(experts.cases.rests.values.count.i64())
            experts.cases.members.values.push(experts.cases.experts.count.i64())
            experts.cases.experts.push(expert)

        def add_expert(experts: mutable HeldExperts&, table: HeldTable, expert: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            _ = |experts|
                leading: py::Object = try PythonValues::item(expert, 0)
                for at in 0..<PyTuple_Size(leading) |experts|:
                    experts.cases.leading.values.push(try part_number(experts, table, (try PythonValues::item(leading, at))))
            experts.cases.leading.ends.push(experts.cases.leading.values.count.i64())
            experts.firsts.push(experts.cases.experts.count.i64())
            _ = |experts|
                rests: py::Object = try PythonValues::item(expert, 1)
                for at in 0..<PyList_Size(rests).i64() |experts|:
                    try add_way(experts, table, (try PythonCalls::listed(rests, at)), experts.firsts.count.i64() - 1)
            experts.cases.members.ends.push(experts.cases.members.values.count.i64())
            experts.cases.kept.push(true)

        def read(given: py::Object, table: HeldTable) -> HeldExperts error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            experts: mutable HeldExperts =
                for at in 0..<PyList_Size(given).i64() |experts: HeldExperts = HeldExperts{cases: SignCase::empty(), beliefs: [], firsts: []}| -> experts:
                    try add_expert(&experts, table, (try PythonCalls::listed(given, at)))
            experts.cases.ends.push(experts.cases.experts.count.i64())
            experts.cases.expert_ends.push(experts.cases.kept.count.i64())
            experts

        # The way that a place, a pair of an expert and a way of it, stands for, or -1 for none.
        def way_at(experts: HeldExperts&, place: py::Object) -> i64 error[NumberingError] can[Abort.Panic]:
            return -1 if Py_IsNone(place) != 0
            expert: i64 = try PythonValues::whole(try PythonValues::item(place, 0))
            way: i64 = try PythonValues::whole(try PythonValues::item(place, 1))
            raise NumberingError.Malformed if expert < 0 or expert >= experts.firsts.count.i64() or way < 0 or way >= Rows::size(&experts.cases.members, expert)
            experts.firsts[expert] + way

    public:
        # The belief in each way placed, 0 for one that is not.
        def weighed(given: py::Object, places: py::Object, beliefs: py::Object, unseen: f64, numbers: py::Object) -> darray[f64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            experts: HeldExperts = try read(given, HeldTable{beliefs: beliefs, unseen: unseen, numbers: numbers})
            weights: darray[f64] = Weighing::weights(&experts.cases, 0, experts.beliefs[:], false)
            for at in 0..<PyList_Size(places).i64() |row: darray[f64] = []| -> row:
                way: i64 = try way_at(&experts, (try PythonCalls::listed(places, at)))
                row.push(weights[way] if way >= 0 else 0.0)

        # For each way placed and each of its parts that does not lead, what the way would be believed were that part sure.
        def sure(given: py::Object, places: py::Object, beliefs: py::Object, unseen: f64, numbers: py::Object) -> darray[f64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            experts: HeldExperts = try read(given, HeldTable{beliefs: beliefs, unseen: unseen, numbers: numbers})
            for at in 0..<PyList_Size(places).i64() |row: darray[f64] = []| -> row:
                way: i64 = try way_at(&experts, (try PythonCalls::listed(places, at)))
                raise NumberingError.Malformed if way < 0
                rest: view[i64] = Rows::row(&experts.cases.rests, way)
                for place in 0..<rest.len / 2 |row|:
                    row.push(Weighing::sure(&experts.cases, way, rest[2 * place], experts.beliefs[:]))

        # The product of the beliefs in the parts of a way.
        def believed(way: py::Object, beliefs: py::Object, unseen: f64) -> f64 error[NumberingError]:
            table: HeldTable = HeldTable{beliefs: beliefs, unseen: unseen, numbers: beliefs}
            for at in 0..<PyTuple_Size(way) |product: f64 = 1.0| -> product:
                product <- product * (try belief(table, (try PythonValues::item(way, at))))

module GatheredWays:
    public:
        # The experts of the ways of a case, one after another: how many leading parts and which, and how many ways and for
        # each how many numbers it has: every other part with how many values the expert's ways holding it give.
        def experts(cases: SignCases&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for expert in 0..<cases.kept.count.i64() |row: darray[i64] = []| -> row:
                row.push(Rows::size(&cases.leading, expert))
                row.extend(Rows::row(&cases.leading, expert))
                row.push(Rows::size(&cases.members, expert))
                for way in Rows::row(&cases.members, expert) |row|:
                    row.push(Rows::size(&cases.rests, way))
                    row.extend(Rows::row(&cases.rests, way))

        # For each way its expert and its place there, or -1 for both where it gives no value.
        def places(cases: SignCases&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for expert in cases.experts |row: darray[i64] = [], met: darray[i64] = [0 for _ in cases.kept]| -> row:
                row.push(expert)
                row.push(met[expert] if expert >= 0 else -1)
                continue if expert < 0
                met[expert] <- met[expert] + 1
