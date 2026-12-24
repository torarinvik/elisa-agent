"""What the functions of a Python caller say of causal worlds, over values that nobody listed beforehand."""
include "./python_mechanisms.elisa.inc"
include "../public/beliefs/causal_worlds.elisa"

# What a caller has, a tuple of each with an entry for every variable.
struct WorldsHeld:
    # Tuples as `MechanismHeld` says.
    mechanisms: py::Object
    # The values met so far, and a dictionary with the number of each.
    values: py::Object
    numbers: py::Object

# A question of a caller about a variable. What was seen and what is made so are tuples of pairs of a variable's number and a value.
struct WorldsAsked:
    variable: i64
    seen: py::Object
    settings: py::Object
    # Whether the settings hold only in what is asked about the worlds seen, and not in what was seen of them.
    otherwise: bool

extern PyFloat_FromDouble(value: f64) -> py::Object?

module PythonWorlds:
    private:
        def numbered(held: WorldsHeld, variable: isize, value: py::Object) -> i64 error[NumberingError]:
            try PythonCalls::numbered(value, try PythonValues::item(held.numbers, variable), try PythonValues::item(held.values, variable))

        # The values that the parents of a variable have, as the caller's function takes them.
        def given(held: WorldsHeld, variable: isize, parents: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            named: py::Object = try MechanismParts::part(held.mechanisms, variable, MechanismHeld.Parents)
            given: py::Object = get PyTuple_New(parents.len.isize()) else raise NumberingError.Raised
            for place, number in parents.enumerate():
                value: py::Object =
                    parent: i64 = try PythonValues::whole(try PythonValues::item(named, place.isize()))
                    try PythonCalls::listed(try PythonValues::item(held.values, parent.isize()), number)
                Py_IncRef(value)
                raise NumberingError.Raised if PyTuple_SetItem(given, place.isize(), value) != 0
            given

        def number_made(held: WorldsHeld, variable: isize, parents: view[i64], noise: i64) -> i64 error[NumberingError] can[Abort.Panic]:
            made: py::Object =
                values: py::Object = try given(held, variable, parents)
                defer block:
                    Py_DecRef(values)
                noises: py::Object = try MechanismParts::part(held.mechanisms, variable, MechanismHeld.Noises)
                try PythonCalls::called(try MechanismParts::part(held.mechanisms, variable, MechanismHeld.Make), values, try PythonValues::item(noises, noise.isize()))
            defer block:
                Py_DecRef(made)
            try numbered(held, variable, made)

        handler static CalledWorlds(held: WorldsHeld) for WorldMechanism:
            def value(variable: i64, parents: view[i64], noise: i64) -> i64?:
                catch number_made(held, variable.isize(), parents, noise):
                    number: number
                    error _: null

        def shape_of(held: WorldsHeld) -> CausalShape error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for variable in 0..<PyTuple_Size(held.mechanisms) |variables: mutable darray[CausalNoise] = []| -> CausalShape{variables: variables}:
                variables.push(CausalNoise{parents: try MechanismParts::parents(held.mechanisms, variable), noise: try MechanismParts::chances(held.mechanisms, variable)})

        # What pairs of a variable's number and a value say.
        def said(held: WorldsHeld, pairs: py::Object) -> darray[VariableValue] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<PyTuple_Size(pairs) |said: mutable darray[VariableValue] = []| -> said:
                pair: py::Object = try PythonValues::item(pairs, place)
                variable: i64 = try PythonValues::whole(try PythonValues::item(pair, 0))
                said.push(VariableValue{variable: variable, value: try numbered(held, variable.isize(), try PythonValues::item(pair, 1))})

        def asked(held: WorldsHeld, question: WorldsAsked) -> darray[ValueChance] error[NumberingError, WorldError] can[Memory.Allocate, Abort.Panic]:
            shape: CausalShape = try shape_of(held)
            seen: darray[VariableValue] = try said(held, question.seen)
            settings: darray[VariableValue] = try said(held, question.settings)
            can WorldMechanism with CalledWorlds(held):
                return (try CausalWorlds::would_have_been(&shape, question.variable, seen[:], settings[:])) if question.otherwise else (try CausalWorlds::done(&shape, question.variable, settings[:], seen[:]))

        # Puts the chance of each value into a dictionary.
        def spelled(values: py::Object, chances: view[ValueChance], found: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            for one in chances:
                chance: py::Object = get PyFloat_FromDouble(one.chance) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(chance)
                raise NumberingError.Raised if PyDict_SetItem(found, try PythonCalls::listed(values, one.value), chance) != 0

        # A tuple with an empty list, or an empty dictionary, for each of so many variables.
        def empties(count: isize, lists: bool) -> py::Object error[NumberingError]:
            empties: py::Object = get PyTuple_New(count) else raise NumberingError.Raised
            for place in 0..<count:
                empty: py::Object =
                    if lists:
                        get PyList_New(0) else raise NumberingError.Raised
                    else:
                        get PyDict_New() else raise NumberingError.Raised
                raise NumberingError.Raised if PyTuple_SetItem(empties, place, empty) != 0
            empties

        def answered(held: WorldsHeld, question: WorldsAsked, refusal: py::Object, found: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            catch asked(held, question):
                chances: try spelled(try PythonValues::item(held.values, question.variable.isize()), chances[:], found)
                error _:
                    if PyErr_Occurred() == null:
                        try PythonRefusals::refuse(refusal)
                    raise NumberingError.Raised

        # Every variable's value where each has the only noise that the caller gives it.
        def made_alone(held: WorldsHeld, settings: py::Object) -> darray[i64] error[NumberingError, WorldError] can[Memory.Allocate, Abort.Panic]:
            shape: CausalShape = try shape_of(held)
            fixed: darray[VariableValue] = try said(held, settings)
            noises: darray[i64] = [0 for _ in shape.variables]
            can WorldMechanism with CalledWorlds(held):
                return try CausalWorlds::made(&shape, noises[:], fixed[:])

        # Appends the values of these numbers to a list.
        def appended(held: WorldsHeld, numbers: view[i64], found: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            for variable, number in numbers.enumerate():
                raise NumberingError.Raised if PyList_Append(found, try PythonCalls::listed(try PythonValues::item(held.values, variable.isize()), number)) != 0

    public:
        # The worlds of the caller's mechanisms that have a chance, as `CausalWorlds::worlds` gives them.
        def worlds(mechanisms: py::Object, first: i64, most: i64) -> WeighedWorlds error[NumberingError, WorldError] can[Memory.Allocate, Abort.Panic]:
            raise WorldError.Noise if first < 0 or most < 0
            shape: CausalShape = try shape_of(WorldsHeld{mechanisms: mechanisms, values: mechanisms, numbers: mechanisms})
            try CausalWorlds::worlds(&shape, first, most)

        # Appends every variable's value to a list, where each mechanism has only the noise that it is to have and `settings` are
        # made so. `refusal` is raised where the mechanisms make no world.
        def made(mechanisms: py::Object, settings: py::Object, refusal: py::Object, found: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            values: py::Object = try empties(PyTuple_Size(mechanisms), true)
            defer block:
                Py_DecRef(values)
            numbers: py::Object = try empties(PyTuple_Size(mechanisms), false)
            defer block:
                Py_DecRef(numbers)
            held: WorldsHeld = WorldsHeld{mechanisms: mechanisms, values: values, numbers: numbers}
            catch made_alone(held, settings):
                made: try appended(held, made[:], found)
                error _:
                    if PyErr_Occurred() == null:
                        try PythonRefusals::refuse(refusal)
                    raise NumberingError.Raised

        # Puts the values that have a chance in answer to a question into a dictionary, each with its chance. `refusal` is raised
        # where what was seen has none.
        def answer(mechanisms: py::Object, question: WorldsAsked, refusal: py::Object, found: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            values: py::Object = try empties(PyTuple_Size(mechanisms), true)
            defer block:
                Py_DecRef(values)
            numbers: py::Object = try empties(PyTuple_Size(mechanisms), false)
            defer block:
                Py_DecRef(numbers)
            try answered(WorldsHeld{mechanisms: mechanisms, values: values, numbers: numbers}, question, refusal, found)
