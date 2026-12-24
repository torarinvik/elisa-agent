"""Causal models whose mechanisms are functions of a Python caller."""
include "../credit/python_refusals.elisa.inc"
include "../public/beliefs/causal_models.elisa"

struct KeptMechanisms:
    memory: owned region
    model: mutable CausalModel @memory

extern PyFloat_AsDouble(value: py::Object) -> f64

# What a caller has for its variables, a tuple of each with an entry for every variable.
struct MechanismsHeld:
    # Tuples as `MechanismHeld` says.
    mechanisms: py::Object
    # The values, and a dictionary with the number of each.
    values: py::Object
    codes: py::Object
    # The kind of error and the text for a value that is not among those of its variable.
    stray: py::Object

# What the tuple of a mechanism holds.
const enum MechanismHeld of i64:
    # The function that makes a value of the parents' values and a noise.
    Make = 0
    # The numbers of the parents.
    Parents = 1
    # The noises, and the chance of each.
    Noises = 2
    Chances = 3

module MechanismParts:
    public:
        def part(mechanisms: py::Object, variable: isize, place: MechanismHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(try PythonValues::item(mechanisms, variable), place.i64().isize())

        def parents(mechanisms: py::Object, variable: isize) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            parents: py::Object = try part(mechanisms, variable, MechanismHeld.Parents)
            [try PythonValues::whole(try PythonValues::item(parents, place)) for place in 0..<PyTuple_Size(parents)]

        def chances(mechanisms: py::Object, variable: isize) -> darray[f64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            found: darray[f64] =
                chances: py::Object = try part(mechanisms, variable, MechanismHeld.Chances)
                [PyFloat_AsDouble(try PythonValues::item(chances, place)) for place in 0..<PyTuple_Size(chances)]
            raise NumberingError.Raised if PyErr_Occurred() != null
            found

module PythonMechanisms:
    private:
        # Makes the numbers of a variable whose parents are these.
        struct Making:
            held: MechanismsHeld
            variable: isize
            parents: view[i64]

        # The values that a choice of the parents' has, as the caller's function takes them.
        def chosen(making: Making, choice: view[i64]) -> py::Object error[NumberingError] can[Abort.Panic]:
            values: py::Object = get PyTuple_New(choice.len.isize()) else raise NumberingError.Raised
            for place, number in choice.enumerate():
                value: py::Object = try PythonValues::item(try PythonValues::item(making.held.values, making.parents[place].isize()), number.isize())
                Py_IncRef(value)
                raise NumberingError.Raised if PyTuple_SetItem(values, place.isize(), value) != 0
            values

        def number_made(making: Making, choice: view[i64], noise: i64) -> i64 error[NumberingError] can[Abort.Panic]:
            made: py::Object =
                values: py::Object = try chosen(making, choice)
                defer block:
                    Py_DecRef(values)
                noises: py::Object = try MechanismParts::part(making.held.mechanisms, making.variable, MechanismHeld.Noises)
                try PythonCalls::called(try MechanismParts::part(making.held.mechanisms, making.variable, MechanismHeld.Make), values, try PythonValues::item(noises, noise.isize()))
            defer block:
                Py_DecRef(made)
            number: i64 = try PythonValues::number_held(try PythonValues::item(making.held.codes, making.variable), made)
            if number == PythonValues::Unnumbered:
                try PythonRefusals::refuse(making.held.stray)
            number

        # Once a function has raised nothing more is asked, and no number is used.
        handler static CalledMechanism(making: Making) for CausalMechanism:
            def made(parents: view[i64], noise: i64) -> i64:
                return -1 if PyErr_Occurred() != null
                catch number_made(making, parents, noise):
                    number: number
                    error _: -1

        def variable_of(held: MechanismsHeld, variable: isize) -> CausalVariable error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            values: py::Object = try PythonValues::item(held.values, variable)
            CausalVariable{values: PyTuple_Size(values).i64(), parents: try MechanismParts::parents(held.mechanisms, variable), noise: try MechanismParts::chances(held.mechanisms, variable)}

        def with_made(model: CausalModel, held: MechanismsHeld, variable: isize) -> CausalModel error[NumberingError, CausalError] can[Memory.Allocate, Abort.Panic]:
            made: CausalVariable = try variable_of(held, variable)
            parents: darray[i64] = made.parents.clone()
            can CausalMechanism with CalledMechanism(Making{held: held, variable: variable, parents: parents[:]}):
                return try CausalModels::with_mechanism(model, made)

        def all_made(held: MechanismsHeld) -> CausalModel error[NumberingError, CausalError] can[Memory.Allocate, Abort.Panic]:
            for variable in 0..<PyTuple_Size(held.mechanisms) |model: CausalModel = CausalModels::empty()| -> model:
                model <- try with_made(model, held, variable)

        def kept(held: MechanismsHeld) -> KeptMechanisms error[NumberingError, CausalError] can[Memory.Allocate, Abort.Panic]:
            region memory(4096)
            KeptMechanisms{memory: move memory, model: try all_made(held)}

    public:
        # The model of a caller's variables, each function asked once for every choice of its parents' values and noise.
        # `refusal` is raised for mechanisms that make no model.
        def installed(held: MechanismsHeld, refusal: py::Object) -> KeptMechanisms error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            catch kept(held):
                model: model
                error _:
                    if PyErr_Occurred() == null:
                        try PythonRefusals::refuse(refusal)
                    raise NumberingError.Raised
