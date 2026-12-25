"""A Python caller's levels: a mapping from entities to numbers for each action, and one with the floors."""
include "../public/acting/floors.elisa"
include "../public/acting/acting_worlds.elisa"
include "./python_numbers.elisa.inc"

extern PyObject_GetItem(mapping: py::Object, key: py::Object) -> py::Object?
extern PyMapping_Keys(mapping: py::Object) -> py::Object?
extern PyMapping_Values(mapping: py::Object) -> py::Object?

# What an action leaves, read from the caller.
struct ReadLevels:
    total: f64
    shortfall: f64

module LabelledLevels:
    private:
        def numbers(values: py::Object) -> darray[f64] error[NumberingError] can[Memory.Allocate]:
            for place in 0..<PyList_Size(values) |read: darray[f64] = []| -> read:
                value: py::Object = get PyList_GetItem(values, place) else raise NumberingError.Raised
                read.push(try PythonNumbers::real(value))

        # The level of the entity that has a floor.
        def level_of(levels: py::Object, entity: py::Object) -> f64 error[NumberingError]:
            value: py::Object = get PyObject_GetItem(levels, entity) else raise NumberingError.Raised
            defer block:
                Py_DecRef(value)
            try PythonNumbers::real(value)

    public:
        # The entities that have a floor, and their floors.
        def entities(floors: py::Object) -> py::Object error[NumberingError]:
            listed: py::Object = get PyMapping_Keys(floors) else raise NumberingError.Raised
            defer block:
                Py_DecRef(listed)
            get PySequence_Tuple(listed) else raise NumberingError.Raised

        def total(levels: py::Object) -> f64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            values: py::Object = get PyMapping_Values(levels) else raise NumberingError.Raised
            defer block:
                Py_DecRef(values)
            read: darray[f64] = try numbers(values)
            ExactSum::of(read[:])

        def shortfall(levels: py::Object, floors: py::Object, entities: py::Object, slack: f64) -> f64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            held, wanted =
                for place in 0..<PyTuple_Size(entities) |held: darray[f64] = [], wanted: darray[f64] = []| -> (held, wanted):
                    entity: py::Object = try PythonValues::item(entities, place)
                    held.push(try level_of(levels, entity))
                    wanted.push(try level_of(floors, entity))
            Floors::shortfall(held[:], wanted[:], slack)

def short_of(levels: py::Object, floors: py::Object, slack: f64) -> f64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
    entities: py::Object = try LabelledLevels::entities(floors)
    defer block:
        Py_DecRef(entities)
    try LabelledLevels::shortfall(levels, floors, entities, slack)

# What each of a tuple of mappings leaves in all and below the floors.
def read_actions(options: py::Object, floors: py::Object, slack: f64) -> FlooredActions error[NumberingError] can[Memory.Allocate, Abort.Panic]:
    entities: py::Object = try LabelledLevels::entities(floors)
    defer block:
        Py_DecRef(entities)
    for place in 0..<PyTuple_Size(options) |actions: FlooredActions = FlooredActions{totals: [], shortfalls: []}| -> actions:
        levels: py::Object = try PythonValues::item(options, place)
        actions.totals.push(try LabelledLevels::total(levels))
        actions.shortfalls.push(try LabelledLevels::shortfall(levels, floors, entities, slack))

def weighed(options: py::Object, floors: py::Object, slack: f64) -> FlooredActions error[ActingError] can[Memory.Allocate, Abort.Panic]:
    raise ActingError.Malformed if PyTuple_Size(options) < 1
    catch read_actions(options, floors, slack):
        found: found
        error _: raise ActingError.Stopped
