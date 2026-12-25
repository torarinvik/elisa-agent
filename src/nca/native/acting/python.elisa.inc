"""A Python caller's worlds: a dictionary holds the number of each state met and a list the states by number."""
include "../public/acting/meaningful_choices.elisa"
include "./python_numbers.elisa.inc"

# The function and the action of each move, the value function, the goals, and the numbers and labels of the states.
struct AskedObjects:
    models: py::Object
    actions: py::Object
    value: py::Object
    goals: py::Object
    numbers: py::Object
    states: py::Object

module AskedLabels:
    private:
        # The number of a state, which is listed when it is new.
        def known_state(asked: AskedObjects, state: py::Object) -> i64 error[NumberingError]:
            number: i64 = try PythonValues::value_number(state, asked.numbers, PyList_Size(asked.states).i64())
            raise NumberingError.Raised if number == PyList_Size(asked.states).i64() and PyList_Append(asked.states, state) != 0
            number

        def called(function: py::Object, first: py::Object, second: py::Object) -> py::Object error[NumberingError]:
            arguments: py::Object[2] = [first, second]
            get PyObject_Vectorcall(function, &arguments[0], 2, null) else raise NumberingError.Raised

        # A value without goals is a function of the state alone.
        def valued(asked: AskedObjects, goal: i64, state: py::Object) -> py::Object error[NumberingError]:
            if PyTuple_Size(asked.goals) == 0:
                arguments: py::Object[1] = [state]
                return get PyObject_Vectorcall(asked.value, &arguments[0], 1, null) else raise NumberingError.Raised
            try called(asked.value, (try PythonValues::item(asked.goals, goal.isize())), state)

        def answers(asked: AskedObjects, state: i64, action: i64) -> py::Object error[NumberingError]:
            label: py::Object = get PyList_GetItem(asked.states, state.isize()) else raise NumberingError.Raised
            model: py::Object = try PythonValues::item(asked.models, action.isize())
            taken: py::Object = try PythonValues::item(asked.actions, action.isize())
            outcomes: py::Object = try called(model, label, taken)
            defer block:
                Py_DecRef(outcomes)
            get PyMapping_Items(outcomes) else raise NumberingError.Raised

    public:
        def of(asked: py::Object) -> AskedObjects error[NumberingError]:
            AskedObjects{models: try PythonValues::item(asked, 0), actions: try PythonValues::item(asked, 1), value: try PythonValues::item(asked, 2), goals: try PythonValues::item(asked, 3), numbers: try PythonValues::item(asked, 4), states: try PythonValues::item(asked, 5)}

        def state_number(asked: AskedObjects, state: py::Object) -> i64 error[NumberingError]:
            try known_state(asked, state)

        def outcomes(asked: AskedObjects, state: i64, action: i64) -> darray[PossibleOutcome] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            items: py::Object = try answers(asked, state, action)
            defer block:
                Py_DecRef(items)
            for place in 0..<PyList_Size(items) |outcomes: darray[PossibleOutcome] = []| -> outcomes:
                pair: py::Object =
                    item: py::Object = get PyList_GetItem(items, place) else raise NumberingError.Raised
                    get PySequence_Tuple(item) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(pair)
                raise NumberingError.Malformed if PyTuple_Size(pair) != 2
                target: i64 = try known_state(asked, (try PythonValues::item(pair, 0)))
                outcomes.push(PossibleOutcome{state: target, chance: try PythonNumbers::real(try PythonValues::item(pair, 1))})

        def worth(asked: AskedObjects, goal: i64, state: i64) -> f64 error[NumberingError]:
            label: py::Object = get PyList_GetItem(asked.states, state.isize()) else raise NumberingError.Raised
            said: py::Object = try valued(asked, goal, label)
            defer block:
                Py_DecRef(said)
            try PythonNumbers::real(said)

def answered(asked: AskedObjects, state: i64, action: i64) -> darray[PossibleOutcome] error[ActingError] can[Memory.Allocate, Abort.Panic]:
    catch AskedLabels::outcomes(asked, state, action):
        outcomes: outcomes
        error _: raise ActingError.Stopped

def worth_of(asked: AskedObjects, goal: i64, state: i64) -> f64 error[ActingError]:
    catch AskedLabels::worth(asked, goal, state):
        worth: worth
        error _: raise ActingError.Stopped

handler static AskedPython(asked: AskedObjects) for ActingWorld:
    def outcomes(state: i64, action: i64) -> darray[PossibleOutcome] error[ActingError]:
        try answered(asked, state, action)

    def worth(goal: i64, state: i64) -> f64 error[ActingError]:
        try worth_of(asked, goal, state)

# The caller's moves are those of the three worlds, one after the other, each world's ending with that of an entity that
# does not choose.
handler static AskedWorldsOfPython(asked: AskedObjects, moves: i64) for EntityWorlds:
    def outcomes(world: PossibleWorld, state: i64, action: i64?) -> darray[PossibleOutcome] error[ActingError]:
        try answered(asked, state, world.i64() * (moves + 1) + (get action else moves))

    def worth(goal: i64, state: i64) -> f64 error[ActingError]:
        try worth_of(asked, goal, state)

# The number of a state of the caller's. What Python raised is left as it is.
def numbered(asked: AskedObjects, state: py::Object) -> i64 error[ActingError]:
    catch AskedLabels::state_number(asked, state):
        number: number
        error _: raise ActingError.Stopped

def objects(asked: py::Object) -> AskedObjects error[ActingError]:
    catch AskedLabels::of(asked):
        found: found
        error _: raise ActingError.Stopped
