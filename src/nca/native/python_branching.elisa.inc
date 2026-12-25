"""
Contingent models for a Python caller. What it gives is a tuple: the function that says what an action leads to, the pairs of a
world and a state that are the states, the actions, a dictionary with the number of each pair, and one that numbers the
observations as they come. A plan is made of the caller's class for a branch.
"""
include "./public/planning/contingent_models.elisa"
include "./credit/calls.elisa.inc"

extern PyObject_GetAttrString(value: py::Object, name: cstr) -> py::Object?
extern PyObject_GetIter(value: py::Object) -> py::Object?
extern PyIter_Next(value: py::Object) -> py::Object?
extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyFloat_FromDouble(value: f64) -> py::Object?

struct ModelCaller:
    step: py::Object
    pairs: py::Object
    actions: py::Object
    numbers: py::Object
    observations: py::Object
    noisy: bool

module PythonModels:
    private:
        def real(value: py::Object) -> f64 error[NumberingError]:
            number: f64 = PyFloat_AsDouble(value)
            raise NumberingError.Raised if number == -1.0 and PyErr_Occurred() != null
            number

        def real_of(value: py::Object, name: cstr) -> f64 error[NumberingError]:
            held: py::Object = get PyObject_GetAttrString(value, name) else raise NumberingError.Raised
            defer block:
                Py_DecRef(held)
            try real(held)

        # The number of the state in a world, or `PythonValues::Unnumbered` where the model does not have it.
        def state_of(caller: ModelCaller, world: py::Object, state: py::Object) -> i64 error[NumberingError]:
            pair: py::Object = try PythonCalls::pair(world, state)
            defer block:
                Py_DecRef(pair)
            try PythonValues::number_held(caller.numbers, pair)

        def observation_of(caller: ModelCaller, seen: py::Object) -> i64 error[NumberingError]:
            try PythonValues::value_number(seen, caller.observations, PyDict_Size(caller.observations).i64())

        # A step of a tuple with the state, the observation and the reward. One that leaves the model has the state -1.
        def certain(caller: ModelCaller, world: py::Object, said: py::Object) -> PossibleStep error[NumberingError]:
            parts: py::Object = get PySequence_Tuple(said) else raise NumberingError.Raised
            defer block:
                Py_DecRef(parts)
            raise NumberingError.Malformed if PyTuple_Size(parts) != 3
            after: i64 = try state_of(caller, world, (try PythonValues::item(parts, 0)))
            return PossibleStep{after: -1, observation: 0, reward: 0.0} if after < 0
            PossibleStep{after: after, observation: try observation_of(caller, (try PythonValues::item(parts, 1))), reward: try real(try PythonValues::item(parts, 2))}

        def possible(caller: ModelCaller, world: py::Object, transition: py::Object) -> PossibleStep error[NumberingError]:
            after: i64 =
                state: py::Object = get PyObject_GetAttrString(transition, "after") else raise NumberingError.Raised
                defer block:
                    Py_DecRef(state)
                try state_of(caller, world, state)
            return PossibleStep{after: -1, observation: 0, reward: 0.0} if after < 0
            seen: py::Object = get PyObject_GetAttrString(transition, "observation") else raise NumberingError.Raised
            defer block:
                Py_DecRef(seen)
            PossibleStep{after: after, observation: try observation_of(caller, seen), reward: try real_of(transition, "reward"), probability: try real_of(transition, "probability")}

        def listed(caller: ModelCaller, world: py::Object, said: py::Object) -> darray[PossibleStep] error[NumberingError] can[Memory.Allocate]:
            walk: py::Object = get PyObject_GetIter(said) else raise NumberingError.Raised
            defer block:
                Py_DecRef(walk)
            while true |steps: darray[PossibleStep] = []| -> steps:
                if PyIter_Next(walk) is transition:
                    defer block:
                        Py_DecRef(transition)
                    steps.push(try possible(caller, world, transition))
                else:
                    raise NumberingError.Raised if PyErr_Occurred() != null
                    break

        def called(caller: ModelCaller, pair: py::Object, action: i64) -> py::Object error[NumberingError] can[Abort.Panic]:
            arguments: py::Object[3] = [try PythonValues::item(pair, 0), try PythonValues::item(pair, 1), try PythonValues::item(caller.actions, action.isize())]
            try PythonCalls::applied(caller.step, arguments[:])

    public:
        def caller_of(host: py::Object, noisy: bool) -> ModelCaller error[NumberingError]:
            ModelCaller{step: try PythonValues::item(host, 0), pairs: try PythonValues::item(host, 1), actions: try PythonValues::item(host, 2), numbers: try PythonValues::item(host, 3), observations: try PythonValues::item(host, 4), noisy: noisy}

        def steps(caller: ModelCaller, state: i64, action: i64) -> darray[PossibleStep] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            pair: py::Object = try PythonValues::item(caller.pairs, state.isize())
            said: py::Object = try called(caller, pair, action)
            defer block:
                Py_DecRef(said)
            world: py::Object = try PythonValues::item(pair, 0)
            try listed(caller, world, said) if caller.noisy else [try certain(caller, world, said)]

handler static SteppingInPython(caller: ModelCaller) for PossibleSteps:
    def steps(state: i64, action: i64) -> darray[PossibleStep] error[ContingentError]:
        catch PythonModels::steps(caller, state, action):
            steps: steps
            error reason:
                raise ContingentError.Model if reason == NumberingError.Malformed
                raise ContingentError.Stopped

module PythonPlans:
    private:
        # An action, or None where a plan has ended.
        def action_of(actions: py::Object, nothing: py::Object, number: i64) -> py::Object error[NumberingError]:
            nothing if number < 0 else try PythonValues::item(actions, number.isize())

        # A branch of the caller's class with what follows it, which is let go here.
        def branch(make: py::Object, action: py::Object, worth: f64, then: py::Object) -> py::Object error[NumberingError] can[Abort.Panic]:
            value: py::Object = get PyFloat_FromDouble(worth) else raise NumberingError.Raised
            defer block:
                Py_DecRef(value)
            arguments: py::Object[3] = [action, value, then]
            try PythonCalls::applied(make, arguments[:])

    public:
        # Ends the list `branches` with the root of a plan. The list holds what follows each node while it is made, a dictionary
        # by observation. The nodes come after those that they follow, so that they are made from the last on.
        def tree(plan: BranchPolicy&, make: py::Object, actions: py::Object, observations: py::Object, nothing: py::Object, branches: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            for _ in plan.actions:
                try PythonCalls::append_new(branches, (get PyDict_New() else raise NumberingError.Raised))
            for back in 0..<plan.actions.count:
                node: usize = plan.actions.count - 1 - back
                made: py::Object = try branch(make, (try action_of(actions, nothing, plan.actions[node])), plan.values[node], (try PythonCalls::listed(branches, node.i64())))
                if plan.parents[node] < 0:
                    try PythonCalls::append_new(branches, made)
                    return
                defer block:
                    Py_DecRef(made)
                then: py::Object = try PythonCalls::listed(branches, plan.parents[node])
                raise NumberingError.Raised if PyDict_SetItem(then, (try PythonValues::item(observations, plan.observations[node].isize())), made) != 0
