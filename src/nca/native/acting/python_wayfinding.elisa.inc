"""Ways to a goal over a Python caller's predictions, and what is kept of them."""
include "./python_ways.elisa.inc"

handler static PredictedPython(asked: WayObjects) for Predictions:
    def predicted(state: i64, act: i64) -> Prediction error[WayError]:
        catch WayLabels::predicted(asked, state, act):
            answer: answer
            error _: raise WayError.Stopped

module Wayfinding:
    private:
        def shortest_from(asked: WayObjects, state: i64, most_calls: i64, most_states: i64) -> FoundWay? error[WayError] can[Memory.Allocate, Abort.Panic]:
            can Predictions with PredictedPython(asked):
                try Ways::shortest(state, PyTuple_Size(asked.actions).i64(), WayLimits{calls: most_calls, states: most_states})

        def entered(asked: WayObjects, state: py::Object) -> i64 error[WayError]:
            catch WayLabels::entered(asked, state):
                number: number
                error _: raise WayError.Stopped

        def write_acts(asked: WayObjects, way: FoundWay&, into: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            for act in way.acts:
                raise NumberingError.Raised if PyList_Append(into, (try PythonValues::item(asked.actions, act.isize()))) != 0

        # Lists the actions of a way, if one was found, and says whether it was.
        def listed(asked: WayObjects, found: FoundWay?, into: py::Object) -> bool error[WayError] can[Abort.Panic]:
            way: FoundWay = get found else return false
            catch write_acts(asked, &way, into):
                _: true
                error _: raise WayError.Stopped

        # Whether the state met is the goal.
        def arrives(asked: WayObjects, state: py::Object) -> bool error[WayError]:
            catch WayLabels::arrives(asked, state):
                there: there
                error _: raise WayError.Stopped

        # Whether the state met is one that the way kept expects.
        def expected(asked: WayObjects, followed: mutable FollowedWay&, state: py::Object) -> bool error[NumberingError] can[Abort.Panic]:
            key: py::Object = get PyObject_CallOneArg(asked.key, state) else raise NumberingError.Raised
            defer block:
                Py_DecRef(key)
            number: i64 = try WayLabels::known(asked, key)
            FollowedWays::matched(followed, number)

        def expects(asked: WayObjects, followed: mutable FollowedWay&, state: py::Object) -> bool error[WayError] can[Abort.Panic]:
            catch expected(asked, followed, state):
                found: found
                error _: raise WayError.Stopped

        def give(asked: WayObjects, followed: FollowedWay&, step: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            requires followed.next < followed.states.count
            raise NumberingError.Raised if PyList_Append(step, (try PythonNumbers::at(asked.keys, followed.states[followed.next]))) != 0
            raise NumberingError.Raised if PyList_Append(step, (try PythonValues::item(asked.actions, followed.acts[followed.next].isize()))) != 0

        def objects(asked: py::Object) -> WayObjects error[WayError]:
            catch WayLabels::of(asked):
                found: found
                error _: raise WayError.Stopped

        def forget(asked: WayObjects) -> void error[WayError]:
            catch WayLabels::forget(asked):
                _: return
                error _: raise WayError.Stopped

        # Searches anew from a state, whose key becomes the first number.
        def search_on(asked: WayObjects, followed: mutable FollowedWay&, state: py::Object, most_calls: i64, most_states: i64) -> bool error[WayError] can[Memory.Allocate, Abort.Panic]:
            try forget(asked)
            way: FoundWay = get (try shortest_from(asked, (try entered(asked, state)), most_calls, most_states)) else return false
            FollowedWays::follow(followed, &way)
            true

    public:
        const AtGoal: i64 = 0
        const Step: i64 = 1
        const Nowhere: i64 = 2

        # Lists the actions of the shortest way, none where the state is the goal, and says whether there is one.
        def shortest(asked: py::Object, initial: py::Object, most_calls: i64, most_states: i64, into: py::Object) -> bool error[WayError] can[Memory.Allocate, Abort.Panic]:
            caller: WayObjects = try objects(asked)
            return true if try arrives(caller, initial)
            try listed(caller, (try shortest_from(caller, (try entered(caller, initial)), most_calls, most_states)), into)

        # Lists the actions of a way in legs through waypoints, a mapping from keys to the steps thought to be left.
        def through(asked: py::Object, initial: py::Object, given: py::Object, reach: i64, most_calls: i64, into: py::Object) -> bool error[WayError] can[Memory.Allocate, Abort.Panic]:
            caller: WayObjects = try objects(asked)
            return true if try arrives(caller, initial)
            numbers, estimates =
                catch WayLabels::waypoints(caller, given):
                    found: (found.numbers, found.estimates)
                    error _: raise WayError.Stopped
            start: i64 = try entered(caller, initial)
            can Predictions with PredictedPython(caller):
                way: FoundWay? = try Ways::through(start, PyTuple_Size(caller.actions).i64(), numbers[:], estimates[:], reach, WayLimits{calls: most_calls})
                return try listed(caller, way, into)

        # The step that a way kept has for a state. Gives whether it is a step, and lists its key and its action.
        def matched(followed: mutable FollowedWay&, asked: py::Object, state: py::Object, step: py::Object) -> i64 error[WayError] can[Abort.Panic]:
            caller: WayObjects = try objects(asked)
            if try arrives(caller, state):
                FollowedWays::invalidate(followed)
                return AtGoal
            return Nowhere if not (try expects(caller, followed, state))
            catch give(caller, followed, step):
                _: Step
                error _: raise WayError.Stopped

        # The step for a state, from the way kept or from a new search.
        def proposed(followed: mutable FollowedWay&, asked: py::Object, state: py::Object, most_calls: i64, most_states: i64, step: py::Object) -> i64 error[WayError] can[Memory.Allocate, Abort.Panic]:
            _ = |followed|
                found: i64 = try matched(followed, asked, state, step)
                return found if found != Nowhere
            caller: WayObjects = try objects(asked)
            return Nowhere if not (try search_on(caller, followed, state, most_calls, most_states))
            catch give(caller, followed, step):
                _: Step
                error _: raise WayError.Stopped

module WaypointLabels:
    private:
        def number_of(state: py::Object, numbers: py::Object, states: py::Object) -> i64 error[NumberingError]:
            number: i64 = try PythonValues::value_number(state, numbers, PyList_Size(states).i64())
            raise NumberingError.Raised if number == PyList_Size(states).i64() and PyList_Append(states, state) != 0
            number

        def numbers_of(way: py::Object, numbers: py::Object, states: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            passed: py::Object = get PySequence_Tuple(way) else raise NumberingError.Raised
            defer block:
                Py_DecRef(passed)
            [try number_of((try PythonValues::item(passed, place)), numbers, states) for place in 0..<PyTuple_Size(passed)]

        def write(counts: WaypointCounts&, passed: view[i64], states: py::Object, into: py::Object) -> void error[NumberingError] can[Abort.Panic]:
            for state in passed:
                left: py::Object = get PyFloat_FromDouble(counts.left[state]) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(left)
                raise NumberingError.Raised if PyDict_SetItem(into, (try PythonNumbers::at(states, state)), left) != 0

    public:
        def learn(counts: mutable WaypointCounts&, way: py::Object, numbers: py::Object, states: py::Object) -> void error[WayError] can[Memory.Allocate, Abort.Panic]:
            passed: darray[i64] =
                catch numbers_of(way, numbers, states):
                    found: found
                    error _: raise WayError.Stopped
            try Waypoints::learn(counts, passed[:])

        # Writes the states passed by at least a share of the ways, each with the steps that these had left.
        def most(counts: WaypointCounts&, share: f64, states: py::Object, into: py::Object) -> void error[WayError] can[Memory.Allocate, Abort.Panic]:
            passed: darray[i64] = Waypoints::most(counts, share)
            catch write(counts, passed[:], states, into):
                _: return
                error _: raise WayError.Stopped
