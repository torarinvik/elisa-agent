"""
Thinking (THEORY §76) for a Python caller. What it gives stays the same for a step: the concepts, the memory, the bounds or
a function that gives them, the function that serves an asking or None, the class of askings and that of thoughts. What
changes is kept in a list of the caller's: the traversal of the concepts, the concept gone to, its opinion, its chances and
the last hypotheses. Concepts from an iterator are listed as they come, so that they can be asked again.
"""
include "../public/thinking/steps.elisa"
include "./python_numbers.elisa.inc"

extern PyObject_GetAttr(value: py::Object, name: py::Object) -> py::Object?
extern PyObject_VectorcallMethod(name: py::Object, args: py::Object&, count: usize, names: py::Object?) -> py::Object?
extern PyObject_GetIter(value: py::Object) -> py::Object?
extern PyIter_Next(value: py::Object) -> py::Object?
extern PyIter_Check(value: py::Object) -> i32
extern PyObject_IsTrue(value: py::Object) -> i32
extern PyObject_IsInstance(value: py::Object, kind: py::Object) -> i32
extern PyObject_Size(value: py::Object) -> isize
extern PyCallable_Check(value: py::Object) -> i32
extern PySequence_GetItem(values: py::Object, place: isize) -> py::Object?
extern PyList_SetItem(values: py::Object, place: isize, item: py::Object) -> i32
extern PyUnicode_CompareWithASCIIString(value: py::Object, text: cstr) -> i32

struct ThinkingObjects:
    concepts: py::Object
    memory: py::Object
    bounds: py::Object
    serve: py::Object
    request: py::Object
    thought: py::Object
    # The names of the attributes read, in the order of the constants below, and Python's None.
    names: py::Object
    nothing: py::Object
    # Whether askings are given back to the caller between turns, which then has no function that serves them.
    parted: bool
    # The concepts seen of an iterator.
    seen: py::Object
    held: py::Object

module ThinkingLabels:
    private:
        # The places of the list that changes.
        const Traversal: isize = 0
        const Concept: isize = 1
        const Opinion: isize = 2
        const Chances: isize = 3
        const Hypotheses: isize = 4

        # What stands for the count of chances where an opinion has none, or not as many hypotheses.
        const None: i64 = -1
        const Uneven: i64 = -2

        # The places of the names.
        const Think: isize = 0
        const Cost: isize = 1
        const Wait: isize = 2
        const Act: isize = 3
        const ChancesName: isize = 4
        const HypothesesName: isize = 5
        const Settled: isize = 6
        const Least: isize = 7
        const Ratio: isize = 8
        const RatioBound: isize = 9

        def attribute(asked: ThinkingObjects, value: py::Object, name: isize) -> py::Object error[NumberingError]:
            get PyObject_GetAttr(value, (try PythonValues::item(asked.names, name))) else raise NumberingError.Raised

        # Keeps a new reference at a place of the list, which owns it from then on.
        def keep(asked: ThinkingObjects, place: isize, value: py::Object) -> void error[NumberingError]:
            raise NumberingError.Raised if PyList_SetItem(asked.held, place, value) != 0

        def clear(asked: ThinkingObjects, place: isize) -> void error[NumberingError]:
            Py_IncRef(asked.nothing)
            try keep(asked, place, asked.nothing)

        def held_at(asked: ThinkingObjects, place: isize) -> py::Object error[NumberingError]:
            try PythonNumbers::at(asked.held, place.i64())

        def none(value: py::Object) -> bool:
            Py_IsNone(value) != 0

        def attribute_number(asked: ThinkingObjects, value: py::Object, name: isize) -> f64 error[NumberingError]:
            held: py::Object = try attribute(asked, value, name)
            defer block:
                Py_DecRef(held)
            try PythonNumbers::real(held)

        # A risk that an opinion reads, or null.
        def risk(asked: ThinkingObjects, opinion: py::Object, name: isize) -> f64? error[NumberingError]:
            held: py::Object = try attribute(asked, opinion, name)
            defer block:
                Py_DecRef(held)
            return null if none(held)
            try PythonNumbers::real(held)

        def following(traversal: py::Object) -> py::Object? error[NumberingError]:
            found: py::Object? = PyIter_Next(traversal)
            raise NumberingError.Raised if found == null and PyErr_Occurred() != null
            found

        # The concept of a place in an iterator, a new reference, or null at its end.
        def listed(asked: ThinkingObjects, place: i64) -> py::Object? error[NumberingError]:
            if place < PyList_Size(asked.seen).i64():
                known: py::Object = try PythonNumbers::at(asked.seen, place)
                Py_IncRef(known)
                return known
            found: py::Object = get (try following(asked.concepts)) else return null
            raise NumberingError.Raised if PyList_Append(asked.seen, found) != 0
            found

        # The next concept of the traversal, a new reference, or null at its end.
        def next_of(asked: ThinkingObjects, place: i64) -> py::Object? error[NumberingError]:
            return try listed(asked, place) if PyIter_Check(asked.concepts) != 0
            if place == 0:
                try keep(asked, Traversal, (get PyObject_GetIter(asked.concepts) else raise NumberingError.Raised))
            try following(try held_at(asked, Traversal))

        # Keeps the chances and the hypotheses of an opinion, and answers how many chances there are.
        def count_chances(asked: ThinkingObjects, opinion: py::Object) -> i64 error[NumberingError]:
            chances: py::Object = try attribute(asked, opinion, ChancesName)
            defer block:
                Py_DecRef(chances)
            hypotheses: py::Object = try attribute(asked, opinion, HypothesesName)
            defer block:
                Py_DecRef(hypotheses)
            if none(chances):
                raise NumberingError.Malformed if not none(hypotheses)
                return None
            count: isize = PyObject_Size(chances)
            raise NumberingError.Raised if count < 0
            others: isize = count if none(hypotheses) else PyObject_Size(hypotheses)
            raise NumberingError.Raised if others < 0
            Py_IncRef(chances)
            try keep(asked, Chances, chances)
            Py_IncRef(hypotheses)
            try keep(asked, Hypotheses, hypotheses)
            count.i64() if count == others else Uneven

        def bounds_from(asked: ThinkingObjects, given: py::Object) -> ThinkingBounds error[NumberingError]:
            bound: py::Object = try attribute(asked, given, RatioBound)
            defer block:
                Py_DecRef(bound)
            ThinkingBounds{chance: try attribute_number(asked, given, Least), ratio: try attribute_number(asked, given, Ratio), greatest: PyUnicode_CompareWithASCIIString(bound, "maximum") == 0}

        # Hypotheses go by their places in what the opinion gave. There are none where they are not as many as the chances.
        def supposed(asked: ThinkingObjects, count: i64) -> darray[Supposed] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            return [] if count <= 0
            chances: py::Object = get PySequence_Tuple(try held_at(asked, Chances)) else raise NumberingError.Raised
            defer block:
                Py_DecRef(chances)
            raise NumberingError.Malformed if PyTuple_Size(chances).i64() != count
            for place in 0..<count |supposed: darray[Supposed] = []| -> supposed:
                chance: f64 = try PythonNumbers::real(try PythonValues::item(chances, place.isize()))
                supposed.push(Supposed{hypothesis: Hypothesis.Answer(place), chance: chance})

        def settled(asked: ThinkingObjects, opinion: py::Object) -> bool error[NumberingError]:
            said: py::Object = try attribute(asked, opinion, Settled)
            defer block:
                Py_DecRef(said)
            truth: i32 = PyObject_IsTrue(said)
            raise NumberingError.Raised if truth < 0
            truth > 0

        def place_of(hypothesis: Hypothesis) -> i64:
            match hypothesis:
                Hypothesis.Answer(place): place
                Hypothesis.Asking(place): place

    public:
        def of(asked: py::Object, seen: py::Object, held: py::Object, parted: bool) -> ThinkingObjects error[NumberingError]:
            ThinkingObjects{concepts: try PythonValues::item(asked, 0), memory: try PythonValues::item(asked, 1), bounds: try PythonValues::item(asked, 2), serve: try PythonValues::item(asked, 3), request: try PythonValues::item(asked, 4), thought: try PythonValues::item(asked, 5), names: try PythonValues::item(asked, 6), nothing: try PythonValues::item(asked, 7), parted: parted, seen: seen, held: held}

        # Goes to the concept of a place and gives its cost, or null where there is none.
        def cost(asked: ThinkingObjects, place: i64) -> f64? error[NumberingError]:
            found: py::Object = get (try next_of(asked, place)) else return null
            try keep(asked, Concept, found)
            try attribute_number(asked, found, Cost)

        # What the concept gone to holds, whose hypotheses are kept.
        def opinion(asked: ThinkingObjects) -> Opinion error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            opinion: py::Object =
                arguments: py::Object[2] = [try held_at(asked, Concept), asked.memory]
                get PyObject_VectorcallMethod((try PythonValues::item(asked.names, Think)), &arguments[0], 2, null) else raise NumberingError.Raised
            defer block:
                Py_DecRef(opinion)
            wait: f64? = try risk(asked, opinion, Wait)
            act: f64? = try risk(asked, opinion, Act)
            count: i64 = try count_chances(asked, opinion)
            Opinion{supposed: try supposed(asked, count), reads: count != None, wait: wait, act: act, settled: try settled(asked, opinion)}

        def bounds(asked: ThinkingObjects, state: ThinkingState&) -> ThinkingBounds error[NumberingError]:
            return try bounds_from(asked, asked.bounds) if PyCallable_Check(asked.bounds) == 0
            thought: py::Object = try thought_of(asked, state, asked.nothing)
            defer block:
                Py_DecRef(thought)
            given: py::Object = get PyObject_CallOneArg(asked.bounds, thought) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            try bounds_from(asked, given)

        # The hypothesis of a place, a new reference: the place itself if the last opinion with chances named none.
        def hypothesis(asked: ThinkingObjects, supposed: Hypothesis) -> py::Object error[NumberingError]:
            place: i64 = place_of(supposed)
            hypotheses: py::Object = try held_at(asked, Hypotheses)
            if none(hypotheses):
                return get PyLong_FromLongLong(place) else raise NumberingError.Raised
            get PySequence_GetItem(hypotheses, place.isize()) else raise NumberingError.Raised

        def servable(asked: ThinkingObjects, supposed: Hypothesis) -> bool error[NumberingError]:
            return false if none(asked.serve) and not asked.parted
            taken: py::Object = try hypothesis(asked, supposed)
            defer block:
                Py_DecRef(taken)
            truth: i32 = PyObject_IsInstance(taken, asked.request)
            raise NumberingError.Raised if truth < 0
            truth > 0

        def served(asked: ThinkingObjects, supposed: Hypothesis, left: f64) -> f64 error[NumberingError]:
            taken: py::Object = try hypothesis(asked, supposed)
            defer block:
                Py_DecRef(taken)
            remaining: py::Object = get PyFloat_FromDouble(left) else raise NumberingError.Raised
            defer block:
                Py_DecRef(remaining)
            arguments: py::Object[2] = [taken, remaining]
            said: py::Object = get PyObject_Vectorcall(asked.serve, &arguments[0], 2, null) else raise NumberingError.Raised
            defer block:
                Py_DecRef(said)
            try PythonNumbers::real(said)

        # A new thought of the caller's class.
        def thought_of(asked: ThinkingObjects, state: ThinkingState&, out: py::Object) -> py::Object error[NumberingError]:
            best: py::Object = get PyLong_FromLongLong(place_of(state.best if state.best != null else Hypothesis.Answer(-1))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(best)
            chance: py::Object = get PyFloat_FromDouble(state.chance) else raise NumberingError.Raised
            defer block:
                Py_DecRef(chance)
            wait: py::Object = get PyFloat_FromDouble(state.wait) else raise NumberingError.Raised
            defer block:
                Py_DecRef(wait)
            act: py::Object = get PyFloat_FromDouble(state.act) else raise NumberingError.Raised
            defer block:
                Py_DecRef(act)
            count: py::Object = get PyLong_FromLongLong(state.asked) else raise NumberingError.Raised
            defer block:
                Py_DecRef(count)
            cost: py::Object = get PyFloat_FromDouble(state.cost) else raise NumberingError.Raised
            defer block:
                Py_DecRef(cost)
            asks: py::Object = get PyLong_FromLongLong(state.asks) else raise NumberingError.Raised
            defer block:
                Py_DecRef(asks)
            arguments: py::Object[8] = [out, asked.nothing if state.best == null else best, chance, wait, act, count, cost, asks]
            get PyObject_Vectorcall(asked.thought, &arguments[0], 8, null) else raise NumberingError.Raised

        # Appends the thought that a step ended with to the list.
        def finish(asked: ThinkingObjects, state: ThinkingState&) -> void error[NumberingError]:
            out: py::Object =
                if state.taken and state.best is taken:
                    try hypothesis(asked, taken)
                else:
                    Py_IncRef(asked.nothing)
                    asked.nothing
            defer block:
                Py_DecRef(out)
            thought: py::Object = try thought_of(asked, state, out)
            defer block:
                Py_DecRef(thought)
            raise NumberingError.Raised if PyList_Append(asked.held, thought) != 0

handler static ThinkingPython(asked: ThinkingObjects) for Concepts:
    def cost(place: usize) -> f64? error[ThinkingError]:
        catch ThinkingLabels::cost(asked, place.i64()):
            cost: cost
            error _: raise ThinkingError.Stopped

    def opinion(place: usize) -> Opinion error[ThinkingError]:
        catch ThinkingLabels::opinion(asked):
            opinion: opinion
            error _: raise ThinkingError.Stopped

    def bounds(state: ThinkingState&) -> ThinkingBounds error[ThinkingError]:
        catch ThinkingLabels::bounds(asked, state):
            bounds: bounds
            error _: raise ThinkingError.Stopped

    def servable(hypothesis: Hypothesis) -> bool error[ThinkingError]:
        catch ThinkingLabels::servable(asked, hypothesis):
            said: said
            error _: raise ThinkingError.Stopped

    def serve(hypothesis: Hypothesis, left: f64) -> f64 error[ThinkingError]:
        catch ThinkingLabels::served(asked, hypothesis, left):
            cost: cost
            error _: raise ThinkingError.Stopped
