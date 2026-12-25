"""
The parts of a Python caller's wholes, the learners that judge them, and choosers heard in turn. The caller gives a tuple as
`WholeHeld` lays it out, and an empty list that then holds the parts of the wholes in question, each as a tuple of its sort
and of what is seen of it.
"""
include "../public/inquiring/judged_wholes.elisa"
include "../credit/calls.elisa.inc"

extern PyObject_VectorcallMethod(name: py::Object, arguments: py::Object&, count: usize, names: py::Object?) -> py::Object?
extern PyObject_GetItem(value: py::Object, key: py::Object) -> py::Object?
extern PyMapping_Values(value: py::Object) -> py::Object?
extern PyMapping_Items(value: py::Object) -> py::Object?
extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyBool_FromLong(value: i64) -> py::Object?

# What the tuple of a caller holds who judges wholes.
const enum WholeHeld of i64:
    # What gives the parts of a whole, a mapping from names to a sort and what is seen.
    Parts = 0
    # The learners by their sorts, and how many readings at once may mark a part as showing what no good part has.
    Learners = 1
    Together = 2
    # The names of the methods by which a learner votes, is told and says what no good part has shown.
    Votes = 3
    Judge = 4
    Unmet = 5

# A caller, the action that wholes are judged for, and the list of their parts.
struct PythonParts:
    caller: py::Object
    action: py::Object
    parts: py::Object

module PythonWholes:
    private:
        def held(asked: PythonParts, what: WholeHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(asked.caller, what.i64().isize())

        # What the learner of a part answers about what the part shows, the action and, if there is one, a third thing. The
        # answer is the caller's to let go.
        def answered(asked: PythonParts, part: usize, what: WholeHeld, third: py::Object?) -> py::Object error[NumberingError] can[Abort.Panic]:
            shown: py::Object = try PythonCalls::listed(asked.parts, part.i64())
            learner: py::Object = get PyObject_GetItem((try held(asked, WholeHeld.Learners)), (try PythonValues::item(shown, 0))) else raise NumberingError.Raised
            defer block:
                Py_DecRef(learner)
            last: py::Object = get third else asked.action
            arguments: py::Object[4] = [learner, try PythonValues::item(shown, 1), asked.action, last]
            get PyObject_VectorcallMethod((try held(asked, what)), &arguments[0], (3 if third == null else 4), null) else raise NumberingError.Raised

        # What a caller says are the parts of a whole, which is the caller's to let go.
        def parts_of(asked: PythonParts, whole: py::Object) -> py::Object error[NumberingError]:
            get PyObject_CallOneArg((try held(asked, WholeHeld.Parts)), whole) else raise NumberingError.Raised

        # Adds a part, given as its sort and what is seen of it, to the list.
        def add(asked: PythonParts, part: py::Object) -> void error[NumberingError]:
            try PythonCalls::append_new(asked.parts, (get PySequence_Tuple(part) else raise NumberingError.Raised))

        # Adds the parts that a list of names and parts has, and the numbers of their names.
        def add_named(asked: PythonParts, items: py::Object, numbers: py::Object, names: mutable darray[i64]&) -> void error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyList_Size(items) |names|:
                item: py::Object = try PythonCalls::listed(items, at.i64())
                names.push(try PythonValues::value_number((try PythonValues::item(item, 0)), numbers, PyDict_Size(numbers).i64()))
                try add(asked, (try PythonValues::item(item, 1)))

        def add_whole(asked: PythonParts, whole: py::Object, numbers: py::Object, names: mutable darray[i64]&) -> void error[NumberingError] can[Memory.Allocate]:
            given: py::Object = try parts_of(asked, whole)
            defer block:
                Py_DecRef(given)
            items: py::Object = get PyMapping_Items(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(items)
            try add_named(asked, items, numbers, names)

    public:
        # A number of a tuple.
        def share(pair: py::Object, place: isize) -> f64 error[NumberingError]:
            value: f64 = PyFloat_AsDouble(try PythonValues::item(pair, place))
            raise NumberingError.Raised if value == -1.0 and PyErr_Occurred() != null
            value

        def votes(asked: PythonParts, part: usize) -> JudgementVotes error[NumberingError] can[Abort.Panic]:
            given: py::Object = try answered(asked, part, WholeHeld.Votes, null)
            defer block:
                Py_DecRef(given)
            pair: py::Object = get PySequence_Tuple(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(pair)
            raise NumberingError.Malformed if PyTuple_Size(pair) != 2
            JudgementVotes{good: try share(pair, 0), bad: try share(pair, 1)}

        def unmet(asked: PythonParts, part: usize) -> i64 error[NumberingError] can[Abort.Panic]:
            count: py::Object = try answered(asked, part, WholeHeld.Unmet, (try held(asked, WholeHeld.Together)))
            defer block:
                Py_DecRef(count)
            try PythonValues::whole(count)

        def judge(asked: PythonParts, part: usize, good: bool) -> void error[NumberingError] can[Abort.Panic]:
            verdict: py::Object = get PyBool_FromLong(1 if good else 0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(verdict)
            Py_DecRef(try answered(asked, part, WholeHeld.Judge, verdict))

        def same(asked: PythonParts, part: usize, other: usize) -> bool error[NumberingError]:
            equal: py::Object = try PythonCalls::equality((try PythonCalls::listed(asked.parts, part.i64())), (try PythonCalls::listed(asked.parts, other.i64())))
            defer block:
                Py_DecRef(equal)
            try PythonCalls::truth(equal)

        # A whole and the action it is judged for, of a tuple of such pairs.
        def pair_at(pairs: py::Object, at: isize) -> (whole: py::Object, action: py::Object) error[NumberingError]:
            pair: py::Object = try PythonValues::item(pairs, at)
            (try PythonValues::item(pair, 0), try PythonValues::item(pair, 1))

        # Puts the parts of a whole in the place of those that the list has, and gives their number.
        def lay_alone(asked: PythonParts, whole: py::Object) -> usize error[NumberingError]:
            given: py::Object = try parts_of(asked, whole)
            defer block:
                Py_DecRef(given)
            values: py::Object = get PyMapping_Values(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(values)
            try PythonCalls::shorten(asked.parts, 0)
            for at in 0..<PyList_Size(values):
                try add(asked, (try PythonCalls::listed(values, at.i64())))
            PyList_Size(values).usize()

        # Adds the parts of a tuple of wholes to the list. Gives the numbers of their names, which an empty dictionary comes to
        # hold, and where the parts of each whole end.
        def lay(asked: PythonParts, wholes: py::Object, numbers: py::Object) -> (names: darray[i64], ends: darray[i64]) error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(wholes) |names: darray[i64] = [], ends: darray[i64] = []| -> (names, ends):
                try add_whole(asked, (try PythonValues::item(wholes, at)), numbers, &names)
                ends.push(names.count.i64())

module PythonChoosers:
    private:
        # What a chooser holds against a pair of a situation and an action, a tuple which is the caller's to let go.
        def asked(chooser: py::Object, pair: py::Object) -> py::Object error[NumberingError]:
            answer: py::Object = get PyObject_CallObject(chooser, pair) else raise NumberingError.Raised
            defer block:
                Py_DecRef(answer)
            get PySequence_Tuple(answer) else raise NumberingError.Raised

        def add_shares(answer: py::Object, scores: mutable darray[f64]&) -> void error[NumberingError] can[Memory.Allocate]:
            scores.extend([try PythonWholes::share(answer, at) for at in 0..<PyTuple_Size(answer)])

    public:
        # Adds what each of a tuple of choosers holds against a pair to a list, the earlier chooser's first.
        def hear(choosers: py::Object, pair: py::Object, held: py::Object) -> void error[NumberingError]:
            for at in 0..<PyTuple_Size(choosers):
                answer: py::Object = try asked((try PythonValues::item(choosers, at)), pair)
                defer block:
                    Py_DecRef(answer)
                for place in 0..<PyTuple_Size(answer):
                    raise NumberingError.Raised if PyList_Append(held, (try PythonValues::item(answer, place))) != 0

        # Adds the same to numbers.
        def weigh(choosers: py::Object, pair: py::Object, scores: mutable darray[f64]&) -> void error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(choosers) |scores|:
                answer: py::Object = try asked((try PythonValues::item(choosers, at)), pair)
                defer block:
                    Py_DecRef(answer)
                try add_shares(answer, scores)

# What a learner raises ends the call, and Python raises it.
handler static AskedParts(asked: PythonParts) for JudgedParts:
    def votes(part: usize) -> JudgementVotes error[PartError]:
        catch PythonWholes::votes(asked, part):
            found: found
            error reason: raise refusal(reason)

    def unmet(part: usize) -> i64 error[PartError]:
        catch PythonWholes::unmet(asked, part):
            count: count
            error reason: raise refusal(reason)

    def judge(part: usize, good: bool) -> void error[PartError]:
        catch PythonWholes::judge(asked, part, good):
            _: pass
            error reason: raise refusal(reason)

    def same(part: usize, other: usize) -> bool error[PartError]:
        catch PythonWholes::same(asked, part, other):
            equal: equal
            error reason: raise refusal(reason)

def refusal(reason: NumberingError) -> PartError:
    PartError.Malformed if reason == NumberingError.Malformed else PartError.Refused
