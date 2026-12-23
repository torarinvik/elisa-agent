"""
The parts of a Python caller's wholes, and the learners that judge them. A part is a tuple, as `PartHeld` lays it out.
"""
include "./wholes.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyBool_FromLong(value: i64) -> py::Object?

# What the tuple of a part holds.
const enum PartHeld of i64:
    # The sort and what is shown, which together make two parts the same.
    Whole = 0
    # What its learner calls to vote, to judge and to tell what is unmet.
    Votes = 1
    Judge = 2
    Unmet = 3
    # What the part shows, and the action it is judged for.
    Shown = 4
    Action = 5

# The parts, as a list.
struct PythonParts:
    parts: py::Object
    # How many readings at once may mark a part as showing what no good part has.
    together: py::Object

module PythonWholes:
    public:
        def votes(asked: PythonParts, part: usize) -> PartVotes error[NumberingError] can[Abort.Panic]:
            given: py::Object = try answered(asked, part, PartHeld.Votes, null)
            defer block:
                Py_DecRef(given)
            pair: py::Object = get PySequence_Tuple(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(pair)
            raise NumberingError.Malformed if PyTuple_Size(pair) != 2
            PartVotes{good: try share(pair, 0), bad: try share(pair, 1)}

        def unmet(asked: PythonParts, part: usize) -> i64 error[NumberingError] can[Abort.Panic]:
            count: py::Object = try answered(asked, part, PartHeld.Unmet, asked.together)
            defer block:
                Py_DecRef(count)
            try PythonValues::whole(count)

        def judge(asked: PythonParts, part: usize, good: bool) -> void error[NumberingError] can[Abort.Panic]:
            verdict: py::Object = get PyBool_FromLong(1 if good else 0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(verdict)
            Py_DecRef(try answered(asked, part, PartHeld.Judge, verdict))

        def same(asked: PythonParts, part: usize, other: usize) -> bool error[NumberingError] can[Abort.Panic]:
            equal: py::Object =
                whole: py::Object = try held(asked, part, PartHeld.Whole)
                try PythonCalls::equality(whole, (try held(asked, other, PartHeld.Whole)))
            defer block:
                Py_DecRef(equal)
            try PythonCalls::truth(equal)

    private:
        def held(asked: PythonParts, part: usize, what: PartHeld) -> py::Object error[NumberingError]:
            try PythonValues::item((try PythonCalls::listed(asked.parts, part.i64())), what.i64().isize())

        def share(pair: py::Object, place: isize) -> f64 error[NumberingError]:
            value: f64 = PyFloat_AsDouble(try PythonValues::item(pair, place))
            raise NumberingError.Raised if value == -1.0 and PyErr_Occurred() != null
            value

        # What the learner of a part answers about what the part shows, its action and, if there is one, a third thing. The
        # answer is the caller's to let go.
        def answered(asked: PythonParts, part: usize, what: PartHeld, third: py::Object?) -> py::Object error[NumberingError] can[Abort.Panic]:
            function: py::Object = try held(asked, part, what)
            shown: py::Object = try held(asked, part, PartHeld.Shown)
            action: py::Object = try held(asked, part, PartHeld.Action)
            last: py::Object = get third else return try PythonCalls::called(function, shown, action)
            arguments: py::Object[3] = [shown, action, last]
            get PyObject_Vectorcall(function, &arguments[0], 3, 0) else raise NumberingError.Raised

# What a learner raises ends the call, and Python raises it.
handler static AskedParts(asked: PythonParts) for PartLearners:
    def votes(part: usize) -> PartVotes error[PartError]:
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
