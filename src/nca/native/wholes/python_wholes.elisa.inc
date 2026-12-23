"""Judging wholes by their parts and hearing choosers in turn for a Python caller with the parts, the learners and the choosers."""
include "./judging.elisa.inc"
include "./turns.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyObject_VectorcallMethod(name: py::Object, arguments: py::Object&, count: usize, names: py::Object?) -> py::Object?
extern PyMapping_Values(value: py::Object) -> py::Object?
extern PyObject_GetItem(value: py::Object, key: py::Object) -> py::Object?
extern PyMapping_Items(value: py::Object) -> py::Object?
extern PyFloat_AsDouble(value: py::Object) -> f64
extern PyBool_FromLong(value: i64) -> py::Object?

# What the tuple of a caller holds who judges wholes: what gives the parts of one, a mapping from names to a sort and what is
# seen, the learners by their sorts, and how many readings at once may mark a part as new.
const enum WholeHeld of i64:
    Parts = 0
    Learners = 1
    Together = 2
    # The names of the methods by which a learner votes, is told and says what no good part has shown.
    Votes = 3
    Judge = 4
    Unmet = 5

# A caller, the action that wholes are judged for, and the list of their parts.
struct AskedParts:
    caller: py::Object
    action: py::Object
    parts: py::Object

module PythonWholes:
    private:
        def held(asked: AskedParts, place: WholeHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(asked.caller, place.i64().isize())

        def raised_after(number: f64) -> f64 error[NumberingError]:
            raise NumberingError.Raised if number == -1.0 and PyErr_Occurred() != null
            number

        def learner(asked: AskedParts, part: i64) -> py::Object error[NumberingError]:
            get PyObject_GetItem((try held(asked, WholeHeld.Learners)), (try PythonValues::item((try PythonCalls::listed(asked.parts, part)), 0))) else raise NumberingError.Raised

        # What a method answers to the learner before its other arguments, which is the caller's to let go.
        def method(asked: AskedParts, name: WholeHeld, arguments: view[py::Object]) -> py::Object error[NumberingError] can[Abort.Panic]:
            get PyObject_VectorcallMethod((try held(asked, name)), &arguments[0], arguments.len, null) else raise NumberingError.Raised

        def seen(asked: AskedParts, part: i64) -> py::Object error[NumberingError]:
            try PythonValues::item((try PythonCalls::listed(asked.parts, part)), 1)

        # Adds the parts that a mapping has and the numbers of their names.
        def add_items(items: py::Object, parts: py::Object, numbers: py::Object, names: mutable darray[i64]&) -> void error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyList_Size(items) |names|:
                item: py::Object = try PythonCalls::listed(items, at.i64())
                names.push(try PythonValues::value_number((try PythonValues::item(item, 0)), numbers, PyDict_Size(numbers).i64()))
                try PythonCalls::append_new(parts, (get PySequence_Tuple(try PythonValues::item(item, 1)) else raise NumberingError.Raised))

    public:
        def votes(asked: AskedParts, part: i64, votes: mutable PartVotes&) -> void error[NumberingError] can[Abort.Panic]:
            learner: py::Object = try learner(asked, part)
            defer block:
                Py_DecRef(learner)
            arguments: py::Object[3] = [learner, try seen(asked, part), asked.action]
            answer: py::Object = try method(asked, WholeHeld.Votes, arguments[:])
            defer block:
                Py_DecRef(answer)
            pair: py::Object = get PySequence_Tuple(answer) else raise NumberingError.Raised
            defer block:
                Py_DecRef(pair)
            raise NumberingError.Malformed if PyTuple_Size(pair) != 2
            votes.good <- try raised_after(PyFloat_AsDouble(try PythonValues::item(pair, 0)))
            votes.bad <- try raised_after(PyFloat_AsDouble(try PythonValues::item(pair, 1)))

        def judge(asked: AskedParts, part: i64, good: bool) -> void error[NumberingError] can[Abort.Panic]:
            learner: py::Object = try learner(asked, part)
            defer block:
                Py_DecRef(learner)
            truth: py::Object = get PyBool_FromLong(1 if good else 0) else raise NumberingError.Raised
            defer block:
                Py_DecRef(truth)
            arguments: py::Object[4] = [learner, try seen(asked, part), asked.action, truth]
            Py_DecRef(try method(asked, WholeHeld.Judge, arguments[:]))

        def unmet(asked: AskedParts, part: i64) -> i64 error[NumberingError] can[Abort.Panic]:
            learner: py::Object = try learner(asked, part)
            defer block:
                Py_DecRef(learner)
            arguments: py::Object[4] = [learner, try seen(asked, part), asked.action, try held(asked, WholeHeld.Together)]
            answer: py::Object = try method(asked, WholeHeld.Unmet, arguments[:])
            defer block:
                Py_DecRef(answer)
            try PythonValues::whole(answer)

        def alike(asked: AskedParts, part: i64, other: i64) -> i64 error[NumberingError]:
            answer: py::Object = try PythonCalls::equality((try PythonCalls::listed(asked.parts, part)), (try PythonCalls::listed(asked.parts, other)))
            defer block:
                Py_DecRef(answer)
            same: bool = try PythonCalls::truth(answer)
            1 if same else 0

        # Asks for the parts of a whole and adds them.
        def add_parts(asked: AskedParts, whole: py::Object, numbers: py::Object, names: mutable darray[i64]&) -> void error[NumberingError] can[Memory.Allocate]:
            given: py::Object = get PyObject_CallOneArg((try held(asked, WholeHeld.Parts)), whole) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            items: py::Object = get PyMapping_Items(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(items)
            try add_items(items, asked.parts, numbers, names)

        # The parts of a whole in the place of those that the list has.
        def lay_out(asked: AskedParts, whole: py::Object) -> i64 error[NumberingError]:
            given: py::Object = get PyObject_CallOneArg((try held(asked, WholeHeld.Parts)), whole) else raise NumberingError.Raised
            defer block:
                Py_DecRef(given)
            values: py::Object = get PyMapping_Values(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(values)
            try PythonCalls::shorten(asked.parts, 0)
            for at in 0..<PyList_Size(values):
                try PythonCalls::append_new(asked.parts, (get PySequence_Tuple(try PythonCalls::listed(values, at.i64())) else raise NumberingError.Raised))
            PyList_Size(values).i64()

        # The numbers of the names of some wholes' parts, and where those of each whole end.
        def named(asked: AskedParts, wholes: py::Object, numbers: py::Object) -> (names: darray[i64], ends: darray[i64]) error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(wholes) |names: darray[i64] = [], ends: darray[i64] = []| -> (names, ends):
                try add_parts(asked, (try PythonValues::item(wholes, at)), numbers, &names)
                ends.push(names.count.i64())

module PythonTurns:
    private:
        # What a chooser holds against a situation and an action, a tuple which is the caller's to let go.
        def asked(chooser: py::Object, pair: py::Object) -> py::Object error[NumberingError]:
            answer: py::Object = get PyObject_CallObject(chooser, pair) else raise NumberingError.Raised
            defer block:
                Py_DecRef(answer)
            get PySequence_Tuple(answer) else raise NumberingError.Raised

        def add_all(given: py::Object, held: mutable darray[f64]&) -> void error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyTuple_Size(given) |held|:
                held.push(PyFloat_AsDouble(try PythonValues::item(given, at)))
            raise NumberingError.Raised if PyErr_Occurred() != null

    public:
        # A candidate, which is a tuple of a situation and an action.
        def pair_of(pairs: py::Object, candidate: i64) -> (situation: py::Object, action: py::Object) error[NumberingError]:
            pair: py::Object = try PythonValues::item(pairs, candidate.isize())
            (try PythonValues::item(pair, 0), try PythonValues::item(pair, 1))

        def against(choosers: py::Object, pairs: py::Object, chooser: i64, candidate: i64, held: mutable darray[f64]&) -> void error[NumberingError] can[Memory.Allocate]:
            given: py::Object = try asked((try PythonValues::item(choosers, chooser.isize())), (try PythonValues::item(pairs, candidate.isize())))
            defer block:
                Py_DecRef(given)
            try add_all(given, held)

        # Adds what each chooser holds against a situation and an action, a tuple of both, to a list.
        def heard(choosers: py::Object, pair: py::Object, held: py::Object) -> void error[NumberingError]:
            for at in 0..<PyTuple_Size(choosers):
                given: py::Object = try asked((try PythonValues::item(choosers, at)), pair)
                defer block:
                    Py_DecRef(given)
                for place in 0..<PyTuple_Size(given):
                    raise NumberingError.Raised if PyList_Append(held, (try PythonValues::item(given, place))) != 0

handler static PartsPython(asked: AskedParts) for PartCaller:
    def votes(part: i64, votes: mutable PartVotes&) -> i64:
        catch PythonWholes::votes(asked, part, votes):
            _: 0
            error _: -1

    def judge(part: i64, good: bool) -> i64:
        catch PythonWholes::judge(asked, part, good):
            _: 0
            error _: -1

    def unmet(part: i64) -> i64:
        catch PythonWholes::unmet(asked, part):
            count: count
            error _: -1

    def alike(part: i64, other: i64) -> i64:
        catch PythonWholes::alike(asked, part, other):
            answer: answer
            error _: -1

# Adds what the parts of a whole say against it.
def hold_against(asked: AskedParts, whole: py::Object, held: mutable darray[f64]&) -> void error[WholeError] can[Memory.Allocate]:
    count: i64 =
        catch PythonWholes::lay_out(asked, whole):
            count: count
            error _: raise WholeError.Stopped
    can PartCaller with PartsPython(asked):
        bad, weight = try Wholes::against(count)
        held.extend([bad.f64(), weight])

# The one chooser that judges wholes by their parts, asked about pairs of a situation and an action.
handler static WholesPython(caller: py::Object, pairs: py::Object, parts: py::Object) for ChooserCaller:
    def against(chooser: i64, candidate: i64, held: mutable darray[f64]&) -> i64:
        catch PythonTurns::pair_of(pairs, candidate):
            pair:
                catch hold_against(AskedParts{caller: caller, action: pair.action, parts: parts}, pair.situation, held):
                    _: 0
                    error _: -1
            error _: -1

handler static ChoosersPython(choosers: py::Object, pairs: py::Object) for ChooserCaller:
    def against(chooser: i64, candidate: i64, held: mutable darray[f64]&) -> i64:
        catch PythonTurns::against(choosers, pairs, chooser, candidate, held):
            _: 0
            error _: -1
