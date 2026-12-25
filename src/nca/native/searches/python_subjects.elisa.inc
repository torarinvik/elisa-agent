"""
Hypotheses that are functions of a Python caller, asked here one after another. Answers are numbered, equal ones alike.
"""
include "../public/searching/agreeing_hypotheses.elisa"
include "../public/searching/narrowing.elisa"
include "../credit/calls.elisa.inc"

extern PyObject_RichCompareBool(left: py::Object, right: py::Object, operation: i32) -> i32
extern PyErr_ExceptionMatches(kind: py::Object) -> i32
extern PyErr_Clear() -> void

# What the tuple of a caller holds whose hypotheses are to agree with observations.
const enum AgreeingHeld of i64:
    Hypotheses = 0
    # The inputs or, with what was observed, the cases: a tuple.
    Cases = 1
    # Whether each observation is a tuple with the part of each family.
    Joint = 2
    # The kind of error by which a hypothesis gives no answer.
    Unresolved = 3
    # Lists of the answers met since the last beginning, and of the first of each family.
    Answers = 4
    Firsts = 5

# What the tuple of a caller holds whose hypotheses are narrowed on labelled cases.
const enum NarrowingHeld of i64:
    # A list of hypotheses, and a tuple of cases, each an input and its label.
    Narrowed = 0
    Labelled = 1
    # What runs a hypothesis on an input, and what makes an answer hashable.
    Run = 2
    Key = 3
    # A list for the key of the label in hand.
    Label = 4

# The same taken apart.
struct PythonGoal:
    hypotheses: py::Object
    cases: py::Object
    run: py::Object
    key: py::Object
    # A list that keeps the key of the label in hand, this key, and the input that the label is for.
    held: py::Object
    label: mutable py::Object
    input: mutable py::Object

module PythonSubjects:
    private:
        const Equal: i32 = 2
        const Unequal: i32 = 3
        const Agreeing: i64 = 0

        def held(caller: py::Object, place: i64) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.isize())

        # What a hypothesis answers on an input, which is the caller's to let go.
        def said(caller: py::Object, part: i64, input: py::Object) -> py::Object error[NumberingError]:
            hypotheses: py::Object = try held(caller, AgreeingHeld.Hypotheses.i64())
            get PyObject_CallOneArg((try PythonValues::item(hypotheses, part.isize())), input) else raise NumberingError.Raised

        def differs(answer: py::Object, other: py::Object) -> bool error[NumberingError]:
            told: py::Object = get PyObject_RichCompare(answer, other, Unequal) else raise NumberingError.Raised
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

        # Whether two values are equal, as Python says it. The shorter call takes a value to be equal to itself, which not
        # every value is.
        def equals(answer: py::Object, other: py::Object) -> bool error[NumberingError]:
            if answer != other:
                alike: i32 = PyObject_RichCompareBool(answer, other, Equal)
                raise NumberingError.Raised if alike < 0
                return alike != 0
            told: py::Object = try PythonCalls::equality(answer, other)
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

        # What was observed in a case for the part of a family.
        def observed(caller: py::Object, family: i64, case: py::Object) -> py::Object error[NumberingError]:
            whole: py::Object = try PythonValues::item(case, 1)
            return whole if not try PythonCalls::truth(try held(caller, AgreeingHeld.Joint.i64()))
            try PythonValues::item(whole, family.isize())

        # The place of a value in a list, to which it is added where it equals none.
        def number_among(values: py::Object, value: py::Object) -> i64 error[NumberingError]:
            for number in 0..<PyList_Size(values).i64():
                return number if try equals((try PythonCalls::listed(values, number)), value)
            raise NumberingError.Raised if PyList_Append(values, value) != 0
            PyList_Size(values).i64() - 1

        # Keeps the first answer of a family.
        def note_first(caller: py::Object, family: i64, answer: py::Object) -> void error[NumberingError]:
            firsts: py::Object = try held(caller, AgreeingHeld.Firsts.i64())
            return if PyList_Size(firsts).i64() > family
            raise NumberingError.Raised if PyList_Append(firsts, answer) != 0

    public:
        # Whether a hypothesis answers as was observed. One that gives no answer does not.
        def agrees(caller: py::Object, family: i64, part: i64, case: i64) -> bool error[NumberingError]:
            cases: py::Object = try held(caller, AgreeingHeld.Cases.i64())
            one: py::Object = try PythonValues::item(cases, case.isize())
            catch said(caller, part, (try PythonValues::item(one, 0))):
                answer:
                    defer block:
                        Py_DecRef(answer)
                    not try differs(answer, (try observed(caller, family, one)))
                error reason:
                    raise reason if PyErr_ExceptionMatches(try held(caller, AgreeingHeld.Unresolved.i64())) == 0
                    PyErr_Clear()
                    false

        # The number of what a hypothesis answers on an input.
        def answer(caller: py::Object, family: i64, part: i64, input: i64) -> i64 error[NumberingError]:
            cases: py::Object = try held(caller, AgreeingHeld.Cases.i64())
            given: py::Object = try said(caller, part, (try PythonValues::item(cases, input.isize())))
            defer block:
                Py_DecRef(given)
            try note_first(caller, family, given)
            try number_among((try held(caller, AgreeingHeld.Answers.i64())), given)

        def forget_answers(caller: py::Object) -> void error[NumberingError]:
            try PythonCalls::shorten((try held(caller, AgreeingHeld.Answers.i64())), 0)

        # The number of an answer's key.
        def key_number(key: py::Object, answer: py::Object, numbers: py::Object) -> i64 error[NumberingError]:
            named: py::Object = get PyObject_CallOneArg(key, answer) else raise NumberingError.Raised
            defer block:
                Py_DecRef(named)
            try PythonValues::value_number(named, numbers, PyDict_Size(numbers).i64())

        def goal(caller: py::Object) -> PythonGoal error[NumberingError]:
            hypotheses: py::Object = try held(caller, NarrowingHeld.Narrowed.i64())
            cases: py::Object = try held(caller, NarrowingHeld.Labelled.i64())
            run: py::Object = try held(caller, NarrowingHeld.Run.i64())
            key: py::Object = try held(caller, NarrowingHeld.Key.i64())
            PythonGoal{hypotheses: hypotheses, cases: cases, run: run, key: key, held: (try held(caller, NarrowingHeld.Label.i64())), label: key, input: key}

        # Keeps the key of the label of a case.
        def labelled(goal: mutable PythonGoal&, case: i64) -> void error[NumberingError]:
            one: py::Object = try PythonValues::item(goal.cases, case.isize())
            goal.input <- try PythonValues::item(one, 0)
            goal.label <- get PyObject_CallOneArg(goal.key, (try PythonValues::item(one, 1))) else raise NumberingError.Raised
            raise NumberingError.Raised if PyList_SetItem(goal.held, 0, goal.label) != 0

        # Whether a hypothesis answers the case in hand as its label does.
        def agreeing(goal: PythonGoal&, hypothesis: i64) -> bool error[NumberingError]:
            answer: py::Object = try PythonCalls::called(goal.run, (try PythonCalls::listed(goal.hypotheses, hypothesis)), goal.input)
            defer block:
                Py_DecRef(answer)
            named: py::Object = get PyObject_CallOneArg(goal.key, answer) else raise NumberingError.Raised
            defer block:
                Py_DecRef(named)
            try equals(named, goal.label)

        # The numbers of the keys of a list of answers.
        def key_numbers(key: py::Object, answers: py::Object, numbers: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            [try key_number(key, (try PythonCalls::listed(answers, at)), numbers) for at in 0..<PyList_Size(answers).i64()]

# What a function raises ends the search.
handler static AskedHypotheses(caller: py::Object) for AgreementHost:
    def agrees(family: usize, part: usize, case: usize) -> bool error[AgreementError]:
        catch PythonSubjects::agrees(caller, family.i64(), part.i64(), case.i64()):
            told: told
            error _: raise AgreementError.Stopped

    def answer(family: usize, part: usize, input: usize) -> ValueKey error[AgreementError]:
        catch PythonSubjects::answer(caller, family.i64(), part.i64(), input.i64()):
            number: ValueKey{number: number.usize()}
            error _: raise AgreementError.Stopped

    def begin() -> void:
        catch PythonSubjects::forget_answers(caller):
            _: pass
            error _: pass

# The label of the case in hand has one key, and every answer that differs from it another.
handler static AskedNarrowing(goal: mutable PythonGoal&) for NarrowingHost:
    def label(case: usize) -> ValueKey error[NarrowingError]:
        catch PythonSubjects::labelled(goal, case.i64()):
            _: ValueKey{number: 0}
            error _: raise NarrowingError.Stopped

    def answer(hypothesis: usize, case: usize) -> ValueKey error[NarrowingError]:
        catch PythonSubjects::agreeing(goal, hypothesis.i64()):
            alike: ValueKey{number: 0 if alike else 1}
            error _: raise NarrowingError.Stopped
