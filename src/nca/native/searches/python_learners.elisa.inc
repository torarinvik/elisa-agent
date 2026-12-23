"""Learners of a Python caller, asked here for what they learn from some cases and what that answers on others."""
include "./subjects.elisa.inc"
include "../credit/calls.elisa.inc"

extern PyErr_ExceptionMatches(kind: py::Object) -> i32
extern PyErr_Clear() -> void
extern PySequence_Tuple(value: py::Object) -> py::Object?

# What the tuple of a caller holds whose learners are ranked.
const enum RankingHeld of i64:
    # The learners, functions of what `Lesson` has in a tuple, and a list with a place for what each learned.
    Learners = 0
    Lesson = 1
    Learned = 2
    # The cases and their labels: tuples. A case is one input, or with `Several` the inputs in a sequence.
    Cases = 3
    Labels = 4
    Several = 5
    # What runs an expert on inputs, and what says whether an answer is right for a label.
    Invoke = 6
    Agree = 7
    # The kinds of errors that count as an answer that is wrong.
    Failures = 8

module PythonLearners:
    private:
        def held(caller: py::Object, place: RankingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        # Keeps what a learner made of its cases, and says whether it made something.
        def learn(caller: py::Object, learner: i64) -> i64 error[NumberingError]:
            _ =
                learned: py::Object = get PyObject_CallObject((try PythonValues::item((try held(caller, RankingHeld.Learners)), learner.isize())), (try held(caller, RankingHeld.Lesson))) else raise NumberingError.Raised
                raise NumberingError.Raised if PyList_SetItem((try held(caller, RankingHeld.Learned)), learner.isize(), learned) != 0
            1 if Py_IsNone(try PythonCalls::listed((try held(caller, RankingHeld.Learned)), learner)) == 0 else 0

        # The inputs of a case in a tuple, which is the caller's to let go.
        def inputs_of(caller: py::Object, case: i64) -> py::Object error[NumberingError]:
            cases: py::Object = try held(caller, RankingHeld.Cases)
            return try PythonCalls::sliced(cases, case, case + 1) if not try PythonCalls::truth(try held(caller, RankingHeld.Several))
            get PySequence_Tuple(try PythonValues::item(cases, case.isize())) else raise NumberingError.Raised

        def right(caller: py::Object, learner: i64, case: i64) -> i64 error[NumberingError]:
            inputs: py::Object = try inputs_of(caller, case)
            defer block:
                Py_DecRef(inputs)
            answer: py::Object = try PythonCalls::said((try held(caller, RankingHeld.Invoke)), (try PythonCalls::listed((try held(caller, RankingHeld.Learned)), learner)), inputs)
            defer block:
                Py_DecRef(answer)
            told: py::Object = try PythonCalls::called((try held(caller, RankingHeld.Agree)), answer, (try PythonValues::item((try held(caller, RankingHeld.Labels)), case.isize())))
            defer block:
                Py_DecRef(told)
            1 if (try PythonCalls::truth(told)) else 0

        # 0 for an error that counts as a wrong answer, which is then forgotten, and less for any other.
        def failed(caller: py::Object) -> i64:
            catch held(caller, RankingHeld.Failures):
                failures:
                    if PyErr_ExceptionMatches(failures) != 0:
                        PyErr_Clear()
                        0
                    else:
                        -1
                error _: -1

    public:
        def ask(caller: py::Object, learner: i64, case: i64) -> i64:
            if case < 0:
                catch learn(caller, learner):
                    made: made
                    error _: failed(caller)
            else:
                catch right(caller, learner, case):
                    told: told
                    error _: failed(caller)

handler static AskedLearners(caller: py::Object) for SubjectCaller:
    def ask(subject: i64, case: i64) -> i64:
        PythonLearners::ask(caller, subject, case)
