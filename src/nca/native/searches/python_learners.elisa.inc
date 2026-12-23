"""Learners of a Python caller, asked here for what they learn from some cases and what that answers on others."""
include "../public/learned/portfolio.elisa"
include "../credit/calls.elisa.inc"

extern PyErr_ExceptionMatches(kind: py::Object) -> i32
extern PyErr_Clear() -> void
extern PySequence_Tuple(value: py::Object) -> py::Object?

# What the tuple of a caller holds whose learners are ranked.
const enum RankingHeld of i64:
    # The learners, functions of the contract, a list of cases and one of their labels, and a list with a place for what each
    # learned.
    Learners = 0
    Contract = 1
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

        # A list of the values of a tuple at these places, which is the caller's to let go.
        def chosen(values: py::Object, places: view[usize]) -> py::Object error[NumberingError]:
            made: py::Object = get PyList_New(places.len.isize()) else raise NumberingError.Raised
            for place, chosen in places.enumerate():
                value: py::Object = try PythonValues::item(values, chosen.isize())
                Py_IncRef(value)
                raise NumberingError.Raised if PyList_SetItem(made, place.isize(), value) != 0
            made

        # What a learner is called with, which is the caller's to let go.
        def lesson(caller: py::Object, cases: view[usize]) -> py::Object error[NumberingError]:
            made: py::Object = get PyTuple_New(3) else raise NumberingError.Raised
            _ =
                contract: py::Object = try held(caller, RankingHeld.Contract)
                Py_IncRef(contract)
                raise NumberingError.Raised if PyTuple_SetItem(made, 0, contract) != 0
            raise NumberingError.Raised if PyTuple_SetItem(made, 1, try chosen((try held(caller, RankingHeld.Cases)), cases)) != 0
            raise NumberingError.Raised if PyTuple_SetItem(made, 2, try chosen((try held(caller, RankingHeld.Labels)), cases)) != 0
            made

        # Keeps what a learner made of its cases, and says whether it made something.
        def learn(caller: py::Object, learner: isize, cases: view[usize]) -> bool error[NumberingError]:
            _ =
                given: py::Object = try lesson(caller, cases)
                defer block:
                    Py_DecRef(given)
                learned: py::Object = get PyObject_CallObject((try PythonValues::item((try held(caller, RankingHeld.Learners)), learner)), given) else raise NumberingError.Raised
                raise NumberingError.Raised if PyList_SetItem((try held(caller, RankingHeld.Learned)), learner, learned) != 0
            Py_IsNone(try PythonCalls::listed((try held(caller, RankingHeld.Learned)), learner.i64())) == 0

        # The inputs of a case in a tuple, which is the caller's to let go.
        def inputs_of(caller: py::Object, case: i64) -> py::Object error[NumberingError]:
            cases: py::Object = try held(caller, RankingHeld.Cases)
            return try PythonCalls::sliced(cases, case, case + 1) if not try PythonCalls::truth(try held(caller, RankingHeld.Several))
            get PySequence_Tuple(try PythonValues::item(cases, case.isize())) else raise NumberingError.Raised

        def right(caller: py::Object, learner: i64, case: i64) -> bool error[NumberingError]:
            inputs: py::Object = try inputs_of(caller, case)
            defer block:
                Py_DecRef(inputs)
            answer: py::Object = try PythonCalls::said((try held(caller, RankingHeld.Invoke)), (try PythonCalls::listed((try held(caller, RankingHeld.Learned)), learner)), inputs)
            defer block:
                Py_DecRef(answer)
            told: py::Object = try PythonCalls::called((try held(caller, RankingHeld.Agree)), answer, (try PythonValues::item((try held(caller, RankingHeld.Labels)), case.isize())))
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

        # An error that counts as a wrong answer is forgotten, and any other ends the ranking.
        def failed(caller: py::Object) -> bool error[PortfolioError]:
            catch held(caller, RankingHeld.Failures):
                failures:
                    raise PortfolioError.Stopped if PyErr_ExceptionMatches(failures) == 0
                    PyErr_Clear()
                    false
                error _: raise PortfolioError.Stopped

    public:
        def learned(caller: py::Object, learner: usize, cases: view[usize]) -> bool error[PortfolioError]:
            catch learn(caller, learner.isize(), cases):
                made: made
                error _: try failed(caller)

        def answered(caller: py::Object, learner: usize, case: usize) -> bool error[PortfolioError]:
            catch right(caller, learner.i64(), case.i64()):
                told: told
                error _: try failed(caller)

handler static AskedLearners(caller: py::Object) for OfferedLearners:
    def learn(learner: usize, cases: view[usize]) -> bool error[PortfolioError]:
        try PythonLearners::learned(caller, learner, cases)

    def right(learner: usize, case: usize) -> bool error[PortfolioError]:
        try PythonLearners::answered(caller, learner, case)
