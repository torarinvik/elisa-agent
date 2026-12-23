"""
Searches for a vote over routes that a Python caller offers. Its routes, cases and judgements stay Python's and are asked for
here. What a function raises ends the search and is raised by the call.
"""
include "../../public/certified_votes.elisa"
include "./python_acquisition.elisa.inc"

extern PyFloat_FromDouble(value: f64) -> py::Object?

# What the tuple of a caller holds that searches for a vote.
const enum VoteHeld of i64:
    # Lists: the routes of the vote, the cases of its test, each its inputs and a label, the answers to the last case, and
    # the first case that failed, how many routes agreed about it, and what they answered if they did.
    Routes = 0
    Cases = 1
    Answers = 2
    Failed = 3
    # A list of what the failed tests of this search taught.
    Lessons = 4
    # Functions: a further route for a tuple of routes, or revised routes for their most and a tuple of lessons, or None.
    Propose = 5
    Sample = 6
    # The distinct answers of routes to inputs, and the number of each answer that a route gave.
    Ask = 7
    Agree = 8
    # What a failed test teaches, and what is told of it, or None.
    Teach = 9
    Feedback = 10

module PythonVoting:
    private:
        def held(caller: py::Object, place: VoteHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(caller, place.i64().isize())

        # The first values of a list in a tuple that is the caller's to let go.
        def first_ones(values: py::Object, count: i64) -> py::Object error[NumberingError]:
            whole: py::Object = try all_of(values)
            defer block:
                Py_DecRef(whole)
            try PythonCalls::sliced(whole, 0, count)

        def all_of(values: py::Object) -> py::Object error[NumberingError]:
            get PySequence_Tuple(values) else raise NumberingError.Raised

        def grown(caller: py::Object) -> void error[NumberingError]:
            routes: py::Object = try all_of(try held(caller, VoteHeld.Routes))
            defer block:
                Py_DecRef(routes)
            route: py::Object = get PyObject_CallOneArg((try held(caller, VoteHeld.Propose)), routes) else raise NumberingError.Raised
            defer block:
                Py_DecRef(route)
            if Py_IsNone(route) == 0:
                raise NumberingError.Raised if PyList_Append((try held(caller, VoteHeld.Routes)), route) != 0

        # Puts revised routes in place of the vote's, or leaves it without any.
        def revised(caller: py::Object, most: i64) -> void error[NumberingError] can[Abort.Panic]:
            routes: py::Object =
                cap: py::Object = try PythonCalls::integer(most)
                defer block:
                    Py_DecRef(cap)
                lessons: py::Object = try all_of(try held(caller, VoteHeld.Lessons))
                defer block:
                    Py_DecRef(lessons)
                arguments: py::Object[2] = [cap, lessons]
                try PythonCalls::applied((try held(caller, VoteHeld.Propose)), arguments[:])
            defer block:
                Py_DecRef(routes)
            try PythonCalls::shorten((try held(caller, VoteHeld.Routes)), 0)
            if Py_IsNone(routes) == 0:
                _ = try PythonCases::extended((try held(caller, VoteHeld.Routes)), routes)

        # What a failed test teaches, which the caller has to let go.
        def lesson(caller: py::Object, test: RejectedVote) -> py::Object error[NumberingError] can[Abort.Panic]:
            routes: py::Object = try all_of(try held(caller, VoteHeld.Routes))
            defer block:
                Py_DecRef(routes)
            level: py::Object = get PyFloat_FromDouble(test.level) else raise NumberingError.Raised
            defer block:
                Py_DecRef(level)
            drawn: py::Object = try PythonCalls::integer(test.drawn)
            defer block:
                Py_DecRef(drawn)
            controls: py::Object = try first_ones((try held(caller, VoteHeld.Cases)), test.controls)
            defer block:
                Py_DecRef(controls)
            training: py::Object = try first_ones((try held(caller, VoteHeld.Cases)), test.training)
            defer block:
                Py_DecRef(training)
            arguments: py::Object[6] = [routes, try held(caller, VoteHeld.Failed), level, drawn, controls, training]
            try PythonCalls::applied((try held(caller, VoteHeld.Teach)), arguments[:])

    public:
        def propose(caller: py::Object, growth: VoteGrowth, most: i64) -> i64 error[NumberingError] can[Abort.Panic]:
            if growth == VoteGrowth.Growing:
                try grown(caller)
            else:
                try revised(caller, most)
            PyList_Size(try held(caller, VoteHeld.Routes)).i64()

        def draw(caller: py::Object, count: i64) -> i64 error[NumberingError]:
            wanted: py::Object = try PythonCalls::integer(count)
            defer block:
                Py_DecRef(wanted)
            came: py::Object = get PyObject_CallOneArg((try held(caller, VoteHeld.Sample)), wanted) else raise NumberingError.Raised
            defer block:
                Py_DecRef(came)
            return 0 if Py_IsNone(came) != 0
            try PythonCases::extended((try held(caller, VoteHeld.Cases)), came)

        def answers(caller: py::Object, case: i64, answers: mutable view[i64]) -> void error[NumberingError] can[Abort.Panic]:
            said: py::Object =
                arguments: py::Object[2] = [try held(caller, VoteHeld.Routes), try PythonCases::part((try held(caller, VoteHeld.Cases)), case, 0)]
                try PythonCalls::applied((try held(caller, VoteHeld.Ask)), arguments[:])
            defer block:
                Py_DecRef(said)
            distinct: i64 =
                kept: py::Object = try held(caller, VoteHeld.Answers)
                try PythonCalls::shorten(kept, 0)
                try PythonCases::extended(kept, (try PythonValues::item(said, 0)))
            numbers: py::Object = try all_of(try PythonValues::item(said, 1))
            defer block:
                Py_DecRef(numbers)
            # A vote only counts the answers, so it does not matter which routes gave them.
            raise NumberingError.Malformed if PyTuple_Size(numbers).i64() > answers.len.i64()
            for place in 0..<PyTuple_Size(numbers) |answers|:
                number: i64 = try PythonValues::whole(try PythonValues::item(numbers, place))
                raise NumberingError.Malformed if number < 0 or number >= distinct
                answers[place.usize()] <- number

        def right(caller: py::Object, case: i64, answer: i64) -> bool error[NumberingError]:
            told: py::Object = try PythonCalls::called((try held(caller, VoteHeld.Agree)), (try PythonCalls::listed((try held(caller, VoteHeld.Answers)), answer)), (try PythonCases::part((try held(caller, VoteHeld.Cases)), case, 1)))
            defer block:
                Py_DecRef(told)
            try PythonCalls::truth(told)

        def failing(caller: py::Object, case: i64, answer: i64, agreeing: i64) -> void error[NumberingError]:
            failed: py::Object = try held(caller, VoteHeld.Failed)
            try PythonCalls::shorten(failed, 0)
            raise NumberingError.Raised if PyList_Append(failed, (try PythonCalls::listed((try held(caller, VoteHeld.Cases)), case))) != 0
            try PythonCalls::append_new(failed, (try PythonCalls::integer(agreeing)))
            if answer >= 0:
                raise NumberingError.Raised if PyList_Append(failed, (try PythonCalls::listed((try held(caller, VoteHeld.Answers)), answer))) != 0

        def rejected(caller: py::Object, test: RejectedVote) -> void error[NumberingError] can[Abort.Panic]:
            lesson: py::Object = try lesson(caller, test)
            defer block:
                Py_DecRef(lesson)
            raise NumberingError.Raised if PyList_Append((try held(caller, VoteHeld.Lessons)), lesson) != 0
            feedback: py::Object = try held(caller, VoteHeld.Feedback)
            if Py_IsNone(feedback) == 0:
                Py_DecRef(get PyObject_CallOneArg(feedback, lesson) else raise NumberingError.Raised)

        def forget(caller: py::Object) -> void error[NumberingError]:
            try PythonCalls::shorten((try held(caller, VoteHeld.Cases)), 0)

handler static AskedVoting(caller: py::Object, growth: VoteGrowth) for Voting:
    def propose(held: i64, most: i64) -> i64 error[CertificationError]:
        catch PythonVoting::propose(caller, growth, most):
            routes: routes
            error _: raise CertificationError.Stopped

    def draw(count: i64) -> i64 error[CertificationError]:
        catch PythonVoting::draw(caller, count):
            came: came
            error _: raise CertificationError.Stopped

    def answers(case: i64, answers: mutable view[i64]) -> void error[CertificationError]:
        catch PythonVoting::answers(caller, case, answers):
            _: return
            error _: raise CertificationError.Stopped

    def right(case: i64, answer: i64) -> bool error[CertificationError]:
        catch PythonVoting::right(caller, case, answer):
            right: right
            error _: raise CertificationError.Stopped

    def failing(case: i64, answer: i64, agreeing: i64) -> void error[CertificationError]:
        catch PythonVoting::failing(caller, case, answer, agreeing):
            _: return
            error _: raise CertificationError.Stopped

    def rejected(test: RejectedVote) -> void error[CertificationError]:
        catch PythonVoting::rejected(caller, test):
            _: return
            error _: raise CertificationError.Stopped

    def forget() -> void error[CertificationError]:
        catch PythonVoting::forget(caller):
            _: return
            error _: raise CertificationError.Stopped

struct KeptSearch:
    memory: owned region
    state: mutable EnsembleSearch @memory

struct SearchedRow:
    certified: bool
    level: f64
    cases: i64

def open_search(terms: CertificationTerms, counts: view[i64], controls: i64, training: i64) -> KeptSearch error[CertificationError] can[Memory.Allocate, Abort.Panic]:
    region memory(4096)
    KeptSearch{memory: move memory, state: try EnsembleSearches::opened(terms, counts, controls, training)}

# Searches with the decision that the caller reserved, or the search's next where that is less than nought.
def search_votes(kept: mutable KeptSearch&, caller: py::Object, revising: bool, decision: i64) -> SearchedRow error[CertificationError] can[Memory.Allocate, Abort.Panic]:
    growth: VoteGrowth = VoteGrowth.Revising if revising else VoteGrowth.Growing
    can Voting with AskedVoting(caller, growth):
        can AttemptLog with Reserved(decision):
            outcome: SearchedVote = try EnsembleSearches::searched(&kept.state, growth)
            match outcome:
                SearchedVote.Certified(level, cases): return SearchedRow{certified: true, level: level, cases: cases}
                SearchedVote.Refused(_): return SearchedRow{certified: false, level: 0.0, cases: 0}

# The searches, requests for routes, cases drawn, cases tried, and tests.
def search_counts(kept: KeptSearch&) -> darray[i64] can[Memory.Allocate]:
    [kept.state.decisions, kept.state.requests, kept.state.labels, kept.state.evaluations, kept.state.tests]
