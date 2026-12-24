"""A concept that wonders (THEORY §87.6) for a Python caller, whose functions say what is in question and what could be made."""
include "./python_hypotheses.elisa.inc"
include "./wondering.elisa.inc"

extern PyObject_CallNoArgs(function: py::Object) -> py::Object?

# What the tuple of a caller holds who wonders.
const enum WonderingHeld of i64:
    # What the hypotheses hold: see `KeepingHeld`.
    Keeping = 0
    Memory = 1
    # What gives the test in question or None, and what gives those that could be made, functions of the memory.
    Question = 2
    Tests = 3
    # What the tests that could be made cost and risk: see `TestingHeld`. Its list is filled here.
    Pricing = 4
    # What makes hypotheses from what was shown, or None.
    Maker = 5
    # What came of the test asked for: a function that gives None, or a tuple with the outcome or nothing.
    Answer = 6
    # A list for the hypotheses made up at this step.
    Proposals = 7
    # What says what a test is worth, given its place and the amounts of its offer, or None for the rule.
    Weighing = 8

module WonderingHost:
    private:
        def held(host: py::Object, place: WonderingHeld) -> py::Object error[NumberingError]:
            try PythonValues::item(host, place.i64().isize())

        # What a function of the memory gives, which is the caller's to let go.
        def of_memory(host: py::Object, place: WonderingHeld) -> py::Object error[NumberingError]:
            get PyObject_CallOneArg((try held(host, place)), (try held(host, WonderingHeld.Memory))) else raise NumberingError.Raised

        # Adds the values that an iterable gives to a list.
        def listed(given: py::Object, values: py::Object) -> void error[NumberingError]:
            walk: py::Object = get PyObject_GetIter(given) else raise NumberingError.Raised
            defer block:
                Py_DecRef(walk)
            while true:
                value: py::Object = get PyIter_Next(walk) else break
                try PythonCalls::append_new(values, value)
            raise NumberingError.Raised if PyErr_Occurred() != null

        def rules(host: py::Object, proposals: py::Object) -> darray[ProposedRule] error[NumberingError] can[Memory.Allocate]:
            for at in 0..<PyList_Size(proposals).i64() |rules: darray[ProposedRule] = []| -> rules:
                rules.push(try PythonHypotheses::rule_of((try keeping(host)), (try PythonCalls::listed(proposals, at))))

        # Lists what an iterable of names and rules gives.
        def list_proposals(host: py::Object, made: py::Object, proposals: py::Object) -> void error[NumberingError]:
            walk: py::Object = get PyObject_GetIter(made) else raise NumberingError.Raised
            defer block:
                Py_DecRef(walk)
            while true:
                given: py::Object = get PyIter_Next(walk) else break
                defer block:
                    Py_DecRef(given)
                try PythonCalls::append_new(proposals, (try PythonHypotheses::proposal((try keeping(host)), given)))
            raise NumberingError.Raised if PyErr_Occurred() != null

    public:
        def keeping(host: py::Object) -> py::Object error[NumberingError]:
            try held(host, WonderingHeld.Keeping)

        def pricing(host: py::Object) -> py::Object error[NumberingError]:
            try held(host, WonderingHeld.Pricing)

        def weighing(host: py::Object) -> py::Object error[NumberingError]:
            try held(host, WonderingHeld.Weighing)

        def answer(host: py::Object) -> TestAnswer error[NumberingError]:
            came: py::Object = get PyObject_CallNoArgs(try held(host, WonderingHeld.Answer)) else raise NumberingError.Raised
            defer block:
                Py_DecRef(came)
            return TestAnswer.Unmade if Py_IsNone(came) != 0
            return TestAnswer.Nothing if PyTuple_Size(came) == 0
            TestAnswer.Showed(try PythonHypotheses::new_outcome_number((try keeping(host)), (try PythonValues::item(came, 0))))

        def wanted(host: py::Object) -> i64? error[NumberingError]:
            wanted: py::Object = try of_memory(host, WonderingHeld.Question)
            defer block:
                Py_DecRef(wanted)
            return null if Py_IsNone(wanted) != 0
            try PythonHypotheses::new_test_number((try keeping(host)), wanted)

        def tests(host: py::Object) -> darray[i64] error[NumberingError] can[Memory.Allocate]:
            tested: py::Object = try PythonTests::tested(try held(host, WonderingHeld.Pricing))
            _ =
                given: py::Object = try of_memory(host, WonderingHeld.Tests)
                defer block:
                    Py_DecRef(given)
                try listed(given, tested)
            try PythonHypotheses::numbers((try keeping(host)), KeepingHeld.Tests, tested)

        # What the maker makes of what was shown.
        def proposals(host: py::Object, tests: view[i64], outcomes: view[i64]) -> darray[ProposedRule] error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            proposals: py::Object = try held(host, WonderingHeld.Proposals)
            _ =
                made: py::Object =
                    maker: py::Object = try held(host, WonderingHeld.Maker)
                    return [] if Py_IsNone(maker) != 0
                    shown: py::Object = try PythonHypotheses::shown_by((try keeping(host)), tests, outcomes)
                    defer block:
                        Py_DecRef(shown)
                    get PyObject_CallOneArg(maker, shown) else raise NumberingError.Raised
                defer block:
                    Py_DecRef(made)
                try list_proposals(host, made, proposals)
            try rules(host, proposals)

        def accept(host: py::Object, following: i64, place: usize) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            proposal: py::Object = try PythonCalls::listed((try held(host, WonderingHeld.Proposals)), place.i64())
            try PythonHypotheses::keep_proposal((try keeping(host)), following, proposal)

        def keep(host: py::Object, following: i64, test: i64, outcome: i64) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try PythonHypotheses::keep_shown((try keeping(host)), following, test, outcome)

def pass_address(following: mutable i64&) -> void:
    following[0] <- following[0] + 1

# `following` is the address of the next entry that the caller keeps.
handler static AskedWonders(host: py::Object, following: mutable i64&) for Wonders:
    def answer(test: i64) -> TestAnswer error[ThinkingError]:
        catch WonderingHost::answer(host):
            answer: answer
            error _: raise ThinkingError.Stopped

    def wanted() -> i64? error[ThinkingError]:
        catch WonderingHost::wanted(host):
            wanted: wanted
            error _: raise ThinkingError.Stopped

    def tests() -> darray[i64] error[ThinkingError]:
        catch WonderingHost::tests(host):
            tests: tests
            error _: raise ThinkingError.Stopped

    def proposals(tests: view[i64], outcomes: view[i64]) -> darray[ProposedRule] error[ThinkingError]:
        catch WonderingHost::proposals(host, tests, outcomes):
            rules: rules
            error _: raise ThinkingError.Stopped

    def keep(test: i64, outcome: i64) -> void error[ThinkingError]:
        catch WonderingHost::keep(host, following[0], test, outcome):
            _: pass_address(following)
            error _: raise ThinkingError.Stopped

    def accept(place: usize) -> bool error[ThinkingError]:
        catch WonderingHost::accept(host, following[0], place):
            accepted:
                pass_address(following) if accepted
                accepted
            error _: raise ThinkingError.Stopped

# How far a concept has come and the memory that it lives in, as a class of a Python module owns what it holds.
struct WonderingHandle:
    memory: owned region
    state: mutable WonderingState @memory

module PythonWondering:
    private:
        # Adds what the hypotheses of an opinion are to a list: outcomes, and a test for an asking.
        def give_hypotheses(host: py::Object, supposed: view[Supposed], hypotheses: py::Object) -> void error[NumberingError]:
            keeping: py::Object = try WonderingHost::keeping(host)
            for one in supposed:
                value: py::Object =
                    match one.hypothesis:
                        Hypothesis.Answer(outcome): try PythonHypotheses::outcome_of(keeping, outcome)
                        Hypothesis.Asking(test): try PythonHypotheses::test_of(keeping, test)
                raise NumberingError.Raised if PyList_Append(hypotheses, value) != 0

        def pricing(host: py::Object) -> py::Object error[ThinkingError]:
            catch WonderingHost::pricing(host):
                pricing: pricing
                error _: raise ThinkingError.Stopped

        def weighing(host: py::Object) -> py::Object error[ThinkingError]:
            catch WonderingHost::weighing(host):
                weighing: weighing
                error _: raise ThinkingError.Stopped

        def thought(book: mutable HypothesisBook&, state: mutable WonderingState&, host: py::Object, following: mutable i64&) -> Opinion error[ThinkingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            tested: py::Object = try pricing(host)
            ask: py::Object = try weighing(host)
            rule: WeighingRule = WeighingRule{opportunities: state.rule.opportunities, risk_limit: state.rule.risk_limit}
            can Wonders with AskedWonders(host, following):
                can TestPricing with AskedTests(tested):
                    can OfferWeighing with WeighedInPython(ask, rule):
                        return try WonderingSteps::think(book, state)

    public:
        def opened(opportunities: f64, risk_limit: f64) -> WonderingHandle error[ThinkingError] can[Memory.Allocate]:
            region memory(256)
            WonderingHandle{memory: move memory, state: try WonderingSteps::begun(WonderingRule{opportunities: opportunities, risk_limit: risk_limit})}

        # The chances of the hypotheses held at a step, which `hypotheses` receives.
        def think(book: mutable HypothesisBook&, handle: mutable WonderingHandle&, host: py::Object, hypotheses: py::Object) -> darray[f64] error[ThinkingError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            opinion: Opinion = try thought(book, &handle.state, host, &book.following)
            catch give_hypotheses(host, opinion.supposed[:], hypotheses):
                _: [one.chance for one in opinion.supposed]
                error _: raise ThinkingError.Stopped

        # Whether the last hypothesis given is a test that is asked for.
        def asks(handle: WonderingHandle&) -> bool:
            handle.state.asked is not null

        # The numbers of the tests that showed another outcome than was kept for them.
        def changed(handle: WonderingHandle&) -> darray[i64] can[Memory.Allocate]:
            handle.state.changed.clone()
