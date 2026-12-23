"""Climbs of ladders, and what an answer reads, as a Python caller's functions tell them. What such a function raises ends the call."""
include "./selective.elisa.inc"
include "../decoding_parts/python_numbers.elisa.inc"

struct ClimbedAnswer:
    # The rung that each item was read with last.
    levels: darray[i64]
    bound: f64
    spent: f64
    available: bool
    abstained: bool

# The items of a selection: which element each reads, and with which reader. The candidate is -1 where nothing is read of any.
struct ChosenReads:
    candidate: i64
    elements: darray[i64]
    readers: darray[i64]

module PythonClimbs:
    private:
        const Settled: i64 = -1
        const Undetermined: i64 = -2

        # Charges the items of one tuple what another says.
        def charge(account: mutable HostAccount&, items: py::Object, charges: py::Object) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            raise NumberingError.Malformed if PyTuple_Size(items) != PyTuple_Size(charges)
            for at in 0..<PyTuple_Size(items) |account|:
                account.items.push(try PythonValues::whole(try PythonValues::item(items, at)))
                account.charges.push(try PythonNumbers::real(try PythonValues::item(charges, at)))

    public:
        # The functions of a climb's host, in the order that `CallerClimb` calls them by.
        def function(host: py::Object, place: isize) -> py::Object error[NumberingError]:
            try PythonValues::item(host, place)

        def asked_real(host: py::Object, place: isize, first: darray[i64], then: darray[f64]) -> f64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            try PythonNumbers::real_answer(try PythonNumbers::told((try function(host, place)), first, then))

        def done(host: py::Object, place: isize, first: darray[i64], then: darray[f64]) -> void error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            Py_DecRef(try PythonNumbers::told((try function(host, place)), first, then))

        # An answer is a state, the items and what they are charged. The state is an item whose rung cannot tell its risk, or one
        # of the numbers above.
        def account(host: py::Object, account: mutable HostAccount&) -> AccountState error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            answer: py::Object = try PythonNumbers::told((try function(host, 2)), [], [])
            defer block:
                Py_DecRef(answer)
            try charge(account, (try PythonValues::item(answer, 1)), (try PythonValues::item(answer, 2)))
            state: i64 = try PythonValues::whole(try PythonValues::item(answer, 0))
            AccountState.Settled if state == Settled else AccountState.Undetermined if state == Undetermined else AccountState.Unavailable(state)

        def floor(host: py::Object, settled: view[i64]) -> f64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            items: py::Object = try PythonNumbers::wholes(settled)
            defer block:
                Py_DecRef(items)
            arguments: py::Object[1] = [items]
            try PythonNumbers::real_answer(try PythonCalls::applied((try function(host, 4)), arguments[:]))

        def stops(host: py::Object, policy: i64, state: RefinementState) -> bool error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            try PythonNumbers::truth_answer(try PythonNumbers::told((try function(host, 5)), [policy], [state.bound, state.open, state.spent]))

        def whole(host: py::Object, place: isize, first: i64, second: i64) -> i64 error[NumberingError] can[Memory.Allocate, Abort.Panic]:
            try PythonNumbers::whole_answer(try PythonNumbers::told((try function(host, place)), [first, second], []))

handler static CallerClimb(host: py::Object) for ClimbHost:
    def read(item: i64, rung: i64) -> void error[ClimbError]:
        try PythonClimbs::done(host, 0, [item, rung], []) else raise ClimbError.Host

    def charge(item: i64) -> f64 error[ClimbError]:
        try PythonClimbs::asked_real(host, 1, [item], []) else raise ClimbError.Host

    def account(account: mutable HostAccount&) -> AccountState error[ClimbError]:
        try PythonClimbs::account(host, account) else raise ClimbError.Host

    def reached(state: RefinementState) -> void error[ClimbError]:
        try PythonClimbs::done(host, 3, [], [state.bound, state.spent]) else raise ClimbError.Host

    def floor(settled: view[i64]) -> f64 error[ClimbError]:
        try PythonClimbs::floor(host, settled) else raise ClimbError.Host

    def stops(policy: i64, state: RefinementState) -> bool error[ClimbError]:
        try PythonClimbs::stops(host, policy, state) else raise ClimbError.Host

    def score(candidate: ClimbCandidate) -> f64 error[ClimbError]:
        try PythonClimbs::asked_real(host, 6, [candidate.item.i64()], [candidate.charge, candidate.cost]) else raise ClimbError.Host

# The host answers with numbers below nought where there is no further candidate or nothing is read.
handler static CallerSelection(host: py::Object) for SelectionHost:
    def elements(candidate: i64) -> i64? error[SelectionError]:
        count: i64 = try PythonClimbs::whole(host, 0, candidate, 0) else raise SelectionError.Host
        null if count < 0 else count

    def demand(candidate: i64, element: i64) -> i64? error[SelectionError]:
        number: i64 = try PythonClimbs::whole(host, 1, candidate, element) else raise SelectionError.Host
        null if number < 0 else number

    # The host keeps the decisions itself.
    def decision(reader: i64, demand: i64, classes: mutable darray[i64]&, sizes: mutable darray[i64]&) -> bool error[SelectionError]:
        (try PythonClimbs::whole(host, 2, reader, demand) else raise SelectionError.Host) >= 0

module ClimbBinding:
    private:
        def order_of(number: i64) -> ClimbOrder error[ClimbError]:
            match number:
                0: ClimbOrder.ByCharge
                1: ClimbOrder.ByCost
                2: ClimbOrder.ByScore
                _: raise ClimbError.Shape

        def answers(plan: ClimbPlan, targets: view[f64], policies: usize, host: py::Object) -> darray[RefinementAnswer] error[ClimbError] can[Memory.Allocate, Abort.Panic]:
            can ClimbHost with CallerClimb(host):
                return try Climbs::answers(plan, targets) if policies == 0 else try Climbs::answers_until(plan, targets[0], policies)

        def flat(answers: darray[RefinementAnswer]) -> darray[ClimbedAnswer] can[Memory.Allocate, Abort.Panic]:
            [ClimbedAnswer{levels: answer.levels.clone(), bound: answer.state.bound, spent: answer.state.spent, available: answer.available, abstained: answer.abstained} for answer in answers]

    public:
        # One answer for each target, or at the first target for each of the host's stopping policies where there are any.
        def climbed(heights: view[i64], costs: view[f64], start: usize, order: i64, certified: bool, early: bool, floored: bool, targets: view[f64], policies: usize, host: py::Object) -> darray[ClimbedAnswer] error[ClimbError] can[Memory.Allocate, Abort.Panic]:
            raise ClimbError.Shape if targets.len == 0
            plan: ClimbPlan = ClimbPlan{heights: heights, costs: costs, start: start, order: try order_of(order), certified: certified, early: early, floored: floored}
            flat(try answers(plan, targets, policies, host))

        def chosen(readers: i64, host: py::Object) -> ChosenReads error[SelectionError] can[Memory.Allocate, Abort.Panic]:
            raise SelectionError.Shape if readers < 1
            can SelectionHost with CallerSelection(host):
                selection: Selection = get (try Selective::chosen(readers)) else return ChosenReads{candidate: -1, elements: [], readers: []}
                return ChosenReads{candidate: selection.candidate, elements: [item.element for item in selection.items], readers: [item.reader for item in selection.items]}
