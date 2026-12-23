"""
A whole climb of ladders (THEORY §16, §20, §22): items are read, a rung at a time, until their charges meet every target, the
host's policies stop, or no reading can help. `Climbing` decides what is read next. This asks the host for readings, charges and
whatever else only it can tell, and says which state each answer rests on.
"""
include "./climbing.elisa.inc"

struct RefinementState:
    bound: f64
    spent: f64
    # The charges of the items that can still climb.
    open: f64

# Items charged by the host, each at most once.
struct HostAccount:
    items: mutable darray[i64]
    charges: mutable darray[f64]

enum AccountState:
    Settled
    # The readings determine no answer yet.
    Undetermined
    # The item's rung cannot tell the risk of a decision that the account rests on.
    Unavailable(item: i64)

# A state that an answer rests on: the rung that each item was read with last, the charges and the costs.
struct RefinementAnswer:
    levels: darray[i64]
    state: RefinementState
    # Whether the charges have a sum, and whether it misses the target.
    available: bool
    abstained: bool

struct ClimbPlan:
    # How many rungs each item's ladder has, and what they cost, one ladder after another.
    heights: view[i64]
    costs: view[f64]
    # Every item begins at this rung, or at its last, after reading those below.
    start: usize
    order: ClimbOrder
    # The host charges the items by an account of its own; otherwise each by itself.
    certified: bool
    # Give up once the items at their last rung alone are charged too much, or once the host's floor says so.
    early: bool
    floored: bool

# A host that cannot answer raises `ClimbError.Host`, which ends the climb.
effect ClimbHost:
    # Reads an item with a rung of its ladder. Every reading stays.
    def read(item: i64, rung: i64) -> void error[ClimbError]
    # What an item is charged as it was last read, or -1 where its rung cannot tell.
    def charge(item: i64) -> f64 error[ClimbError]
    # Charges the items as they were last read, for `certified` plans.
    def account(account: mutable HostAccount&) -> AccountState error[ClimbError]
    # The state after the first readings and after each further one.
    def reached(state: RefinementState) -> void error[ClimbError]
    # A number below which no reading of the others can bring the charges. Nought forbids nothing.
    def floor(settled: view[i64]) -> f64 error[ClimbError]
    # Whether a stopping policy ends at this state. Called until it does.
    def stops(policy: i64, state: RefinementState) -> bool error[ClimbError]
    # Among items to read next, the one with the greatest score is.
    def score(candidate: ClimbCandidate) -> f64 error[ClimbError]

# The answers so far. Those that are not `taken` rest on no state yet.
struct KeptAnswers:
    answers: mutable darray[RefinementAnswer]
    taken: mutable darray[bool]

# Which state each answer rests on.
module ClimbAnswers:
    public:
        def none(count: usize) -> KeptAnswers can[Memory.Allocate]:
            KeptAnswers{
                answers: [RefinementAnswer{levels: [], state: RefinementState{bound: 0.0, spent: 0.0, open: 0.0}, available: false, abstained: true} for _ in 0..<count],
                taken: [false for _ in 0..<count]}

        def state_of(step: ClimbStep) -> RefinementState:
            RefinementState{bound: step.bound, spent: step.spent, open: step.open}

        def available(step: ClimbStep) -> bool:
            step.bound - step.bound == 0.0

        # Whether the charges have a sum that meets the target.
        def meets(step: ClimbStep, target: f64) -> bool:
            available(step) and step.bound <= target

        # Lets answers rest on this state: those whose target it meets, or all that are open where it is the `last`.
        def keep(earlier: mutable KeptAnswers, targets: view[f64], stopping: bool, step: ClimbStep, climb: Climb, last: bool) -> KeptAnswers error[ClimbError] can[Memory.Allocate, Abort.Panic]:
            for place in 0..<earlier.answers.count |earlier| -> earlier:
                target: f64 = targets[0 if stopping else place]
                if not earlier.taken[place] and (last or (not stopping and meets(step, target))):
                    try rest(&earlier, place, target, step, climb)

        def rest(kept: mutable KeptAnswers&, place: usize, target: f64, step: ClimbStep, climb: Climb) -> void error[ClimbError] can[Memory.Allocate, Abort.Panic]:
            kept.answers[place] <- RefinementAnswer{levels: try Climbing::rungs(climb), state: state_of(step), available: available(step), abstained: not meets(step, target)}
            kept.taken[place] <- true

module Climbs:
    private:
        # Asks the policies that have not stopped, and says whether all have.
        def all_stopped(kept: mutable KeptAnswers&, target: f64, step: ClimbStep, climb: Climb) -> bool error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            for policy in 0..<kept.answers.count |kept|:
                if not kept.taken[policy] and (try ClimbHost.stops(policy.i64(), ClimbAnswers::state_of(step))):
                    try ClimbAnswers::rest(kept, policy, target, step, climb)
            all taken in kept.taken where taken

        # Tells the climb what the item that was read is charged, or every item, and lets the host see the state.
        def charged(climb: Climb, plan: ClimbPlan, item: i64) -> ClimbStep error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            step: ClimbStep = try accounted(climb, plan) if plan.certified else try charged_alone(climb, plan, item)
            try ClimbHost.reached(ClimbAnswers::state_of(step))
            step

        def charged_alone(climb: Climb, plan: ClimbPlan, item: i64) -> ClimbStep error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            charges: darray[f64] = try charges_of(plan.heights.len, -1) if item < 0 else [try ClimbHost.charge(item)]
            try Climbing::advance(climb, charges[:])

        def accounted(climb: Climb, plan: ClimbPlan) -> ClimbStep error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            account: mutable HostAccount = HostAccount{items: [], charges: []}
            state: AccountState = try ClimbHost.account(&account)
            match state:
                AccountState.Settled:
                    raise ClimbError.Charge if any charge in account.charges where not (charge >= 0.0)
                    try Climbing::account(climb, ClimbAccount{items: account.items[:], charges: account.charges[:], settled: true})
                AccountState.Undetermined: try unsettled(climb, plan.heights.len, -1)
                AccountState.Unavailable(missing): try unsettled(climb, plan.heights.len, missing)

        # Without a sum the riskiest item climbs, or the one whose rung could not tell.
        def unsettled(climb: Climb, items: usize, missing: i64) -> ClimbStep error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            every: darray[i64] = [item.i64() for item in 0..<items]
            charges: darray[f64] = try charges_of(items, missing)
            try Climbing::account(climb, ClimbAccount{items: every[:], charges: charges[:], settled: false})

        # What every item is charged by itself, without asking for the one that is known to be `missing`.
        def charges_of(items: usize, missing: i64) -> darray[f64] error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            for item in 0..<items.i64() |charges: darray[f64] = []| -> charges:
                charges.push(-1.0 if item == missing else try ClimbHost.charge(item))

        # Answers what the climb asks for other than a reading.
        def answered(climb: Climb, step: ClimbStep, target: f64, kept: mutable KeptAnswers&) -> ClimbStep error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            if step.state == ClimbState.Scores:
                scored: darray[f64] = try scores(climb)
                return try Climbing::advance(climb, scored[:])
            answer: f64[1] = [try floor_of(climb) if step.state == ClimbState.Floor else 1.0 if (try all_stopped(kept, target, step, climb)) else 0.0]
            try Climbing::advance(climb, answer[:])

        def floor_of(climb: Climb) -> f64 error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            settled: darray[i64] = try Climbing::settled(climb)
            try ClimbHost.floor(settled[:])

        def scores(climb: Climb) -> darray[f64] error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            for candidate in (try Climbing::candidates(climb)) |scores: darray[f64] = []| -> scores:
                scores.push(try ClimbHost.score(candidate))

        # Reads every item up to its first rung.
        def begun(climb: Climb, plan: ClimbPlan, targets: view[f64], stopping: bool) -> ClimbStep error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            try Climbing::begin(climb, plan.heights, plan.costs, plan.start, (min(low, target) for target in targets with low: f64 = targets[0]), ClimbHabits{order: plan.order, early: plan.early, floor: plan.floored, stop: stopping})
            for item, last in (try Climbing::rungs(climb)).enumerate():
                for level in 0..<last + 1:
                    try ClimbHost.read(item.i64(), level)
            try charged(climb, plan, -1)

        def climbed(plan: ClimbPlan, targets: view[f64], count: usize, stopping: bool) -> darray[RefinementAnswer] error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            places: mutable darray[u64] = [0.u64() for _ in 0..<Climbing::places_for(plan.heights.len)]
            numbers: mutable darray[f64] = [0.0 for _ in 0..<Climbing::numbers_for(plan.heights.len, plan.costs.len)]
            climb: Climb = Climb{places: places[:], numbers: numbers[:]}
            kept: mutable KeptAnswers = ClimbAnswers::none(count)
            step: mutable ClimbStep = try begun(climb, plan, targets, stopping)
            while step.state != ClimbState.Answered and step.state != ClimbState.Abstained |kept, step|:
                if step.state == ClimbState.Reading:
                    kept <- try ClimbAnswers::keep(kept, targets, stopping, step, climb, false)
                    try ClimbHost.read(step.item.i64(), step.rung.i64())
                    step <- try charged(climb, plan, step.item.i64())
                else:
                    step <- try answered(climb, step, targets[0], &kept)
            (try ClimbAnswers::keep(kept, targets, stopping, step, climb, true)).answers

    public:
        # Climbs until every target is met or none can be. Each answer rests on the first state that meets its target, or on the
        # last where none does.
        def answers(plan: ClimbPlan, targets: view[f64]) -> darray[RefinementAnswer] error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            raise ClimbError.Shape if targets.len == 0
            raise ClimbError.Charge if any target in targets where not (target >= 0.0)
            try climbed(plan, targets, targets.len, false)

        # The same at one target for several policies of the host that may stop earlier. Each answer rests on the state where its
        # policy stopped, or on the last.
        def answers_until(plan: ClimbPlan, target: f64, policies: usize) -> darray[RefinementAnswer] error[ClimbError] can[ClimbHost, Memory.Allocate, Abort.Panic]:
            raise ClimbError.Shape if policies == 0
            targets: f64[1] = [target]
            try climbed(plan, targets[:], policies, true)
