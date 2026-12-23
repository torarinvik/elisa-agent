"""
Budgeted refinement over ladders of calibrated experts (THEORY §20, §22), with its host asked for what only it can tell.
`Climbing` decides what is read next; this reads, charges what was read and keeps it. Every reading stays, so an earlier state
is told by the rungs that its items had.
"""
include "./climbing.elisa.inc"
include "./rungs.elisa.inc"

# The ladder of an item: `height` rungs from `first` on, cheapest first. Items may share one.
struct LadderPlace:
    first: i64
    height: i64

struct RefinementRule:
    # Every item begins at this rung, or at its last, after reading those below.
    start: usize
    order: ClimbOrder
    # The host charges the items by an account of its own; otherwise each is charged the risk of its decision.
    certified: bool
    # Give up once no further reading can meet the target: as the host's floor says, or, without an account of the host's,
    # as the items at their last rung alone are charged too much.
    floored: bool
    early: bool
    # What the experts said chooses a decision's entry; otherwise the chances that the rungs make of it do.
    ranked: bool

struct RefinementState:
    bound: f64
    spent: f64
    # The charges of the items that can still climb.
    open: f64

error RefinementError:
    # Ladders, rungs, costs and decisions do not belong together, or there is no target or policy.
    Shape
    # An expert gave no answer.
    Expert(item: i64, rung: i64)

# What was read. The reading of item i with rung l of its ladder is row `offsets[i] + l`.
struct SeenRow:
    first: i64
    width: i64

struct SeenReadings:
    ranked: bool
    levels: mutable darray[i64]
    offsets: darray[i64]
    rows: mutable darray[SeenRow]
    # What the experts said, its logarithms, and the chances that the rungs make of it.
    weights: mutable darray[f64]
    logs: mutable darray[f64]
    chances: mutable darray[f64]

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

struct Refinement:
    seen: SeenReadings
    # One for each target or stopping policy.
    answers: darray[RefinementAnswer]

effect RefinementHost:
    # Asks the expert at a rung about an item and adds the weights that it gives its classes. False where it gives none.
    def observed(item: i64, rung: i64, weights: mutable darray[f64]&) -> bool
    # Charges the items as they were last read, for `certified` rules. `Refining::risk` tells risks.
    def account(seen: SeenReadings&, ladders: view[LadderPlace], rungs: mutable view[RungState], account: mutable HostAccount&) -> AccountState
    # A number below which no reading of the others can bring the charges, or null where there is none to tell.
    def floor(seen: SeenReadings&, ladders: view[LadderPlace], rungs: mutable view[RungState], settled: view[i64]) -> f64?
    # Whether a stopping policy ends at this state. Called until it does.
    def stops(policy: i64, state: RefinementState) -> bool
    # Among items to read next, the one with the greatest score is.
    def score(candidate: ClimbCandidate) -> f64

module Refining:
    private:
        # Where item i's rows begin.
        def offsets_of(ladders: view[LadderPlace]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for ladder in ladders |offsets: darray[i64] = [], next: i64 = 0| -> offsets:
                offsets.push(next)
                next <- next + ladder.height

        def nothing_seen(ladders: view[LadderPlace], ranked: bool) -> SeenReadings can[Memory.Allocate, Abort.Panic]:
            SeenReadings{
                ranked: ranked,
                levels: [-1 for _ in ladders],
                offsets: offsets_of(ladders),
                rows: [SeenRow{first: 0, width: 0} for ladder in ladders for _ in 0..<ladder.height],
                weights: [], logs: [], chances: []}

        def fits(ladders: view[LadderPlace], rungs: usize, costs: usize, decisions: usize) -> bool:
            costs == rungs and decisions == ladders.len and (all ladder in ladders where ladder.first >= 0 and ladder.height > 0 and ladder.first <= rungs.i64() - ladder.height)

        # Reads an item with a rung and gives the risk of its decision, or -1 where the rung cannot tell that.
        def read(seen: mutable SeenReadings&, ladder: LadderPlace, rungs: mutable view[RungState], item: i64, level: i64, decision: AskedDecision) -> f64 error[RefinementError, RungError] can[RefinementHost, Memory.Allocate, Memory.Release, Abort.Panic]:
            risk: f64? = |seen|
                first: usize = seen.weights.count
                raise RefinementError.Expert(item, level) if not RefinementHost.observed(item, ladder.first + level, &seen.weights)
                stop: usize = seen.weights.count
                seen.logs.resize(stop)
                seen.chances.resize(stop)
                seen.rows[seen.offsets[item] + level] <- SeenRow{first: first.i64(), width: (stop - first).i64()}
                try Rungs::read(&rungs[ladder.first + level], seen.weights[first:stop], decision, seen.ranked, seen.logs[first:stop], seen.chances[first:stop])
            seen.levels[item] <- level
            get risk else -1.0

        def row(seen: SeenReadings&, item: i64) -> SeenRow can[Abort.Panic]:
            requires seen.levels[item] >= 0
            seen.rows[seen.offsets[item] + seen.levels[item]]

        # What chooses the entry that a decision takes.
        def chosen_by[@storage](seen: SeenReadings& @storage, at: SeenRow) -> view[f64] @storage can[Abort.Panic]:
            seen.weights[at.first:at.first + at.width] if seen.ranked else seen.chances[at.first:at.first + at.width]

        # What the climb is told after readings: the charge of the item that was read, or all, or the host's account.
        def charged(climb: Climb, rule: RefinementRule, seen: SeenReadings&, ladders: view[LadderPlace], rungs: mutable view[RungState], charges: view[f64], item: i64) -> ClimbStep error[ClimbError] can[RefinementHost, Memory.Allocate, Memory.Release, Abort.Panic]:
            return try Climbing::advance(climb, charges[item:item + 1] if item >= 0 else charges) if not rule.certified
            account: mutable HostAccount = HostAccount{items: [], charges: []}
            state: AccountState = RefinementHost.account(seen, ladders, rungs, &account)
            match state:
                AccountState.Settled:
                    raise ClimbError.Charge if any charge in account.charges where not (charge >= 0.0)
                    try Climbing::account(climb, ClimbAccount{items: account.items[:], charges: account.charges[:], settled: true})
                AccountState.Undetermined: try unsettled(climb, charges, -1)
                AccountState.Unavailable(missing): try unsettled(climb, charges, missing)

        # Without a sum the riskiest item climbs, or the one whose rung could not tell.
        def unsettled(climb: Climb, charges: view[f64], missing: i64) -> ClimbStep error[ClimbError] can[Memory.Allocate, Abort.Panic]:
            items: darray[i64] = [item.i64() for item in 0..<charges.len]
            own: darray[f64] = [-1.0 if item.i64() == missing else charge for item, charge in charges.enumerate()]
            try Climbing::account(climb, ClimbAccount{items: items[:], charges: own[:], settled: false})

        # The answers so far. Those that are not `taken` rest on no state yet.
        struct KeptAnswers:
            answers: mutable darray[RefinementAnswer]
            taken: mutable darray[bool]

        # Whether the charges have a sum that meets the target.
        def meets(step: ClimbStep, target: f64) -> bool:
            available(step) and step.bound <= target

        # Lets answers rest on this state: those whose target it meets, or all that are open where it is the `last`.
        def kept(earlier: mutable KeptAnswers, targets: view[f64], stopping: bool, step: ClimbStep, seen: SeenReadings&, last: bool) -> KeptAnswers can[Memory.Allocate, Abort.Panic]:
            for place in 0..<earlier.answers.count |earlier| -> earlier:
                target: f64 = targets[0 if stopping else place]
                if not earlier.taken[place] and (last or (not stopping and meets(step, target))):
                    rest(&earlier, place, target, step, seen)

        def rest(kept: mutable KeptAnswers&, place: usize, target: f64, step: ClimbStep, seen: SeenReadings&) -> void can[Memory.Allocate, Abort.Panic]:
            kept.answers[place] <- RefinementAnswer{levels: seen.levels.clone(), state: state_of(step), available: available(step), abstained: not meets(step, target)}
            kept.taken[place] <- true

        # Asks the policies that have not stopped, and says whether all have.
        def all_stopped(kept: mutable KeptAnswers&, target: f64, step: ClimbStep, seen: SeenReadings&) -> bool can[RefinementHost, Memory.Allocate, Abort.Panic]:
            for policy in 0..<kept.answers.count |kept|:
                if not kept.taken[policy] and RefinementHost.stops(policy.i64(), state_of(step)):
                    rest(kept, policy, target, step, seen)
            all taken in kept.taken where taken

        def none_kept(count: usize) -> KeptAnswers can[Memory.Allocate]:
            KeptAnswers{
                answers: [RefinementAnswer{levels: [], state: RefinementState{bound: 0.0, spent: 0.0, open: 0.0}, available: false, abstained: true} for _ in 0..<count],
                taken: [false for _ in 0..<count]}

        # Tells the climb whether to stop.
        def stopped(climb: Climb, step: ClimbStep, target: f64, kept: mutable KeptAnswers&, seen: SeenReadings&) -> ClimbStep error[ClimbError] can[RefinementHost, Memory.Allocate, Abort.Panic]:
            answer: f64[1] = [1.0 if all_stopped(kept, target, step, seen) else 0.0]
            try Climbing::advance(climb, answer[:])

        # Answers what the climb asks for other than a reading and whether to stop.
        def answered(climb: Climb, step: ClimbStep, seen: SeenReadings&, ladders: view[LadderPlace], rungs: mutable view[RungState]) -> ClimbStep error[ClimbError] can[RefinementHost, Memory.Allocate, Memory.Release, Abort.Panic]:
            answers: darray[f64] =
                if step.state == ClimbState.Floor:
                    settled: darray[i64] = try Climbing::settled(climb)
                    # A floor that cannot be told justifies no giving up.
                    [get RefinementHost.floor(seen, ladders, rungs, settled[:]) else 0.0]
                else:
                    [RefinementHost.score(candidate) for candidate in (try Climbing::candidates(climb))]
            try Climbing::advance(climb, answers[:])

        def state_of(step: ClimbStep) -> RefinementState:
            RefinementState{bound: step.bound, spent: step.spent, open: step.open}

        def available(step: ClimbStep) -> bool:
            step.bound - step.bound == 0.0

        def begun(climb: Climb, ladders: view[LadderPlace], costs: view[f64], targets: view[f64], stopping: bool, rule: RefinementRule) -> void error[ClimbError] can[Memory.Allocate, Abort.Panic]:
            heights: darray[i64] = [ladder.height for ladder in ladders]
            prices: darray[f64] = [cost for ladder in ladders for cost in costs[ladder.first:ladder.first + ladder.height]]
            try Climbing::begin(climb, heights[:], prices[:], rule.start, (min(low, target) for target in targets with low: f64 = targets[0]), ClimbHabits{order: rule.order, early: rule.early and not rule.certified, floor: rule.floored, stop: stopping})

    public:
        # The chances that an item's present rung gives all classes, and what its expert said.
        def chances[@storage](seen: SeenReadings& @storage, item: i64) -> view[f64] @storage can[Abort.Panic]:
            at: SeenRow = row(seen, item)
            seen.chances[at.first:at.first + at.width]

        def weights[@storage](seen: SeenReadings& @storage, item: i64) -> view[f64] @storage can[Abort.Panic]:
            at: SeenRow = row(seen, item)
            seen.weights[at.first:at.first + at.width]

        # The chances after the reading with an earlier rung.
        def chances_at[@storage](seen: SeenReadings& @storage, item: i64, level: i64) -> view[f64] @storage can[Abort.Panic]:
            requires level >= 0 and level <= seen.levels[item]
            at: SeenRow = seen.rows[seen.offsets[item] + level]
            seen.chances[at.first:at.first + at.width]

        # The risk that an item's present reading errs about a decision, or null where its rung cannot tell.
        def risk(seen: SeenReadings&, ladder: LadderPlace, rungs: mutable view[RungState], item: i64, decision: AskedDecision) -> f64? error[RungError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            at: SeenRow = row(seen, item)
            temperature: f64 =
                catch Rungs::temperature(&rungs[ladder.first + seen.levels[item]], decision):
                    found: found
                    error reason:
                        return null if reason == RungError.Unmatched
                        raise reason
            try DecidedRows::row_risk(seen.logs[at.first:at.first + at.width], chosen_by(seen, at), decision, temperature)

        # Reads every item until the charges meet every target, or no reading can help. `rungs` and `costs` are those of all
        # ladders, and each item has a decision that its reading serves. Each answer rests on the first state that meets its
        # target, or on the last where none does.
        def refined(ladders: view[LadderPlace], rungs: mutable view[RungState], costs: view[f64], decisions: view[AskedDecision], targets: view[f64], rule: RefinementRule) -> Refinement error[RefinementError, ClimbError, RungError] can[RefinementHost, Memory.Allocate, Memory.Release, Abort.Panic]:
            raise RefinementError.Shape if targets.len == 0
            raise ClimbError.Charge if any target in targets where not (target >= 0.0)
            try climbed(ladders, rungs, costs, decisions, targets, targets.len, false, rule)

        # The same at one target for several policies of the host that may stop earlier. Each answer rests on the state where its
        # policy stopped, or on the last.
        def refined_until(ladders: view[LadderPlace], rungs: mutable view[RungState], costs: view[f64], decisions: view[AskedDecision], target: f64, policies: usize, rule: RefinementRule) -> Refinement error[RefinementError, ClimbError, RungError] can[RefinementHost, Memory.Allocate, Memory.Release, Abort.Panic]:
            raise RefinementError.Shape if policies == 0
            targets: f64[1] = [target]
            try climbed(ladders, rungs, costs, decisions, targets[:], policies, true, rule)

    private:
        def climbed(ladders: view[LadderPlace], rungs: mutable view[RungState], costs: view[f64], decisions: view[AskedDecision], targets: view[f64], count: usize, stopping: bool, rule: RefinementRule) -> Refinement error[RefinementError, ClimbError, RungError] can[RefinementHost, Memory.Allocate, Memory.Release, Abort.Panic]:
            raise RefinementError.Shape if not fits(ladders, rungs.len, costs.len, decisions.len)
            places: mutable darray[u64] = [0.u64() for _ in 0..<Climbing::places_for(ladders.len)]
            numbers: mutable darray[f64] = [0.0 for _ in 0..<Climbing::numbers_for(ladders.len, (sum + ladder.height for ladder in ladders with sum: i64 = 0).usize())]
            climb: Climb = Climb{places: places[:], numbers: numbers[:]}
            try begun(climb, ladders, costs, targets, stopping, rule)
            seen: mutable SeenReadings = nothing_seen(ladders, rule.ranked)
            charges: mutable darray[f64] = [0.0 for _ in ladders]
            for item, last in (try Climbing::rungs(climb)).enumerate() |seen, charges|:
                for level in 0..<last + 1 |seen, charges|:
                    charges[item] <- try read(&seen, ladders[item], rungs, item.i64(), level, decisions[item])
            answers: mutable KeptAnswers = none_kept(count)
            step: mutable ClimbStep = try charged(climb, rule, &seen, ladders, rungs, charges[:], -1)
            while step.state != ClimbState.Answered and step.state != ClimbState.Abstained |seen, charges, answers, step|:
                if step.state == ClimbState.Reading:
                    answers <- kept(answers, targets, stopping, step, &seen, false)
                    charges[step.item] <- try read(&seen, ladders[step.item], rungs, step.item.i64(), step.rung.i64(), decisions[step.item])
                    step <- try charged(climb, rule, &seen, ladders, rungs, charges[:], step.item.i64())
                elif step.state == ClimbState.Stop:
                    step <- try stopped(climb, step, targets[0], &answers, &seen)
                else:
                    step <- try answered(climb, step, &seen, ladders, rungs)
            Refinement{seen: seen, answers: kept(answers, targets, stopping, step, &seen, true).answers}
