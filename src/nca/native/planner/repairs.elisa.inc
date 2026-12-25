"""
A route for a request that a library cannot serve yet, by experts that the host acquires (THEORY §20.9). `next` says what a
repair wants, one thing at a time, and the host answers before it asks again:

- `Reached` is a route, and `Lost` says that there is none to be had.
- `Wanted` is an expert with a contract. The host installs what it gets after all others, with whatever came along, and says
  `supplied`, or it says `refused`. A contract that was refused is not wanted again.
- `Ranking` asks for the worth of each contract that would complete the route alone, where the host wants to choose their
  order. The one worth most is wanted first, and of equals the first.
- `Founding` asks for a medium: a type of the host's own that is joined to the goal both ways. The host installs the two
  connectors and says `founded`. The repair then wants connectors into the medium from each of the types given, and again
  after every pass that added one.

A way that lacks the fewest connectors is followed first (`NCA.Repair`). Where experts may take several inputs, are ranked,
or where inputs must be used, contracts that complete the route alone are wanted, in place of the way if only one expert may
be missing and after it otherwise.
"""
include "../public/planning/repair_errors.elisa"
include "./gaps.elisa.inc"

struct MissingExpert:
    inputs: darray[i64]
    output: i64

struct RepairLimits:
    # How many experts may be asked for, how many may be missing at once, and how many inputs one may have.
    attempts: i64
    missing: i64
    arity: i64
    # Whether the host ranks the contracts that complete a route alone.
    ranked: bool

enum RepairStep:
    Reached(plan: i64)
    Wanted(expert: MissingExpert)
    Ranking
    Founding
    Lost

# What the repair waits for, or none.
enum RepairQuestion:
    Nothing
    Expert
    Worths
    Medium

# A medium and the types that are to be joined to it.
struct MediumGrowth:
    # Below nought there is none, or none any more.
    hub: mutable i64
    types: darray[i64]
    members: mutable darray[i64]
    place: mutable usize
    # Whether the present pass added a member.
    grown: mutable bool

# The contracts that complete the route alone, and what each is worth, kept until the library changes.
struct SingleGaps:
    known: mutable bool
    inputs: mutable NumberRows
    outputs: mutable darray[i64]
    worths: mutable darray[f64]

struct Repair:
    goal: Goal
    limits: RepairLimits
    question: mutable RepairQuestion
    # The contracts of the way that is being followed, and the place of the one wanted.
    way: mutable darray[MissingExpert]
    place: mutable usize
    refused: mutable darray[MissingExpert]
    single: mutable SingleGaps
    medium: mutable MediumGrowth
    # Whether a medium may still be founded, and the known ones, of which one may lead to the goal.
    founding: mutable bool
    media: darray[i64]
    requests: mutable i64
    # How many experts there were when one was wanted.
    installed: mutable i64

module Repairs:
    private:
        struct RankedPlace:
            worth: f64
            place: i64

        def comes_first(left: RankedPlace, right: RankedPlace) -> bool:
            left.worth > right.worth or (left.worth == right.worth and left.place < right.place)

        def is_same(left: MissingExpert&, right: MissingExpert&) -> bool can[Abort.Panic]:
            left.output == right.output and left.inputs.count == right.inputs.count and (all place in 0..<left.inputs.count where left.inputs[place] == right.inputs[place])

        def is_refused(repair: Repair&, expert: MissingExpert&) -> bool can[Abort.Panic]:
            any known in repair.refused where is_same(&known, expert)

        # Whether only contracts that complete the route alone are wanted, and whether they are wanted at all.
        def alone(repair: Repair&) -> bool:
            repair.limits.missing == 1 and by_itself(repair)

        def by_itself(repair: Repair&) -> bool:
            repair.limits.arity > 1 or repair.limits.ranked or repair.goal.required != Planner::NoPositions

        # Whether a type leads to the goal.
        def leads(state: mutable PlannerState&, goal: Goal, term: i64) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            given: i64[1] = [term]
            list: i64 = WordTables::intern(&state.search.tables.lists, given[:])
            (try RoutePlans::direct(state, given[0:0], Goal{list: list, term: goal.term, depth: goal.depth, required: Planner::NoPositions})) >= 0

        def routed(state: mutable PlannerState&, goal: Goal) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            none: i64[1] = [0]
            try RoutePlans::direct(state, none[0:0], goal)

        # The types with a connector into the medium.
        def joined(rules: RuleTable&, hub: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [Rows::row(&rules.inputs, rule)[0] for rule in 0..<Rules::count(rules) if rules.outputs[rule] == hub and Rows::size(&rules.inputs, rule) > 0]

        def listed(values: view[i64], value: i64) -> bool:
            any known in values where known == value

        # The next type to join to the medium in this pass or in another, or below nought after a pass that added none.
        def next_member(rules: RuleTable&, medium: mutable MediumGrowth&) -> i64 can[Memory.Allocate, Abort.Panic]:
            while true |medium|:
                if medium.place == medium.types.count:
                    return -1 if not medium.grown
                    medium.place <- 0
                    medium.grown <- false
                    medium.members <- joined(rules, medium.hub)
                term: i64 = medium.types[medium.place]
                medium.place <- medium.place + 1
                return term if term != medium.hub and not listed(medium.members[:], term)
            -1

        # Wants the expert at the present place of the way, unless as many were asked for as may be.
        def asked(repair: mutable Repair&, installed: i64) -> RepairStep can[Memory.Allocate, Abort.Panic]:
            return RepairStep.Lost if repair.requests >= repair.limits.attempts
            repair.requests <- repair.requests + 1
            repair.question <- RepairQuestion.Expert
            repair.installed <- installed
            RepairStep.Wanted(repair.way[repair.place])

        def follows_none(repair: mutable Repair&) -> void:
            repair.way.resize(0)
            repair.place <- 0

        # The input and the output of each contract with one input that was refused.
        def refused_pairs(repair: Repair&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for expert in repair.refused |pairs: darray[i64] = []| -> pairs:
                if expert.inputs.count == 1:
                    pairs.extend([expert.inputs[0], expert.output])

        # The connectors of a way that lacks the fewest, none of them refused.
        def fewest(state: mutable PlannerState&, repair: Repair&) -> darray[MissingExpert] can[Memory.Allocate, Abort.Panic]:
            pairs: darray[i64] = |state|
                refused: darray[i64] = refused_pairs(repair)
                get Gaps::connectors(state, refused[0:0], repair.goal, repair.limits.missing, refused[:]) else return []
            [MissingExpert{inputs: [pairs[2 * step]], output: pairs[2 * step + 1]} for step in 0..<pairs.count / 2]

        # The single gaps of a request, found in a planner of their own, whose types have the same numbers.
        def gaps_in(twin: mutable RoutePlanner, given: view[i64], required: view[i64], goal: Goal, arity: i64) -> RouteGaps error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            found: mutable RouteGaps = Gaps::none()
            _ = |found, twin|
                asked: Goal = Goal{list: WordTables::intern(&twin.state.search.tables.lists, given), term: goal.term, depth: goal.depth, required: WordTables::intern(&twin.state.search.tables.lists, required)}
                try Gaps::single(&twin.state, required[0:0], asked, arity, &found)
            found

        def learned(state: PlannerState&, repair: mutable Repair&) -> void error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            return if repair.single.known
            found: RouteGaps = try gaps_in(RoutePlans::twin(state), WordTables::entry(&state.search.tables.lists, repair.goal.list), WordTables::entry(&state.search.tables.lists, repair.goal.required), repair.goal, repair.limits.arity)
            repair.single <- SingleGaps{known: true, inputs: found.inputs.clone(), outputs: found.outputs.clone(), worths: []}

        def gap(repair: Repair&, place: i64) -> MissingExpert can[Memory.Allocate, Abort.Panic]:
            MissingExpert{inputs: Rows::row(&repair.single.inputs, place).clone(), output: repair.single.outputs[place]}

        def refused_at(repair: Repair&, place: i64) -> bool can[Memory.Allocate, Abort.Panic]:
            expert: MissingExpert = gap(repair, place)
            is_refused(repair, &expert)

        # The place of the single gap that is wanted next, or below nought.
        def best(repair: Repair&) -> i64 can[Memory.Allocate, Abort.Panic]:
            for place in 0..<repair.single.outputs.count.i64() |best: i64 = -1| -> best:
                continue if refused_at(repair, place)
                best <- place if best < 0 or (repair.limits.ranked and repair.single.worths[place] > repair.single.worths[best])

        def single_way(repair: Repair&) -> darray[MissingExpert] can[Memory.Allocate, Abort.Panic]:
            place: i64 = best(repair)
            return [] if place < 0
            [gap(repair, place)]

        # Goes on once there is no way to follow: with a way that lacks the fewest, or with a single expert.
        def searched(state: mutable PlannerState&, repair: mutable Repair&) -> RepairStep error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            if not alone(repair):
                repair.way <- fewest(state, repair)
                repair.place <- 0
                return asked(repair, Rules::count(&state.rules)) if repair.way.count > 0
            return RepairStep.Lost if not by_itself(repair)
            try learned(state, repair)
            if repair.limits.ranked and repair.single.worths.count != repair.single.outputs.count:
                repair.question <- RepairQuestion.Worths
                return RepairStep.Ranking
            repair.way <- single_way(repair)
            repair.place <- 0
            asked(repair, Rules::count(&state.rules)) if repair.way.count > 0 else RepairStep.Lost

        # Whether to found a medium: there is no route, and no known medium leads to the goal.
        def founds(state: mutable PlannerState&, repair: mutable Repair&) -> bool error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            return false if not repair.founding
            repair.founding <- false
            for hub in repair.media |state| -> true:
                return false if try leads(state, repair.goal, hub)

        def member_way(rules: RuleTable&, repair: mutable Repair&) -> darray[MissingExpert] can[Memory.Allocate, Abort.Panic]:
            term: i64 = next_member(rules, &repair.medium)
            return [] if term < 0
            [MissingExpert{inputs: [term], output: repair.medium.hub}]

        # The next member wanted for the medium, or null once it has grown.
        def growing(state: PlannerState&, repair: mutable Repair&) -> RepairStep? can[Memory.Allocate, Abort.Panic]:
            return null if repair.medium.hub < 0
            repair.way <- member_way(&state.rules, repair)
            repair.place <- 0
            if repair.way.count == 0 or repair.requests >= repair.limits.attempts:
                repair.medium.hub <- -1
                follows_none(repair)
                return null
            asked(repair, Rules::count(&state.rules))

        def went_on(state: mutable PlannerState&, repair: mutable Repair&) -> RepairStep error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            if repair.place < repair.way.count:
                return asked(repair, Rules::count(&state.rules))
            plan: i64 = try routed(state, repair.goal)
            RepairStep.Reached(plan) if plan >= 0 else try completed(state, repair)

        # Goes on where there is no route yet and nothing to ask for.
        def completed(state: mutable PlannerState&, repair: mutable Repair&) -> RepairStep error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            if try founds(state, repair):
                repair.question <- RepairQuestion.Medium
                return RepairStep.Founding
            try searched(state, repair)

        def has_contract(rules: RuleTable&, rule: i64, wanted: MissingExpert&) -> bool can[Memory.Allocate, Abort.Panic]:
            first, stop = Rules::slots_of(rules, rule)
            held: MissingExpert = MissingExpert{inputs: Rows::row(&rules.inputs, rule).clone(), output: rules.outputs[rule]}
            first == stop and is_same(&held, wanted)

    public:
        # A repair for a goal of this planner. `founding` allows a medium, which `types` are then joined to, unless one of
        # `media` leads to the goal already.
        def begun(goal: Goal, limits: RepairLimits, founding: bool, types: view[i64], media: view[i64]) -> Repair error[RepairError] can[Memory.Allocate, Abort.Panic]:
            raise RepairError.Required if goal.required != Planner::NoPositions and (limits.missing != 1 or founding)
            Repair{goal: goal, limits: limits, question: RepairQuestion.Nothing, way: [], place: 0, refused: [], single: SingleGaps{known: false, inputs: Rows::empty(), outputs: [], worths: []}, medium: MediumGrowth{hub: -1, types: types.clone(), members: [], place: 0, grown: false}, founding: founding, media: media.clone(), requests: 0, installed: 0}

        def next(planner: mutable RoutePlanner&, repair: mutable Repair&) -> RepairStep error[PlannerError, RepairError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            raise RepairError.Unasked if repair.question != RepairQuestion.Nothing
            RoutePlans::rested(planner)
            try next_in(&planner.state, repair)

        # The same for whoever keeps the planner among other things.
        def next_in(state: mutable PlannerState&, repair: mutable Repair&) -> RepairStep error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            requires repair.question == RepairQuestion.Nothing
            member: RepairStep? = growing(state, repair)
            get member else try went_on(state, repair)

        # Says that the expert wanted is the first of those installed since.
        def supplied(planner: RoutePlanner&, repair: mutable Repair&) -> void error[RepairError] can[Memory.Allocate, Abort.Panic]:
            try supplied_by(&planner.state.rules, repair, repair.installed)

        # Says which of those installed since is the expert wanted.
        def supplied_by(rules: RuleTable&, repair: mutable Repair&, rule: i64) -> void error[RepairError] can[Memory.Allocate, Abort.Panic]:
            raise RepairError.Unasked if repair.question != RepairQuestion.Expert
            raise RepairError.Another if rule < repair.installed or rule >= Rules::count(rules) or not has_contract(rules, rule, &repair.way[repair.place])
            repair.question <- RepairQuestion.Nothing
            if repair.medium.hub >= 0:
                repair.medium.members.push(repair.way[repair.place].inputs[0])
                repair.medium.grown <- true
            repair.place <- repair.place + 1
            repair.single.known <- false

        def refused(repair: mutable Repair&) -> void error[RepairError] can[Memory.Allocate, Abort.Panic]:
            raise RepairError.Unasked if repair.question != RepairQuestion.Expert
            repair.question <- RepairQuestion.Nothing
            # What did not go into the medium now may do so after others have.
            repair.refused.push(repair.way[repair.place].clone()) if repair.medium.hub < 0
            follows_none(repair)

        # The places of these worths, the highest first and of equals the first, if all are finite.
        def order(worths: view[f64]) -> darray[i64] error[RepairError] can[Memory.Allocate, Abort.Panic]:
            raise RepairError.Rank if any worth in worths where not (worth - worth == 0.0)
            ranks: mutable darray[RankedPlace] = [RankedPlace{worth: worth, place: place.i64()} for place, worth in worths.enumerate()]
            sort[RankedPlace](ranks, comes_first)
            [rank.place for rank in ranks]

        # The contracts to rank.
        def candidates(repair: Repair&) -> darray[MissingExpert] can[Memory.Allocate, Abort.Panic]:
            [gap(repair, place.i64()) for place in 0..<repair.single.outputs.count]

        def ranked(repair: mutable Repair&, worths: view[f64]) -> void error[RepairError] can[Memory.Allocate, Abort.Panic]:
            raise RepairError.Unasked if repair.question != RepairQuestion.Worths
            raise RepairError.Rank if worths.len != repair.single.outputs.count or (any worth in worths where not (worth - worth == 0.0))
            repair.question <- RepairQuestion.Nothing
            repair.single.worths <- worths.clone()

        def founded(planner: RoutePlanner&, repair: mutable Repair&, hub: i64) -> void error[RepairError] can[Memory.Allocate, Abort.Panic]:
            try founded_in(&planner.state.rules, repair, hub)

        def founded_in(rules: RuleTable&, repair: mutable Repair&, hub: i64) -> void error[RepairError] can[Memory.Allocate, Abort.Panic]:
            raise RepairError.Unasked if repair.question != RepairQuestion.Medium
            repair.question <- RepairQuestion.Nothing
            repair.medium.hub <- hub
            repair.medium.members <- joined(rules, hub)
