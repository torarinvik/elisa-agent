"""
The experts a library lacks (THEORY §20.9). A gap is a contract such that an expert with it would complete a route:
its inputs can be made of what there is, and its output is the goal or what an installed expert takes. Each is
confirmed by planning with a stand-in, installed after all others in a planner of its own. A route may lack several
experts; `connectors` lists those of one that lacks the fewest, each with one input (Theorem 20.12).

Experts with slots or with variables in their contracts take part in plans, but are not followed from type to type.
"""
include "./routes.elisa.inc"

# Gap g takes row g of `inputs` and gives `outputs[g]`. `plans[g]` is the route with its stand-in, rule `experts[g]`.
struct RouteGaps:
    inputs: mutable NumberRows
    outputs: mutable darray[i64]
    experts: mutable darray[i64]
    plans: mutable darray[i64]

module Gaps:
    private:
        # How types are reached with new connectors: over how many, -1 for not yet, from which type, and whether by one.
        struct Reach:
            connectors: mutable darray[i64]
            sources: mutable darray[i64]
            fresh: mutable darray[bool]
            # The types to go on from: those reached without a new connector, the last first, then the others in order.
            near: mutable darray[i64]
            far: mutable darray[i64]
            next: mutable usize

        # Whether the rule is followed from type to type.
        def plain(rules: RuleTable&, chosen: RuleSelection, rule: i64) -> bool can[Abort.Panic]:
            first, stop = Rules::slots_of(rules, rule)
            first == stop and Rows::size(&rules.variables, rule) == 0 and Rules::allows(chosen, rule)

        def listed(values: view[i64], value: i64) -> bool:
            any known in values where known == value

        # `values` with the new ones among `more` after them.
        def joined(values: mutable darray[i64], more: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for value in more |values| -> values:
                values <- values.push(value) if not listed(values[:], value)

        # The types that can be made of the given ones by plain rules, in the order they are first reached.
        def producible(rules: RuleTable&, chosen: RuleSelection, given: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            while grown |found: darray[i64] = joined([], given), grown: bool = true| -> found:
                before: usize = found.count
                for rule in 0..<Rules::count(rules) |found|:
                    continue if not plain(rules, chosen, rule) or listed(found[:], rules.outputs[rule])
                    found.push(rules.outputs[rule]) if all term in Rows::row(&rules.inputs, rule) where listed(found[:], term)
                grown <- found.count > before

        # The goal and then the types that rules take, none with a variable, each once.
        def wanted(rules: RuleTable&, types: TypeTable&, chosen: RuleSelection, goal: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for rule in 0..<Rules::count(rules) |found: darray[i64] = [goal]| -> found:
                continue if not Rules::allows(chosen, rule)
                for term in Rows::row(&rules.inputs, rule) |found|:
                    found.push(term) if TypeTerms::ground(types, term) and not listed(found[:], term)

        # The first plan of the chosen rules, with all of a request's steps for it, or -1.
        def planned(state: mutable PlannerState&, chosen: RuleSelection, goal: Goal) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            RoutePlans::begun(state)
            try RoutePlans::shallow(state, chosen, goal)

        # The outputs of the experts that may be missing: those from which the goal can be reached.
        def outputs(state: mutable PlannerState&, chosen: RuleSelection, goal: Goal, sources: view[i64]) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for term in wanted(&state.rules, &state.search.tables.types, chosen, goal.term) |state, found: darray[i64] = []| -> found:
                continue if goal.required == Planner::NoPositions and listed(sources, term)
                list: i64 = |state|
                    given: mutable darray[i64] = WordTables::entry(&state.search.tables.lists, goal.list).clone()
                    WordTables::intern(&state.search.tables.lists, given.push(term)[:])
                found.push(term) if (try planned(state, chosen, Goal{list: list, term: goal.term, depth: goal.depth, required: Planner::NoPositions})) >= 0

        # The next row of places, each at least the one before and below `count`, or no row after the last.
        def following(places: view[usize], count: usize) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            turned: usize = (index + 1 if place + 1 < count else last for index, place in places.enumerate() with last: usize = 0)
            [(places[index] if index + 1 < turned else places[turned - 1] + 1) for index in 0..<(places.len if turned > 0 else 0)]

        # Installs a stand-in for an expert with this contract and gives its number.
        def stand_in(state: mutable PlannerState&, inputs: view[i64], output: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            missing: Declaration = Rules::plain(inputs, output)
            free_of_charge: darray[SlotCharge] = []
            Rules::add(&state.rules, &state.search.tables.types, &missing, 0.0, free_of_charge[:])

        def kept(gaps: mutable RouteGaps&, inputs: view[i64], output: i64, expert: i64, plan: i64) -> void can[Memory.Allocate, Abort.Panic]:
            Rows::add(&gaps.inputs, inputs)
            gaps.outputs.push(output)
            gaps.experts.push(expert)
            gaps.plans.push(plan)

        # Adds the contract to the gaps if the first `library` rules and an expert with it have a route.
        def tried(state: mutable PlannerState&, excluded: view[i64], library: i64, goal: Goal, inputs: view[i64], output: i64, gaps: mutable RouteGaps&) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            expert: i64 = stand_in(state, inputs, output)
            plan: i64 = |state|
                chosen: RuleSelection = Closures::selected(&state.search.tables, expert + 1, library, excluded)
                try planned(state, chosen, goal)
            kept(gaps, inputs, output, expert, plan) if plan >= 0

        # Adds the gaps with `size` inputs and this output, trying the inputs in the order of `sources`.
        def confirmed(state: mutable PlannerState&, excluded: view[i64], library: i64, goal: Goal, sources: view[i64], size: usize, output: i64, gaps: mutable RouteGaps&) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            while places.count > 0 |state, gaps, places: darray[usize] = [0 for _ in 0..<(size if sources.len > 0 else 0)]|:
                _ = |state, gaps|
                    inputs: darray[i64] = [sources[place] for place in places]
                    try tried(state, excluded, library, goal, inputs[:], output, gaps)
                places <- following(places[:], sources.len)

        def started(types: usize, given: view[i64]) -> Reach can[Memory.Allocate, Abort.Panic]:
            for term in joined([], given) |reach: Reach = Reach{connectors: [-1 for _ in 0..<types], sources: [-1 for _ in 0..<types], fresh: [false for _ in 0..<types], near: [], far: [], next: 0}| -> reach:
                reach.connectors[term] <- 0
                reach.far.push(term)

        # Whether `count` connectors reach the type better than was known, which is then kept.
        def improves(reach: mutable Reach&, term: i64, count: i64, source: i64, fresh: bool) -> bool can[Abort.Panic]:
            return false if reach.connectors[term] >= 0 and reach.connectors[term] <= count
            reach.connectors[term] <- count
            reach.sources[term] <- source
            reach.fresh[term] <- fresh
            true

        # The type to go on from, or -1.
        def turn(reach: mutable Reach&) -> i64 can[Abort.Panic]:
            if reach.near.count > 0:
                reach.near.pop()
            elif reach.next < reach.far.count:
                reach.next <- reach.next + 1
                reach.far[reach.next - 1]
            else:
                -1

        # From each type, the outputs of the plain rules that take it and whose other inputs are there.
        def steps(rules: RuleTable&, chosen: RuleSelection, there: view[i64]) -> ChainTable can[Memory.Allocate, Abort.Panic]:
            for rule in 0..<Rules::count(rules) |found: ChainTable = Chains::empty()| -> found:
                continue if not plain(rules, chosen, rule)
                inputs: view[i64] = Rows::row(&rules.inputs, rule)
                for place, source in inputs.enumerate() |found|:
                    Chains::add(&found, source, rules.outputs[rule]) if all other in 0..<inputs.len where other == place or listed(there, inputs[other])

        # Reaches what a type leads to: by an installed rule, then by a new connector to any other type.
        def goes_on(reach: mutable Reach&, here: i64, installed: ChainTable&, every: view[i64], most: i64, refused: view[i64]) -> void can[Memory.Allocate, Abort.Panic]:
            count: i64 = reach.connectors[here]
            return if count > most
            while cell >= 0 |reach, cell: i64 = Chains::start(installed, here)|:
                reach.near.push(installed.items[cell]) if improves(reach, installed.items[cell], count, here, false)
                cell <- installed.next[cell]
            return if count >= most
            for term in every |reach|:
                continue if term == here or refused_pair(refused, here, term)
                reach.far.push(term) if improves(reach, term, count + 1, here, true)

        # Every type the plain rules, the request and its goal name, in that order.
        def named(rules: RuleTable&, chosen: RuleSelection, given: view[i64], goal: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            asked: i64[1] = [goal]
            for rule in 0..<Rules::count(rules) |found: darray[i64] = joined(joined([], given), asked[:])| -> found:
                continue if not plain(rules, chosen, rule)
                output: i64[1] = [rules.outputs[rule]]
                found <- joined(joined(found, Rows::row(&rules.inputs, rule)), output[:])

        # Follows installed rules and new connectors from the given types on, those that need the fewest new ones first.
        def reached(rules: RuleTable&, chosen: RuleSelection, types: usize, given: view[i64], goal: i64, most: i64, refused: view[i64]) -> Reach can[Memory.Allocate, Abort.Panic]:
            reach: mutable Reach = started(types, given)
            _ = |reach|
                installed: ChainTable = steps(rules, chosen, producible(rules, chosen, given)[:])
                every: darray[i64] = named(rules, chosen, given, goal)
                while here >= 0 |reach, here: i64 = turn(&reach)|:
                    goes_on(&reach, here, &installed, every[:], most, refused)
                    here <- turn(&reach)
            reach

        def refused_pair(refused: view[i64], source: i64, target: i64) -> bool can[Abort.Panic]:
            any pair in 0..<refused.len / 2 where refused[2 * pair] == source and refused[2 * pair + 1] == target

        # The new connectors on the way to the goal, a source and a target each.
        def fresh_steps(reach: Reach&, goal: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            backward: darray[i64] =
                while reach.sources[here] >= 0 |here: i64 = goal, found: darray[i64] = []| -> found:
                    found.push(here) if reach.fresh[here]
                    here <- reach.sources[here]
            [(reach.sources[backward[backward.count - 1 - place / 2]] if place % 2 == 0 else backward[backward.count - 1 - place / 2]) for place in 0..<2 * backward.count]

    public:
        def none() -> RouteGaps can[Memory.Allocate]:
            RouteGaps{inputs: Rows::empty(), outputs: [], experts: [], plans: []}

        # Adds every contract with up to `arity` inputs that a single missing expert could have, those with the fewest
        # inputs first; none if there is a route. Each plan may take all the steps of a request. The stand-ins stay
        # in `state`, which should be a planner's twin.
        def single(state: mutable PlannerState&, excluded: view[i64], goal: Goal, arity: i64, gaps: mutable RouteGaps&) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            library: i64 = Rules::count(&state.rules)
            sources, targets = |state|
                chosen: RuleSelection = Closures::selected(&state.search.tables, library, library, excluded)
                return if (try planned(state, chosen, goal)) >= 0
                there: darray[i64] = producible(&state.rules, chosen, WordTables::entry(&state.search.tables.lists, goal.list))
                (there, try outputs(state, chosen, goal, there[:]))
            for size in 1..<(arity + 1 if arity > 0 else 1) |state, gaps|:
                for output in targets |state, gaps|:
                    try confirmed(state, excluded, library, goal, sources[:], size.usize(), output, gaps)

        # The connectors that a way to the goal needing the fewest new ones, at most `most`, lacks, a source and a
        # target each, none of them a pair of `refused`; or null where there is no such way.
        def connectors(state: mutable PlannerState&, excluded: view[i64], goal: Goal, most: i64, refused: view[i64]) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            reach: Reach = |state|
                chosen: RuleSelection = Closures::selected(&state.search.tables, Rules::count(&state.rules), Rules::count(&state.rules), excluded)
                reached(&state.rules, chosen, state.search.tables.types.spans.count, WordTables::entry(&state.search.tables.lists, goal.list), goal.term, most, refused)
            fresh_steps(&reach, goal.term) if reach.connectors[goal.term] >= 0 else null
