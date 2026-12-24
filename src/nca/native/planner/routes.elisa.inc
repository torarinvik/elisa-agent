"""
A planner that keeps what it learned (THEORY §2.11, §12). A route is the first plan at the least
depth. A stable route is the one of the shortest run of installed rules that has any, so installing
more never changes it (Theorem 3.3), and it is kept. That a goal has no route is kept until more
rules are installed.
"""
include "./prices.elisa.inc"
include "./arrivals.elisa.inc"
include "./spellings.elisa.inc"

# The rules left out, the types, the goal, its greatest depth and the inputs it must use, asked for a stable route.
# Beside each, the length of the shortest run of rules that has one, and its plan; or how many rules there were, and -1.
struct KeptRoutes:
    asked: mutable WordTable
    runs: mutable NumberMap
    plans: mutable NumberMap

# Which rules several routes may call although they should share none.
effect SharedRules:
    # Asked of each rule that a route calls, once for each route.
    def shared(rule: i64) -> bool error[PlannerError]

struct PlannerState:
    rules: mutable RuleTable
    search: mutable RouteSearch
    kept: mutable KeptRoutes
    graph: mutable WayGraph
    room: mutable PriceRoom
    spelled: mutable SpelledTypes

# Owns the contracts of installed experts and all that was found with them. A type, a plan's node and a rule keep
# their numbers as long as it lives.
struct RoutePlanner:
    memory: owned region
    state: mutable PlannerState @memory

struct FoundRoute:
    run: i64
    plan: i64

module RoutePlans:
    private:
        # Where a search for the least depth may start, or -1 where the goal is outside the closure.
        def earliest(rules: RuleTable&, tables: mutable SearchTables&, chosen: RuleSelection, goal: Goal) -> i64 can[Memory.Allocate, Abort.Panic]:
            level: i64 = |tables|
                closure: i64 = Closures::reached(rules, tables, chosen, goal.list)
                return 1 if tables.types.elements[goal.term] >= 0 or Closures::is_total(tables, closure) or Closures::covers(rules, tables, chosen, goal.term)
                Closures::level(tables, closure, goal.term)
            1 if level >= 0 and Closures::has_open(rules, chosen) else (level + 1 if level >= 0 else -1)

        # The shortest run of rules with all that the plan uses. It mostly has a route as well, but need not: which
        # elements a map may run over, and what a free variable may stand for, can come from a later rule's contract.
        def rules_used(rules: RuleTable&, plans: PlanTable&, plan: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            wanted: i64[1] = [plan]
            for node in PlanNodes::parts(rules, plans, wanted[:]) |longest: i64 = 0| -> longest:
                rule: i64 = WordTables::entry(&plans.nodes, node)[0]
                longest <- rule + 1 if rule >= longest else longest

        def nothing_kept() -> KeptRoutes can[Memory.Allocate]:
            KeptRoutes{asked: WordTables::empty(), runs: NumberMaps::empty(), plans: NumberMaps::empty()}

        def excluded_run(state: mutable PlannerState&, excluded: view[i64], run: i64) -> RuleSelection can[Memory.Allocate, Abort.Panic]:
            Closures::selected(&state.search.tables, run, run, excluded)

        # The rules a route of the first `run` rules uses, as the shortest run that has them; or -1 where there is none.
        def used_within(state: mutable PlannerState&, excluded: view[i64], goal: Goal, run: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            plan: i64 = try shallow(state, excluded_run(state, excluded, run), goal)
            rules_used(&state.rules, &state.search.plans, plan) if plan >= 0 else -1

        # The shortest run of rules that has a route, where all have one that uses the first `used`. Tried first are the
        # least that may have one, and then what the last route found uses. Where that is the whole run tried, the next is
        # one shorter, then two, then four. A run tried in vain leaves the rest to be halved.
        def shortest_run(state: mutable PlannerState&, excluded: view[i64], goal: Goal, used: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            least: i64 = |state|
                chosen: RuleSelection = excluded_run(state, excluded, Rules::count(&state.rules))
                Arrivals::least_run(&state.rules, &state.search.tables.types, chosen, WordTables::entry(&state.search.tables.lists, goal.list), goal.term)
            return least if least >= Rules::count(&state.rules) or (try used_within(state, excluded, goal, least)) >= 0
            while low < high |state, low: i64 = least + 1, high: i64 = Rules::count(&state.rules), next: i64 = used, stride: i64 = 1| -> high:
                run: i64 = low if next < low else (high - 1 if next >= high else next)
                found: i64 = try used_within(state, excluded, goal, run)
                if found < 0:
                    low, next <- (run + 1, run + 1 + (high - run - 1) / 2)
                elif found < run:
                    high, next <- (run, found)
                else:
                    high, next, stride <- (run, run - stride, 2 * stride)

        def searched(state: mutable PlannerState&, excluded: view[i64], goal: Goal) -> FoundRoute error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            run: i64 = |state|
                used: i64 = try used_within(state, excluded, goal, Rules::count(&state.rules))
                return FoundRoute{run: Rules::count(&state.rules), plan: -1} if used < 0
                try shortest_run(state, excluded, goal, used)
            FoundRoute{run: run, plan: try shallow(state, excluded_run(state, excluded, run), goal)}

        # Four numbers for each slot as `installed` takes them. Calls a manifest does not declare are not charged.
        def described_calls(expert: ExpertManifest&) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            expected: darray[ManifestCalls] = declared if expert.costs.expected is declared else expert.costs.calls
            for slot in 0..<expert.contract.slots.count |numbers: darray[f64] = []| -> numbers:
                for charged in [expert.costs.calls, expected] |numbers|:
                    numbers.extend([charged[slot].fixed if slot < charged.count else 0.0,
                                    charged[slot].per_element if slot < charged.count else 0.0])

        # How many words of closures and settled goals are kept between requests. A planner with 300 experts then took
        # up to 560 MB, as the memory also has the lists that these have outgrown.
        const MostWorkedOut: usize = 4194304

        def worked_out(state: PlannerState&) -> usize:
            state.search.tables.closures.levels.keys.count + state.search.tables.closures.members.count + state.search.tables.closures.fired.count + state.search.elements.listed.values.count + state.search.plans.asked.words.count + state.search.tables.selections.keys.words.count + WayGraphs::held(&state.graph)

        def renewed(state: PlannerState&) -> RoutePlanner can[Memory.Allocate, Abort.Panic]:
            region memory(65536)
            search: mutable RouteSearch = Planner::empty(state.search.cost.most_steps, state.search.cost.most_nested)
            search.tables.types <- state.search.tables.types.clone()
            search.tables.lists <- state.search.tables.lists.clone()
            search.plans.nodes <- state.search.plans.nodes.clone()
            RoutePlanner{memory: move memory, state: PlannerState{rules: state.rules.clone(), search: search, kept: state.kept.clone(), graph: WayGraphs::empty(), room: NodePricing::no_room(), spelled: Spellings::none()}}

        def goal_of(state: mutable PlannerState&, inputs: view[i64], output: i64, fuel: i64, required: view[i64]) -> Goal error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            raise PlannerError.Unknown if any place in required where place < 0 or place >= inputs.len.i64()
            Goal{list: WordTables::intern(&state.search.tables.lists, inputs), term: output, depth: fuel, required: WordTables::intern(&state.search.tables.lists, Closures::ascending(required)[:])}

        def dropped(planner: RoutePlanner) -> void can[Memory.Release]:
            destroy planner

        # The contracts a text has, one a line.
        def declarations(types: mutable TypeTable&, text: view[u8]) -> darray[Declaration] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            while start < text.len |types, start: usize = 0, found: darray[Declaration] = []| -> found:
                stop: usize = (place + 1 for byte in text[start:] while byte != Newline with place: usize = start)
                found.push(try Rules::read(types, text[start:stop]))
                start <- stop + 1

    public:
        const Newline: u8 = 10

        def created(most_steps: i64, most_nested: i64) -> RoutePlanner can[Memory.Allocate, Abort.Panic]:
            region memory(65536)
            RoutePlanner{memory: move memory, state: nothing_installed(most_steps, most_nested)}

        # The same for whoever keeps it among other things.
        def nothing_installed(most_steps: i64, most_nested: i64) -> PlannerState can[Memory.Allocate, Abort.Panic]:
            PlannerState{rules: Rules::empty(), search: Planner::empty(most_steps, most_nested), kept: nothing_kept(), graph: WayGraphs::empty(), room: NodePricing::no_room(), spelled: Spellings::none()}

        # Before a request: lets go of what was worked out on the way to earlier answers, once that has grown large. The
        # rules, the types, the plans and the stable routes stay as they are, with their numbers.
        def rested(planner: mutable RoutePlanner&) -> void can[Memory.Allocate, Memory.Release, Abort.Panic]:
            return if worked_out(&planner.state) <= MostWorkedOut
            region fresh_scope:
                fresh: RoutePlanner = renewed(&planner.state)
                dropped(move planner[0])
                planner[0] <- move fresh

        # A planner with the same rules and types, to try others in. It has found nothing yet.
        def twin(state: PlannerState&) -> RoutePlanner can[Memory.Allocate, Abort.Panic]:
            region memory(65536)
            search: mutable RouteSearch = Planner::empty(state.search.cost.most_steps, state.search.cost.most_nested)
            search.tables.types <- state.search.tables.types.clone()
            RoutePlanner{memory: move memory, state: PlannerState{rules: state.rules.clone(), search: search, kept: nothing_kept(), graph: WayGraphs::empty(), room: NodePricing::no_room(), spelled: Spellings::none()}}

        # Installs the experts whose contracts are the lines of `contracts`, all or none, and gives how many rules
        # there are then. `calls` has four numbers for each slot.
        def installed(state: mutable PlannerState&, contracts: view[u8], costs: view[f64], calls: view[f64]) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            declared: darray[Declaration] = try declarations(&state.search.tables.types, contracts)
            raise PlannerError.Price if declared.count != costs.len or 4 * (count + entry.slots.targets.count for entry in declared with count: usize = 0) != calls.len
            for index, entry in declared.enumerate() |state, slot: usize = 0| -> Rules::count(&state.rules):
                own: darray[SlotCharge] = [SlotCharge{fixed: calls[4 * place], rate: calls[4 * place + 1], expected_fixed: calls[4 * place + 2], expected_rate: calls[4 * place + 3]} for place in slot..<slot + entry.slots.targets.count]
                _ = Rules::add(&state.rules, &state.search.tables.types, &entry, costs[index], own[:])
                slot <- slot + entry.slots.targets.count

        # The input and the output of each contract with one input, a line each.
        def pairs(state: mutable PlannerState&, text: view[u8]) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            for entry in try declarations(&state.search.tables.types, text) |state, found: darray[i64] = []| -> found:
                raise PlannerError.Malformed if entry.inputs.count != 1 or entry.slots.targets.count > 0
                found.extend([entry.inputs[0], entry.output])

        # Installs experts as their libraries describe them (§93.4), all or none.
        def installed_as_described(state: mutable PlannerState&, experts: view[ExpertManifest]) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            text: darray[u8] =
                for expert in experts |text: darray[u8] = []| -> text:
                    text <- text.push(Newline) if text.count > 0 else text
                    text <- text.extend(Rules::written(&expert.contract)[:])
            calls: darray[f64] =
                for expert in experts |numbers: darray[f64] = []| -> numbers:
                    numbers <- numbers.extend(described_calls(&expert)[:])
            costs: darray[f64] = [expert.costs.cost for expert in experts]
            try installed(state, text[:], costs[:], calls[:])

        # For each node of the plans, one after those it is made of, its number, how many words it has and these.
        def described(state: PlannerState&, plans: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            PlanNodes::described(&state.rules, &state.search.plans, plans)

        # How many plans have a number. The first is 0.
        def plans(state: PlannerState&) -> i64:
            WordTables::count(&state.search.plans.nodes)

        # The goal a request states: the types to start from, an arrow and the type wanted, as in a contract, and which
        # of the first a plan must use. The types may have no variable.
        def requested(state: mutable PlannerState&, text: view[u8], fuel: i64, required: view[i64]) -> Goal error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            wanted: Declaration = try Rules::read(&state.search.tables.types, text)
            raise PlannerError.Open if wanted.names.count > 0
            raise PlannerError.Malformed if wanted.slots.targets.count > 0
            try goal_of(state, wanted.inputs[:], wanted.output, fuel, required)

        # The types that texts spell, none of which may have a variable.
        def terms(state: mutable PlannerState&, texts: view[sview]) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            for text in texts |state, found: darray[i64] = []| -> found:
                found.push(try (Spellings::of(&state.spelled, &state.search.tables.types, text[:]) can Global{Read,Write}))

        # The type that a text spells, or null where no request has spelled it.
        def known(state: PlannerState&, text: sview) -> i64? can[Abort.Panic]:
            Spellings::known(&state.spelled, text[:])

        # The same where each type stands alone.
        def spelled(state: mutable PlannerState&, inputs: view[sview], output: view[u8], fuel: i64, required: view[i64]) -> Goal error[PlannerError] can[Memory.Allocate, Abort.Panic, Global{Read,Write}]:
            given: darray[i64] = try (terms(state, inputs) can Global{Read,Write})
            wanted: i64 = try (Spellings::of(&state.spelled, &state.search.tables.types, output) can Global{Read,Write})
            try goal_of(state, given[:], wanted, fuel, required)

        # Gives a new request all its steps.
        def begun(state: mutable PlannerState&) -> void can[Memory.Allocate, Abort.Panic]:
            state.search.cost.steps <- 0
            state.search.cost.nested <- 0
            Unification::restored(&state.search.tables.bindings, BindingMark{slots: 0, trail: 0})
            state.search.open.frames.resize(0)
            state.search.open.partial.resize(0)
            state.search.open.links.resize(0)
            state.search.open.seen.resize(0)

        # The first plan at the least depth, or -1.
        def shallow(state: mutable PlannerState&, chosen: RuleSelection, goal: Goal) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            start: i64 = earliest(&state.rules, &state.search.tables, chosen, goal)
            return -1 if start < 0
            for depth in start..<goal.depth + 1 |state| -> -1:
                found: i64 = try Planner::planned(&state.rules, &state.search, chosen, Goal{list: goal.list, term: goal.term, depth: depth, required: goal.required})
                return found if found >= 0

        # The route of all rules but the excluded ones, or -1.
        def direct(state: mutable PlannerState&, excluded: view[i64], goal: Goal) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            begun(state)
            try shallow(state, excluded_run(state, excluded, Rules::count(&state.rules)), goal)

        # Up to `count` routes, each the one of all rules but those that a route before it calls and that are not shared.
        def disjoint(state: mutable PlannerState&, goal: Goal, count: i64) -> darray[i64] error[PlannerError] can[SharedRules, Memory.Allocate, Abort.Panic]:
            while routes.count.i64() < count |state, routes: darray[i64] = [], used: darray[i64] = []| -> routes:
                more: darray[i64] = |state, routes|
                    route: i64 = try direct(state, used[:], goal)
                    return routes if route < 0
                    routes.push(route)
                    [rule for rule in PlanNodes::called(&state.rules, &state.search.plans, route) if not (try SharedRules.shared(rule))]
                # A route of shared rules alone would be found again and again.
                break if more.count == 0
                used.extend(more[:])

        # Whether every price, call and rate is a number to add, and there is a rate for every rule or none.
        def priceable(rules: RuleTable&, pricing: Pricing) -> bool can[Abort.Panic]:
            return false if pricing.length < 0 or (pricing.rates.len > 0 and pricing.rates.len.i64() != Rules::count(rules))
            (all cost in rules.prices.costs where cost == cost) and (all count in rules.prices.calls where Prices::calls(count, pricing) == Prices::calls(count, pricing))

        # The row of the graph's orders that ends in the goal, or -1 where nothing meets it. The inputs at the places of
        # list `optional` may be missing.
        def ways(state: mutable PlannerState&, excluded: view[i64], goal: Goal, optional: i64) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            begun(state)
            root: i64 = try Planner::node_of(&state.rules, &state.search, &state.graph, excluded_run(state, excluded, Rules::count(&state.rules)), goal, optional)
            WayGraphs::order(&state.graph, root) if WayGraphs::has_way(&state.graph, root) else -1

        # The plans no other beats, the cheapest first, or the cheapest alone where the pricing has no error rates.
        def priced(state: mutable PlannerState&, excluded: view[i64], goal: Goal, pricing: Pricing) -> darray[PricedPlan] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            raise PlannerError.Price if not priceable(&state.rules, pricing)
            try priced_ways(state, try ways(state, excluded, goal, Planner::NoPositions), pricing)

        # The same where a caller judges what the slots of some rules come to.
        def judged(state: mutable PlannerState&, excluded: view[i64], goal: Goal, pricing: Pricing) -> darray[PricedPlan] error[PlannerError] can[FillingJudge, Memory.Allocate, Abort.Panic]:
            raise PlannerError.Price if not priceable(&state.rules, pricing)
            try judged_ways(state, try ways(state, excluded, goal, Planner::NoPositions), pricing)

        # The plans for a row of the graph's orders, or none for -1.
        def priced_ways(state: mutable PlannerState&, order: i64, pricing: Pricing) -> darray[PricedPlan] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            can FillingJudge with SlotsAddUp():
                return try judged_ways(state, order, pricing)

        def judged_ways(state: mutable PlannerState&, order: i64, pricing: Pricing) -> darray[PricedPlan] error[PlannerError] can[FillingJudge, Memory.Allocate, Abort.Panic]:
            return [] if order < 0
            NodePricing::fit(&state.room, &state.graph)
            nodes: darray[i64] = Rows::row(&state.graph.orders, order).clone()
            root: i64 = nodes[nodes.count - 1]
            charges: darray[f64] = Prices::charges(&state.rules, pricing)
            if pricing.rates.len > 0:
                state.search.cost.steps <- 0
                try NodePricing::weigh(&state.rules, &state.search, &state.graph, nodes[:], pricing, charges[:], &state.room.frontiers)
                NodePricing::row(&state.room.frontiers, root).clone()
            else:
                _ = |state|
                    all_there: u8[1] = [1]
                    NodePricing::settle(&state.rules, &state.graph, nodes[:], pricing, charges[:], all_there[0:0], &state.room.prices)
                plan: i64 = |state|
                    known: mutable NumberMap = NumberMaps::empty()
                    Planner::cheapest_plan(&state.rules, &state.search, &state.graph, &state.room.prices, &known, root)
                [PricedPlan{plan: plan, cost: state.room.prices.costs[root], risk: 0.0}]

        # Prices the row of the graph's orders for each subset of the optional inputs into `costs`, and leaves those without
        # a plan as they are.
        def priced_subsets(state: mutable PlannerState&, order: i64, rows: SubsetRows, costs: mutable view[f64]) -> void error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            NodePricing::fit(&state.room, &state.graph)
            fixed, varying, root =
                nodes: view[i64] = Rows::row(&state.graph.orders, order)
                ([number for number in nodes if not state.graph.varies[number]], [number for number in nodes if state.graph.varies[number]], nodes[nodes.len - 1])
            for row, length in rows.lengths.enumerate() |state, costs, charges: darray[f64] = []|:
                _ = |state, charges|
                    pricing: Pricing = Pricing{length: length, expected: rows.expected, rates: costs[0:0]}
                    if row == 0 or length != rows.lengths[row - 1]:
                        raise PlannerError.Price if not priceable(&state.rules, pricing)
                        charges <- Prices::charges(&state.rules, pricing)
                        NodePricing::settle(&state.rules, &state.graph, fixed[:], pricing, charges[:], rows.masks[0:0], &state.room.prices)
                    NodePricing::settle(&state.rules, &state.graph, varying[:], pricing, charges[:], rows.masks[row * rows.optional.len:(row + 1) * rows.optional.len], &state.room.prices)
                costs[row] <- state.room.prices.costs[root] if state.room.prices.ways[root] >= 0 else costs[row]

        # The number of a question for a stable route.
        def question(state: mutable PlannerState&, excluded: view[i64], goal: Goal) -> i64 can[Memory.Allocate, Abort.Panic]:
            words: i64[5] = [WordTables::intern(&state.search.tables.lists, Closures::ascending(excluded)[:]), goal.list, goal.term, goal.depth, goal.required]
            WordTables::intern(&state.kept.asked, words[:])

        def answered(state: PlannerState&, number: i64) -> FoundRoute can[Abort.Panic]:
            FoundRoute{run: NumberMaps::found(&state.kept.runs, number, -1), plan: NumberMaps::found(&state.kept.plans, number, -1)}

        # The route of the shortest run of rules, without the excluded ones, that has any.
        def stable(state: mutable PlannerState&, excluded: view[i64], goal: Goal) -> FoundRoute error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            if excluded.len > 0:
                # A route that needs only rules before the first excluded one stays as it is.
                whole: FoundRoute = answered(state, question(state, excluded[0:0], goal))
                return whole if whole.plan >= 0 and (all rule in excluded where rule >= whole.run)
            number: i64 = question(state, excluded, goal)
            known: FoundRoute = answered(state, number)
            if known.plan >= 0 or known.run == Rules::count(&state.rules):
                known
            else:
                begun(state)
                found: FoundRoute = try searched(state, excluded, goal)
                NumberMaps::put(&state.kept.runs, number, found.run)
                NumberMaps::put(&state.kept.plans, number, found.plan)
                found

        # The plan that calls one rule on all that is given, in this order, with a stable route for each slot; or -1. Its
        # slots may use every rule that is not excluded, the rule itself too.
        def bound(state: mutable PlannerState&, excluded: view[i64], rule: i64, goal: Goal) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            return -1 if goal.depth < (2 if Rows::size(&state.rules.inputs, rule) > 0 else 1) or (any other in excluded where other == rule)
            values: darray[i64] = get Planner::called_at(&state.rules, &state.search.tables.types, rule, WordTables::entry(&state.search.tables.lists, goal.list), goal.term) else return -1
            slots: darray[i64] = |state|
                first, stop = Rules::slots_of(&state.rules, rule)
                for slot in first..<stop |state, found: darray[i64] = []| -> found:
                    route: FoundRoute = try stable(state, excluded, Planner::slot_goal(&state.rules, &state.search, slot, values[:], goal.depth - 1))
                    return -1 if route.plan < 0
                    found.push(route.plan)
            Planner::called(&state.search, rule, goal.list, slots[:], values[:])
