"""
The cheapest plan, and the plans that no other beats in both cost and error bound (THEORY §13,
Theorems 13.4 to 13.9). A plan costs what the rules in it cost, a filling as often as its rule calls
the slot and the body of a map once for each element of the sequence, and error bounds add up alike.
Among equal plans the first in the order of the search stays.
"""
include "./patterns.elisa.inc"

extern fabs(x: f64) -> f64

# How plans are priced: the elements a sequence has, whether slots are called as often as expected or as at worst, and
# whether sums make good what rounding loses. `rates` has each rule's error rate, not a number where it is unknown and
# the rule may not be used, or nothing to ask for the cheapest plan alone.
struct Pricing:
    length: i64
    expected: bool
    compensated: bool
    rates: view[f64]

struct PricedPlan:
    plan: i64
    cost: f64
    risk: f64

# The plans kept for each goal asked, up to its `ends`, the cheapest first and the most reliable last.
struct PricedPlans:
    asked: mutable WordTable
    ends: mutable darray[i64]
    plans: mutable darray[PricedPlan]

# A rule at known types. `parts` has the numbers of the goals of its slots and then those of its arguments.
struct PricedRule:
    rule: i64
    values: view[i64]
    parts: view[i64]

module Prices:
    public:
        def empty() -> PricedPlans can[Memory.Allocate]:
            PricedPlans{asked: WordTables::empty(), ends: [], plans: []}

        # The plans kept for a goal, none for goal -1.
        def row[@storage](prices: PricedPlans& @storage, goal: i64) -> view[PricedPlan] @storage can[Abort.Panic]:
            prices.plans[0:0] if goal < 0 else prices.plans[(prices.ends[goal - 1] if goal > 0 else 0):prices.ends[goal]]

        # Whether one of the plans is as good in both. They come in the order of their costs.
        def beaten(kept: view[PricedPlan], cost: f64, risk: f64) -> bool can[Abort.Panic]:
            any other in kept where other.cost <= cost and other.risk <= risk

        # The plans with one that none of them beats, without those it beats.
        def joined(kept: view[PricedPlan], plan: PricedPlan) -> darray[PricedPlan] can[Memory.Allocate, Abort.Panic]:
            place: usize = (index + 1 for other in kept while other.cost < plan.cost with index: usize = 0)
            for other in kept[place:] |found: darray[PricedPlan] = kept[0:place].clone().push(plan)| -> found:
                found <- found.push(other) if other.risk < plan.risk

        # The sum as Python's `sum` gives it: where `compensated`, what rounding drops is kept and added last.
        def summed(values: view[f64], compensated: bool) -> f64:
            sum = (step(sum, value) for value in values with sum: (whole: f64, dropped: f64) = (0.0, 0.0))
            sum.whole + sum.dropped if compensated and sum.dropped - sum.dropped == 0.0 else sum.whole

        def calls(calls: SlotCharge, pricing: Pricing) -> f64:
            calls.expected_fixed + calls.expected_rate * pricing.length.f64() if pricing.expected else calls.fixed + calls.rate * pricing.length.f64()

        # Goes to the next way to choose a plan for every part, the last part's changing fastest. False after the last.
        def advances(prices: PricedPlans&, parts: view[i64], choice: mutable darray[i64]&) -> bool can[Abort.Panic]:
            for back in 1..<parts.len + 1 |choice| -> false:
                choice[parts.len - back] <- choice[parts.len - back] + 1
                return true if choice[parts.len - back] < row(prices, parts[parts.len - back]).len.i64()
                choice[parts.len - back] <- 0

    private:
        def step(sum: (whole: f64, dropped: f64), value: f64) -> (whole: f64, dropped: f64):
            next = sum.whole + value
            larger = sum.whole if fabs(sum.whole) >= fabs(value) else value
            smaller = value if fabs(sum.whole) >= fabs(value) else sum.whole
            (next, sum.dropped + ((larger - next) + smaller))

extend Planner:
    private:
        # The values of its variables a rule may be used at for the goal, each a list of types, in the order of the search.
        def usable_values(rules: RuleTable&, search: mutable RouteSearch&, chosen: Selection, goal: Goal, rule: i64) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            values: mutable darray[i64] = [-1 for _ in 0..<Rows::size(&rules.variables, rule)]
            return [] if not TypeTerms::matches(&search.tables.types, rules.outputs[rule], goal.term, values[:])
            return [] if not promising(rules, search, chosen, goal, Closures::reached(rules, &search.tables, chosen, goal.list), rule, substituted_row(search, &rules.inputs, rule, values[:])[:])
            return [WordTables::intern(&search.tables.lists, values[:])] if not rules.free[rule]
            mark: OpenMark = OpenSearches::marked(search)
            first: usize = search.open.seen.count
            listed(search, mark, first, try rule_solved(rules, search, chosen, goal, rule, values[:], Frame.Listing(first)))

        # What a listing frame met from `first` on, once its search is done.
        def listed(search: mutable RouteSearch&, mark: OpenMark, first: usize, over: bool) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            met: darray[i64] = search.open.seen[first:search.open.seen.count].clone()
            _ = concluded(search, mark, first, over)
            met

        # The elements of the sequences a map from the goal's list may run over.
        def map_elements(rules: RuleTable&, search: mutable RouteSearch&, chosen: Selection, goal: Goal) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            sources: MapSources = map_sources(rules, search, chosen, goal.list)
            more: darray[i64] = |search|
                if not Elements::generic_sequences(rules, chosen):
                    []
                elif sources.inside >= 0:
                    others: i64 = Elements::others(&search.tables, &search.elements, sources.inside, sources.row)
                    Rows::row(&search.elements.listed, others).clone()
                else:
                    try open_elements(rules, search, chosen, goal, sources.row)
            for element in more |found: darray[i64] = Rows::row(&search.elements.listed, sources.row).clone()| -> found:
                found <- found.push(element)

        def open_elements(rules: RuleTable&, search: mutable RouteSearch&, chosen: Selection, goal: Goal, row: i64) -> darray[i64] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            mark: OpenMark = OpenSearches::marked(search)
            first: usize = search.open.seen.count
            slot: i64 = Unification::fresh(&search.tables.bindings, 1)
            listed(search, mark, first, try sources_solved(rules, search, chosen, goal.list, goal.depth, slot, framed(search, Frame.ListingSources(slot, first, row))))

        def frontier(rules: RuleTable&, search: mutable RouteSearch&, prices: mutable PricedPlans&, chosen: Selection, pricing: Pricing, goal: Goal) -> darray[PricedPlan] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            _ = |search|
                direct: i64 = given(search, goal)
                return [PricedPlan{plan: direct, cost: 0.0, risk: 0.0}] if direct >= 0
            made: darray[PricedPlan] = try with_rules(rules, search, prices, chosen, pricing, goal)
            return made if search.tables.types.elements[goal.term] < 0
            for element in try map_elements(rules, search, chosen, goal) |search, prices, kept: darray[PricedPlan] = made| -> kept:
                kept <- try with_map(rules, search, prices, chosen, pricing, goal, element, kept)

        def with_rules(rules: RuleTable&, search: mutable RouteSearch&, prices: mutable PricedPlans&, chosen: Selection, pricing: Pricing, goal: Goal) -> darray[PricedPlan] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            at: mutable RuleCursor = cursor(rules, &search.tables.types, goal.term)
            while rule >= 0 |search, prices, at, rule: i64 = next_rule(rules, chosen, &at), kept: darray[PricedPlan] = []| -> kept:
                if pricing.rates.len == 0 or pricing.rates[rule] == pricing.rates[rule]:
                    for values in try usable_values(rules, search, chosen, goal, rule) |search, prices, kept|:
                        kept <- try with_rule(rules, search, prices, chosen, pricing, goal, rule, WordTables::entry(&search.tables.lists, values).clone()[:], kept)
                rule <- next_rule(rules, chosen, &at)

        # `kept` with the plans that end in the rule at these values.
        def with_rule(rules: RuleTable&, search: mutable RouteSearch&, prices: mutable PricedPlans&, chosen: Selection, pricing: Pricing, goal: Goal, rule: i64, values: view[i64], kept: mutable darray[PricedPlan]) -> darray[PricedPlan] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            first, stop = Rules::slots_of(rules, rule)
            slots: darray[i64] =
                for slot in first..<stop |search, prices, parts: darray[i64] = []| -> parts:
                    parts.push(try priced(rules, search, prices, chosen, pricing, slot_goal(rules, search, slot, values, goal.depth - 1)))
                    return kept if Prices::row(prices, parts[parts.count - 1]).len == 0
            inputs: darray[i64] = substituted_row(search, &rules.inputs, rule, values)
            positions: darray[i64] = WordTables::entry(&search.tables.lists, goal.required).clone()
            walk: mutable AssignmentWalk = Sharing::begun(positions.count, inputs.count.i64())
            while Sharing::advances(&walk) |search, prices, walk, kept| -> kept:
                parts: darray[i64] =
                    for argument, term in inputs.enumerate() |search, prices, parts: darray[i64] = slots.clone()| -> parts:
                        parts.push(try priced(rules, search, prices, chosen, pricing, Goal{list: goal.list, term: term, depth: goal.depth - 1, required: shared(search, positions[:], &walk, argument.i64())}))
                kept <- try with_choices(rules, search, prices, pricing, PricedRule{rule: rule, values: values, parts: parts[:]}, kept)

        # `kept` with the rule applied to every choice of plans for its parts.
        def with_choices(rules: RuleTable&, search: mutable RouteSearch&, prices: PricedPlans&, pricing: Pricing, applying: PricedRule, kept: mutable darray[PricedPlan]) -> darray[PricedPlan] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            return kept if any part in applying.parts where Prices::row(prices, part).len == 0
            choice: mutable darray[i64] = [0 for _ in applying.parts]
            while true |search, choice, kept| -> kept:
                try counted(&search.cost)
                kept <- |search|
                    plans: darray[PricedPlan] = [Prices::row(prices, part)[choice[place]] for place, part in applying.parts.enumerate()]
                    cost: f64 = total_cost(rules, pricing, applying.rule, plans[:])
                    risk: f64 = total_risk(rules, pricing, applying.rule, plans[:]) if pricing.rates.len > 0 else 0.0
                    kept if Prices::beaten(kept[:], cost, risk) else Prices::joined(kept[:], PricedPlan{plan: chosen_plan(rules, search, applying, plans[:]), cost: cost, risk: risk})
                break if not Prices::advances(prices, applying.parts, &choice)

        def total_cost(rules: RuleTable&, pricing: Pricing, rule: i64, plans: view[PricedPlan]) -> f64 can[Memory.Allocate, Abort.Panic]:
            costs: darray[f64] = [plan.cost for plan in plans]
            totalled(rules, pricing, rule, rules.prices.costs[rule], costs[:])

        def total_risk(rules: RuleTable&, pricing: Pricing, rule: i64, plans: view[PricedPlan]) -> f64 can[Memory.Allocate, Abort.Panic]:
            risks: darray[f64] = [plan.risk for plan in plans]
            totalled(rules, pricing, rule, pricing.rates[rule], risks[:])

        # What a rule adds and what its parts do, the slots' as often as they are called.
        def totalled(rules: RuleTable&, pricing: Pricing, rule: i64, own: f64, parts: view[f64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            first, stop = Rules::slots_of(rules, rule)
            charged: f64 =
                slots: darray[f64] = [Prices::calls(rules.prices.calls[slot], pricing) * parts[slot - first] for slot in first..<stop]
                Prices::summed(slots[:], pricing.compensated)
            own + charged + Prices::summed(parts[stop - first:], pricing.compensated)

        def chosen_plan(rules: RuleTable&, search: mutable RouteSearch&, applying: PricedRule, plans: view[PricedPlan]) -> i64 can[Memory.Allocate, Abort.Panic]:
            nodes: darray[i64] = [plan.plan for plan in plans]
            first, stop = Rules::slots_of(rules, applying.rule)
            applied(search, applying.rule, nodes[stop - first:], nodes[0:stop - first], applying.values)

        # `kept` with the maps over sequences of the element.
        def with_map(rules: RuleTable&, search: mutable RouteSearch&, prices: mutable PricedPlans&, chosen: Selection, pricing: Pricing, goal: Goal, element: i64, kept: mutable darray[PricedPlan]) -> darray[PricedPlan] error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            body: i64 = try priced(rules, search, prices, chosen, pricing, Goal{list: single(search, element), term: search.tables.types.elements[goal.term], depth: goal.depth - 1, required: NoPositions})
            return kept if Prices::row(prices, body).len == 0
            source: i64 = try priced(rules, search, prices, chosen, pricing, Goal{list: goal.list, term: TypeTerms::sequence_of(&search.tables.types, element), depth: goal.depth - 1, required: goal.required})
            for inner in Prices::row(prices, body) |search, kept| -> kept:
                for outer in Prices::row(prices, source) |search, kept|:
                    try counted(&search.cost)
                    cost: f64 = pricing.length.f64() * inner.cost + outer.cost
                    risk: f64 = pricing.length.f64() * inner.risk + outer.risk
                    continue if Prices::beaten(kept[:], cost, risk)
                    kept <- Prices::joined(kept[:], PricedPlan{plan: mapped(search, element, inner.plan, outer.plan), cost: cost, risk: risk})

    public:
        # The number of a goal in `prices`, whose plans no other within its depth beats, or -1 at depth 0.
        def priced(rules: RuleTable&, search: mutable RouteSearch&, prices: mutable PricedPlans&, chosen: Selection, pricing: Pricing, goal: Goal) -> i64 error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            return -1 if goal.depth <= 0
            known: i64 = WordTables::find(&prices.asked, key_of(chosen, goal)[:])
            if known >= 0:
                known
            else:
                try stepped(&search.cost)
                for plan in try frontier(rules, search, prices, chosen, pricing, goal) |prices|:
                    prices.plans.push(plan)
                search.cost.nested <- search.cost.nested - 1
                prices.ends.push(prices.plans.count.i64())
                WordTables::append(&prices.asked, key_of(chosen, goal)[:])
                prices.ends.count.i64() - 1
