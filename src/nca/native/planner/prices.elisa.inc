"""
The cheapest plan, and the plans that no other beats in both cost and error bound (THEORY §13,
Theorems 13.4 to 13.9), over the ways to meet a request. A plan costs what the rules in it cost, a filling as
often as its rule calls the slot and the body of a map once for each element of the sequence, and error bounds
add up alike. Among equal plans the first in the order of the search stays.
"""
include "./graphs.elisa.inc"
include "./plan_nodes.elisa.inc"

extern fabs(x: f64) -> f64

# How plans are priced: the elements a sequence has, and whether slots are called as often as expected or as at worst.
# `rates` has each rule's error rate, or nothing to ask for the cheapest plan alone. A rule whose rate is negative or not a
# number has an unknown one and is not used.
struct Pricing:
    length: i64
    expected: bool
    rates: view[f64]

# One request priced for each row of `masks`, which has a byte for each input in `optional`, zero where it is missing.
struct SubsetRows:
    optional: view[i64]
    masks: view[u8]
    lengths: view[i64]
    expected: bool

struct PricedPlan:
    plan: i64
    cost: f64
    risk: f64

# The least cost of each node priced and its way with that cost, or -1 where it has none.
struct NodePrices:
    costs: mutable darray[f64]
    ways: mutable darray[i64]

# The plans kept for node n are `plans[starts[n]:ends[n]]`, the cheapest first and the most reliable last.
struct NodeFrontiers:
    starts: mutable darray[i64]
    ends: mutable darray[i64]
    plans: mutable darray[PricedPlan]

# Room for the prices of a graph's nodes, kept so that each pricing need not make it again.
struct PriceRoom:
    prices: mutable NodePrices
    frontiers: mutable NodeFrontiers

# What the slots of a rule add to a plan that calls it.
struct SlotShare:
    cost: f64
    risk: f64

# What goes into the slots of a rule may come to something else than its sum, for example where the second is only called
# when the first is unsure. Whoever weighs plans asks its caller before it adds up.
effect FillingJudge:
    # What the slots of a rule add with these plans in them, or null for each one's price as often as it is called. It must
    # not fall when a plan in a slot costs more or errs more: the plans that no other beats are found only then.
    def share(rules: RuleTable&, search: RouteSearch&, rule: i64, fillings: view[PricedPlan]) -> SlotShare? error[PlannerError]

handler static SlotsAddUp() for FillingJudge:
    def share(rules: RuleTable&, search: RouteSearch&, rule: i64, fillings: view[PricedPlan]) -> SlotShare? error[PlannerError]:
        null

module Prices:
    public:
        # Whether one of the plans is as good in both. They come in the order of their costs.
        def beaten(kept: view[PricedPlan], cost: f64, risk: f64) -> bool can[Abort.Panic]:
            any other in kept where other.cost <= cost and other.risk <= risk

        # The plans with one that none of them beats, without those it beats.
        def joined(kept: view[PricedPlan], plan: PricedPlan) -> darray[PricedPlan] can[Memory.Allocate, Abort.Panic]:
            place: usize = (index + 1 for other in kept while other.cost < plan.cost with index: usize = 0)
            for other in kept[place:] |found: darray[PricedPlan] = kept[0:place].clone().push(plan)| -> found:
                found <- found.push(other) if other.risk < plan.risk

        def calls(calls: SlotCharge, pricing: Pricing) -> f64:
            calls.expected_fixed + calls.expected_rate * pricing.length.f64() if pricing.expected else calls.fixed + calls.rate * pricing.length.f64()

        # How often each slot of the rules is called.
        def charges(rules: RuleTable&, pricing: Pricing) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
            [calls(charge, pricing) for charge in rules.prices.calls]

        # What a way adds up to: a map its body once for each element and its source, and a rule its own share, its
        # slots as often as they are called and its arguments. `values` has the share of each of `parts`.
        def total(rules: RuleTable&, pricing: Pricing, charges: view[f64], kind: i64, own: f64, parts: view[i64], values: view[f64]) -> f64 can[Abort.Panic]:
            if kind == Planner::Mapped:
                pricing.length.f64() * values[parts[0]] + values[parts[1]]
            else:
                first, stop = Rules::slots_of(rules, kind)
                slots = (step(sum, charges[first + slot.i64()] * values[part]) for slot, part in parts[0:stop - first].enumerate() with sum: (whole: f64, dropped: f64) = (0.0, 0.0))
                arguments = (step(sum, values[part]) for part in parts[stop - first:] with sum: (whole: f64, dropped: f64) = (0.0, 0.0))
                own + rounded(slots) + rounded(arguments)

        # What a rule adds up to whose slots come to `share`: that, its own share and its arguments.
        def with_share(own: f64, share: f64, arguments: view[f64]) -> f64:
            own + share + rounded((step(sum, value) for value in arguments with sum: (whole: f64, dropped: f64) = (0.0, 0.0)))

    private:
        # What rounding drops from a sum is kept and added last. A plan's total then does not hang on the order of its
        # parts, so that plans of the same parts cost the same and the first of them stays, and error bounds that differ
        # by many powers of ten add up without losing the small ones.
        def step(sum: (whole: f64, dropped: f64), value: f64) -> (whole: f64, dropped: f64):
            next = sum.whole + value
            larger = sum.whole if fabs(sum.whole) >= fabs(value) else value
            smaller = value if fabs(sum.whole) >= fabs(value) else sum.whole
            (next, sum.dropped + ((larger - next) + smaller))

        # The sum with what was dropped, or the sum alone where it left the range of the numbers.
        def rounded(sum: (whole: f64, dropped: f64)) -> f64:
            sum.whole + sum.dropped if sum.dropped - sum.dropped == 0.0 else sum.whole

module NodePricing:
    private:
        # Whether a way can be taken: its input is there where that is optional, and all its parts have a price.
        def open_to(graph: WayGraph&, way: i64, present: view[u8], prices: NodePrices&) -> bool can[Abort.Panic]:
            input: i64 = graph.rows.ways[way].input
            (input < 0 or present[input] != 0) and (all part in Rows::row(&graph.rows.parts, way) where prices.ways[part] >= 0)

        def cost_of(rules: RuleTable&, graph: WayGraph&, way: i64, pricing: Pricing, charges: view[f64], costs: view[f64]) -> f64 can[Abort.Panic]:
            kind: i64 = graph.rows.ways[way].kind
            return 0.0 if kind == Planner::Given
            Prices::total(rules, pricing, charges, kind, rules.prices.costs[kind] if kind >= 0 else 0.0, Rows::row(&graph.rows.parts, way), costs)

        def cheapest(rules: RuleTable&, graph: WayGraph&, node: i64, pricing: Pricing, charges: view[f64], present: view[u8], prices: NodePrices&) -> (cost: f64, way: i64) can[Abort.Panic]:
            first, stop = WayGraphs::ways_of(graph, node)
            for way in first..<stop |least: f64 = 0.0, best: i64 = -1| -> (least, best):
                continue if not open_to(graph, way, present, prices)
                cost: f64 = cost_of(rules, graph, way, pricing, charges, prices.costs[:])
                least, best <- (cost, way) if best < 0 or cost < least

        # What the caller says that the slots of a way's rule come to, or null where they add up.
        def judged(rules: RuleTable&, search: RouteSearch&, rule: i64, chosen: view[PricedPlan]) -> SlotShare? error[PlannerError] can[FillingJudge, Abort.Panic]:
            return null if rule < 0
            first, stop = Rules::slots_of(rules, rule)
            share: SlotShare? = try FillingJudge.share(rules, search, rule, chosen[0:stop - first])
            if share is said:
                raise PlannerError.Price if not (said.cost - said.cost == 0.0 and said.risk - said.risk == 0.0)
            share

        # Whether the choice of plans for the arguments of a rule starts over, so that its slots have new ones.
        def starts_over(rules: RuleTable&, rule: i64, choice: view[i64]) -> bool can[Abort.Panic]:
            return false if rule < 0
            first, stop = Rules::slots_of(rules, rule)
            all place in choice[stop - first:] where place == 0

        # A way's plan with a chosen plan for each of its parts, not made yet, and what it comes to.
        def weighed(rules: RuleTable&, kind: i64, pricing: Pricing, charges: view[f64], chosen: view[PricedPlan], share: SlotShare?) -> SlotShare can[Memory.Allocate, Abort.Panic]:
            costs: darray[f64] = [plan.cost for plan in chosen]
            risks: darray[f64] = [plan.risk for plan in chosen]
            own: SlotShare = SlotShare{cost: rules.prices.costs[kind], risk: pricing.rates[kind]} if kind >= 0 else SlotShare{cost: 0.0, risk: 0.0}
            if share is slots:
                first, stop = Rules::slots_of(rules, kind)
                SlotShare{cost: Prices::with_share(own.cost, slots.cost, costs[stop - first:]), risk: Prices::with_share(own.risk, slots.risk, risks[stop - first:])}
            else:
                places: darray[i64] = [place.i64() for place in 0..<chosen.len]
                SlotShare{cost: Prices::total(rules, pricing, charges, kind, own.cost, places[:], costs[:]), risk: Prices::total(rules, pricing, charges, kind, own.risk, places[:], risks[:])}

        # The plans that choose a kept plan for every part of a way, joined to `kept`.
        def with_choices(rules: RuleTable&, search: mutable RouteSearch&, graph: WayGraph&, way: i64, pricing: Pricing, charges: view[f64], frontiers: NodeFrontiers&, kept: mutable darray[PricedPlan]) -> darray[PricedPlan] error[PlannerError] can[FillingJudge, Memory.Allocate, Abort.Panic]:
            taken: Way = graph.rows.ways[way]
            return Prices::joined(kept[:], PricedPlan{plan: taken.detail, cost: 0.0, risk: 0.0}) if taken.kind == Planner::Given
            return kept if taken.kind >= 0 and not (pricing.rates[taken.kind] >= 0.0)
            parts: view[i64] = Rows::row(&graph.rows.parts, way)
            return kept if any part in parts where row(frontiers, part).len == 0
            choice: mutable darray[i64] = [0 for _ in parts]
            while true |search, choice, kept, share: SlotShare? = null| -> kept:
                try Planner::counted(&search.cost)
                kept <- |search, share|
                    chosen: darray[PricedPlan] = [row(frontiers, part)[choice[place]] for place, part in parts.enumerate()]
                    share <- try judged(rules, search, taken.kind, chosen[:]) if starts_over(rules, taken.kind, choice[:]) else share
                    price: SlotShare = weighed(rules, taken.kind, pricing, charges, chosen[:], share)
                    if Prices::beaten(kept[:], price.cost, price.risk):
                        kept
                    else:
                        nodes: darray[i64] = [plan.plan for plan in chosen]
                        Prices::joined(kept[:], PricedPlan{plan: Planner::made(rules, search, taken, nodes[:]), cost: price.cost, risk: price.risk})
                break if not advances(frontiers, parts, &choice)

        # Goes to the next way to choose a plan for every part, the last part's changing fastest. False after the last.
        def advances(frontiers: NodeFrontiers&, parts: view[i64], choice: mutable darray[i64]&) -> bool can[Abort.Panic]:
            for back in 1..<parts.len + 1 |choice| -> false:
                choice[parts.len - back] <- choice[parts.len - back] + 1
                return true if choice[parts.len - back] < row(frontiers, parts[parts.len - back]).len.i64()
                choice[parts.len - back] <- 0

    public:
        def no_room() -> PriceRoom can[Memory.Allocate]:
            PriceRoom{prices: NodePrices{costs: [], ways: []}, frontiers: NodeFrontiers{starts: [], ends: [], plans: []}}

        # Makes room for every node of the graph.
        def fit(room: mutable PriceRoom&, graph: WayGraph&) -> void can[Memory.Allocate, Abort.Panic]:
            return if room.prices.costs.count >= graph.ends.count
            room.prices.costs.resize(graph.ends.count)
            room.prices.ways.resize(graph.ends.count)
            room.frontiers.starts.resize(graph.ends.count)
            room.frontiers.ends.resize(graph.ends.count)

        def row[@storage](frontiers: NodeFrontiers& @storage, node: i64) -> view[PricedPlan] @storage can[Abort.Panic]:
            requires node >= 0
            frontiers.plans[frontiers.starts[node]:frontiers.ends[node]]

        # Prices the nodes one after the other. `present` tells for each optional input whether it is there.
        def settle(rules: RuleTable&, graph: WayGraph&, nodes: view[i64], pricing: Pricing, charges: view[f64], present: view[u8], prices: mutable NodePrices&) -> void can[Abort.Panic]:
            for node in nodes |prices|:
                cost, way = cheapest(rules, graph, node, pricing, charges, present, prices)
                prices.costs[node] <- cost
                prices.ways[node] <- way

        # Finds the plans of each of the nodes that no other beats in both cost and error bound.
        def weigh(rules: RuleTable&, search: mutable RouteSearch&, graph: WayGraph&, nodes: view[i64], pricing: Pricing, charges: view[f64], frontiers: mutable NodeFrontiers&) -> void error[PlannerError] can[FillingJudge, Memory.Allocate, Abort.Panic]:
            frontiers.plans.resize(0)
            for node in nodes |search, frontiers|:
                frontiers.starts[node] <- frontiers.plans.count.i64()
                _ = |search, frontiers|
                    first, stop = WayGraphs::ways_of(graph, node)
                    kept: darray[PricedPlan] =
                        for way in first..<stop |search, plans: darray[PricedPlan] = []| -> plans:
                            plans <- try with_choices(rules, search, graph, way, pricing, charges, frontiers, plans)
                    for plan in kept |frontiers|:
                        frontiers.plans.push(plan)
                frontiers.ends[node] <- frontiers.plans.count.i64()

extend Planner:
    public:
        # The plan that goes a way whose parts have these plans.
        def made(rules: RuleTable&, search: mutable RouteSearch&, way: Way, plans: view[i64]) -> i64 can[Memory.Allocate, Abort.Panic]:
            if way.kind == Given:
                way.detail
            elif way.kind == Mapped:
                mapped(search, way.detail, plans[0], plans[1])
            else:
                first, stop = Rules::slots_of(rules, way.kind)
                values: darray[i64] = WordTables::entry(&search.tables.lists, way.detail).clone()
                applied(search, way.kind, plans[stop - first:], plans[0:stop - first], values[:])

        # The cheapest plan of a priced node. `known` has the plans of nodes already made.
        def cheapest_plan(rules: RuleTable&, search: mutable RouteSearch&, graph: WayGraph&, prices: NodePrices&, known: mutable NumberMap&, node: i64) -> i64 can[Memory.Allocate, Abort.Panic]:
            if not NumberMaps::holds(known, node):
                plans: darray[i64] =
                    for part in Rows::row(&graph.rows.parts, prices.ways[node]) |search, known, found: darray[i64] = []| -> found:
                        found.push(cheapest_plan(rules, search, graph, prices, known, part))
                NumberMaps::put(known, node, made(rules, search, graph.rows.ways[prices.ways[node]], plans[:]))
            NumberMaps::found(known, node, -1)
