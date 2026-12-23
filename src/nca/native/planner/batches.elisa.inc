"""
Many requests answered in one call. Each has its own steps, so one that is refused leaves the others
their answers. Plans share their nodes, and a node is described once however many plans have it.
"""
include "./routes.elisa.inc"

# Requests as lines of text, each with the number of its inputs, or no numbers to take the text at its word. A request must
# use those of its inputs whose places are in its row of `required`, whose rows end at `required_ends`, or none
# where there are no rows. A request r with a rule in `called[r]`, not -1, asks for the plan that calls this rule on its
# inputs in their order. Without `called` none does.
struct RequestRows:
    text: view[u8]
    inputs: view[i64]
    required: view[i64]
    required_ends: view[i64]
    called: view[i64]
    depth: i64

# Request r started from the types of list `lists[r]`. Its plan is `plans[r]`, which `runs[r]` rules have, or -1. It was
# answered where `statuses[r]` is 0, and otherwise refused for the reason with that number.
struct RouteAnswers:
    lists: mutable darray[i64]
    runs: mutable darray[i64]
    plans: mutable darray[i64]
    statuses: mutable darray[i64]

# What each request of a batch is priced with: a query for each length, with its own row of the rules' error rates in
# `rates`, or no rates at all to ask for the cheapest plan alone. With rates and a `limit` that is not negative, only the
# cheapest plan with at most that error bound is wanted, and otherwise every plan worth its cost.
struct PriceQueries:
    lengths: view[i64]
    rates: view[f64]
    limit: f64
    expected: bool
    compensated: bool

# A cell for each request and query, the queries changing fastest. Its plans end at `ends`, the cheapest first, and are
# none where the request has none or was refused, which `statuses` tells for each request.
struct PriceAnswers:
    ends: mutable darray[i64]
    plans: mutable darray[PricedPlan]
    statuses: mutable darray[i64]

module RouteBatches:
    private:
        # Where each line ends. A text without a byte has no line.
        def line_ends(text: view[u8]) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            ends: mutable darray[usize] = [place for place, byte in text.enumerate() if byte == RoutePlans::Newline]
            ends.push(text.len) if text.len > 0 else ends

        def goal_of(planner: mutable RoutePlanner&, requests: RequestRows, request: usize, line: view[u8]) -> Goal error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            RoutePlans::rested(planner)
            required: view[i64] =
                if requests.required_ends.len == 0:
                    requests.required[0:0]
                else:
                    requests.required[(requests.required_ends[request - 1] if request > 0 else 0):requests.required_ends[request]]
            goal: Goal = try RoutePlans::requested(&planner.state, line, requests.depth, required)
            raise PlannerError.Malformed if requests.inputs.len > 0 and WordTables::entry(&planner.state.search.tables.lists, goal.list).len.i64() != requests.inputs[request]
            goal

        def found(planner: mutable RoutePlanner&, goal: Goal, excluded: view[i64], called: i64, stable: bool) -> FoundRoute error[PlannerError] can[Memory.Allocate, Abort.Panic]:
            if called >= 0:
                raise PlannerError.Unknown if called >= Rules::count(&planner.state.rules)
                FoundRoute{run: Rules::count(&planner.state.rules), plan: try RoutePlans::bound(&planner.state, excluded, called, goal)}
            elif stable:
                try RoutePlans::stable(&planner.state, excluded, goal)
            else:
                FoundRoute{run: Rules::count(&planner.state.rules), plan: try RoutePlans::direct(&planner.state, excluded, goal)}

        def answer(planner: mutable RoutePlanner&, requests: RequestRows, request: usize, line: view[u8], excluded: view[i64], stable: bool, answers: mutable RouteAnswers&) -> void error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            best: FoundRoute = |planner, answers|
                goal: Goal = try goal_of(planner, requests, request, line)
                answers.lists[request] <- goal.list
                try found(planner, goal, excluded, requests.called[request] if requests.called.len > 0 else -1, stable)
            answers.runs[request] <- best.run
            answers.plans[request] <- best.plan

        def pricing_of(queries: PriceQueries, query: usize) -> Pricing can[Abort.Panic]:
            rules: usize = queries.rates.len / queries.lengths.len
            Pricing{length: queries.lengths[query], expected: queries.expected, compensated: queries.compensated, rates: queries.rates[query * rules:(query + 1) * rules]}

        # Adds the plans that are wanted and ends their cell.
        def answer_price(answers: mutable PriceAnswers&, found: view[PricedPlan], limit: f64) -> void can[Memory.Allocate, Abort.Panic]:
            for plan in found |answers|:
                continue if limit >= 0.0 and not (plan.risk <= limit)
                answers.plans.push(plan)
                break if limit >= 0.0
            answers.ends.push(answers.plans.count.i64())

        # Adds the cells of a request.
        def price(planner: mutable RoutePlanner&, requests: RequestRows, request: usize, line: view[u8], excluded: view[i64], queries: PriceQueries, answers: mutable PriceAnswers&) -> void error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            order: i64 = |planner|
                goal: Goal = try goal_of(planner, requests, request, line)
                try RoutePlans::ways(&planner.state, excluded, goal, Planner::NoPositions)
            for query in 0..<queries.lengths.len |planner, answers|:
                pricing: Pricing = pricing_of(queries, query)
                raise PlannerError.Price if not RoutePlans::priceable(&planner.state.rules, pricing)
                found: darray[PricedPlan] = try RoutePlans::priced_ways(&planner.state, order, pricing)
                answer_price(answers, found[:], queries.limit)

        # Gives a refused request `cells` cells without plans in place of those it has from cell `first` on.
        def emptied(answers: mutable PriceAnswers&, first: usize, cells: usize) -> void can[Memory.Allocate, Abort.Panic]:
            before: i64 = answers.ends[first - 1] if first > 0 else 0
            answers.plans.resize(before.usize())
            answers.ends.resize(first)
            for _ in 0..<cells |answers|:
                answers.ends.push(before)

        # Whether every place is one of the list and no required one.
        def may_be_missing(planner: RoutePlanner&, goal: Goal, optional: view[i64]) -> bool can[Abort.Panic]:
            count: i64 = WordTables::entry(&planner.state.search.tables.lists, goal.list).len.i64()
            required: view[i64] = WordTables::entry(&planner.state.search.tables.lists, goal.required)
            all place in optional where place >= 0 and place < count and Planner::first_place(required, place) < 0

    public:
        # The reasons numbered from 1.
        def number_of(reason: PlannerError) -> i64:
            match reason:
                PlannerError.Malformed: 1
                PlannerError.Open: 2
                PlannerError.Exceeded: 3
                PlannerError.Unknown: 4
                PlannerError.Price: 5
                PlannerError.Unsupported: 6

        # Answers a line of the text after the other. Null where there are not as many lines as numbers of inputs, rows
        # of required places or rules to call.
        def answered(planner: mutable RoutePlanner&, requests: RequestRows, excluded: view[i64], stable: bool) -> RouteAnswers? can[Memory.Allocate, Memory.Release, Abort.Panic]:
            ends: darray[usize] = line_ends(requests.text)
            return null if requests.inputs.len > 0 and requests.inputs.len != ends.count
            return null if requests.required_ends.len > 0 and requests.required_ends.len != ends.count
            return null if requests.called.len > 0 and requests.called.len != ends.count
            answers: mutable RouteAnswers = RouteAnswers{lists: [-1 for _ in ends], runs: [-1 for _ in ends], plans: [-1 for _ in ends], statuses: [0 for _ in ends]}
            for request, end in ends.enumerate() |planner, answers| -> answers:
                start: usize = ends[request - 1] + 1 if request > 0 else 0
                answers.statuses[request] <-
                    catch answer(planner, requests, request, requests.text[start:end], excluded, stable, &answers):
                        _: 0
                        error reason: number_of(reason)

        # Prices a line of the text after the other. Null where the rows do not match the requests, the queries or the rules.
        def priced(planner: mutable RoutePlanner&, requests: RequestRows, excluded: view[i64], queries: PriceQueries) -> PriceAnswers? can[Memory.Allocate, Memory.Release, Abort.Panic]:
            ends: darray[usize] = line_ends(requests.text)
            return null if (requests.inputs.len > 0 and requests.inputs.len != ends.count) or (requests.required_ends.len > 0 and requests.required_ends.len != ends.count)
            return null if queries.rates.len > 0 and queries.rates.len != queries.lengths.len * Rules::count(&planner.state.rules).usize()
            for request, end in ends.enumerate() |planner, answers: PriceAnswers = PriceAnswers{ends: [], plans: [], statuses: []}| -> answers:
                status: i64 = |planner, answers|
                    start: usize = ends[request - 1] + 1 if request > 0 else 0
                    catch price(planner, requests, request, requests.text[start:end], excluded, queries, &answers):
                        _: 0
                        error reason: number_of(reason)
                answers.statuses.push(status)
                emptied(&answers, request * queries.lengths.len, queries.lengths.len) if status != 0

        # Prices the subsets of a request's inputs, a subset with each length, into `costs`: not a number where the
        # subset has no plan. The ways are those found with every input there.
        def subsets(planner: mutable RoutePlanner&, requests: RequestRows, excluded: view[i64], rows: SubsetRows, costs: mutable view[f64]) -> void error[PlannerError] can[Memory.Allocate, Memory.Release, Abort.Panic]:
            order: i64 = |planner|
                goal: Goal = try goal_of(planner, requests, 0, requests.text)
                raise PlannerError.Unknown if not may_be_missing(planner, goal, rows.optional) or rows.masks.len != rows.optional.len * rows.lengths.len or costs.len != rows.lengths.len
                try RoutePlans::ways(&planner.state, excluded, goal, WordTables::intern(&planner.state.search.tables.lists, rows.optional))
            for index in 0..<costs.len |costs|:
                costs[index] <- 0.0 / 0.0
            return if order < 0
            try RoutePlans::priced_subsets(&planner.state, order, rows, costs)
