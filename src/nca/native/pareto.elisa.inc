include "./planning.elisa.inc"

# Each node belongs to one depth and query. Its children refer to the
# preceding depth. Only links in the current layer can change.
struct FrontierSpace:
    nodes: i64
    edges: i64

module Pareto:
    private:
        def advance(previous: view[i64], inputs: view[i64], links: view[i64], selected: mutable view[i64]) -> bool can[Abort.Panic]:
            requires inputs.len == selected.len
            for index in 0..<inputs.len |selected|:
                port: usize = inputs.len - 1 - index
                selected[port] <- links[selected[port]]
                return true if selected[port] >= 0
                selected[port] <- previous[inputs[port]]
            false

        def objective(own: f64, values: view[f64], selected: view[i64], fixed: view[f64], rates: view[f64], split: usize, length: f64, compensated: bool) -> f64 error[PlanningError] can[Abort.Panic]:
            requires split <= selected.len and fixed.len == selected.len and rates.len == selected.len
            total: f64 =
                slots: f64 = Planning::subtotal(values, selected[0:split], fixed[0:split], rates[0:split], length, true, compensated)
                arguments: f64 = Planning::subtotal(values, selected[split:selected.len], fixed[split:selected.len], rates[split:selected.len], length, false, compensated)
                own + slots + arguments
            raise PlanningError.InvalidCost if not (total - total == 0.0)
            total

        # Costs strictly increase along a frontier, errors strictly decrease.
        # Keep the first tree on ties and splice out a contiguous dominated run.
        def insert(target: i64, rule: i64, cost: f64, risk: f64, selected: view[i64], space: FrontierSpace, heads: mutable view[i64], costs: mutable view[f64], risks: mutable view[f64], links: mutable view[i64], rules: mutable view[i64], starts: mutable view[i64], children: mutable view[i64]) -> FrontierSpace error[PlanningError] can[Abort.Panic]:
            before, after =
                while cursor >= 0 and costs[cursor] <= cost |cursor: mutable i64 = heads[target], prior: mutable i64 = -1| -> (prior, cursor):
                    return space if risks[cursor] <= risk
                    break if costs[cursor] == cost
                    prior <- cursor
                    cursor <- links[cursor]
            node: i64 = space.nodes
            raise PlanningError.ResourceLimit if node.usize() >= costs.len or selected.len > children.len - space.edges.usize()
            links[node] <-
                while cursor >= 0 and risks[cursor] >= risk |cursor: mutable i64 = after| -> cursor:
                    cursor <- links[cursor]
            if before < 0:
                heads[target] <- node
            else:
                links[before] <- node
            costs[node] <- cost
            risks[node] <- risk
            rules[node] <- rule
            starts[node] <- space.edges
            for child in selected |children, edge: mutable i64 = space.edges| -> FrontierSpace{nodes: node + 1, edges: edge}:
                children[edge] <- child
                edge += 1

    public:
        # A negative rule -(vertex + 1) denotes a given. Unknown rates are
        # encoded by -1. The result contains the entire frontier at the goal
        # and its first affordable price for each length, or -1 if absent.
        def solve(given: view[u8], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], errors: view[f64], lengths: view[i64], fuel: i64, compensated: bool, goal: i64, limit: f64, roots: mutable view[i64], best: mutable view[f64], costs: mutable view[f64], risks: mutable view[f64], links: mutable view[i64], rules: mutable view[i64], starts: mutable view[i64], children: mutable view[i64]) -> FrontierSpace error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            ordered(outputs[0:0], given, outputs, splits, ends, inputs, prices, fixed, rates, errors, lengths, fuel, compensated, goal, limit, roots, best, costs, risks, links, rules, starts, children)

        @inline(always)
        def ordered(schedule: view[i64], given: view[u8], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], errors: view[f64], lengths: view[i64], fuel: i64, compensated: bool, goal: i64, limit: f64, roots: mutable view[i64], best: mutable view[f64], costs: mutable view[f64], risks: mutable view[f64], links: mutable view[i64], rules: mutable view[i64], starts: mutable view[i64], children: mutable view[i64]) -> FrontierSpace error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            try Planning::validate(given.len, outputs, splits, ends, inputs, prices, fixed, rates)
            try Precedence::validate(schedule, outputs.len)
            raise PlanningError.InvalidGraph if goal < 0 or goal.usize() >= given.len or errors.len != outputs.len
            raise PlanningError.InvalidWorkspace if fuel < 0 or roots.len != lengths.len or best.len != lengths.len
            raise PlanningError.InvalidWorkspace if costs.len != risks.len or costs.len != links.len or costs.len != rules.len or costs.len != starts.len
            raise PlanningError.InvalidCost if not (limit >= 0.0)
            for risk in errors:
                raise PlanningError.InvalidCost if risk != -1.0 and not (risk >= 0.0 and risk - risk == 0.0)
            for length in lengths:
                raise PlanningError.InvalidCost if length < 0
            previous: mutable darray[i64] = [-1 for _ in given]
            heads: mutable darray[i64] = [-1 for _ in given]
            selected: mutable darray[i64] = [-1 for _ in inputs]
            for length in lengths |roots, best, costs, risks, links, rules, starts, children, previous, heads, selected, query: mutable usize = 0, space: mutable FrontierSpace = FrontierSpace{nodes: 0, edges: 0}| -> space:
                for vertex in 0..<given.len |heads|:
                    heads[vertex] <- -1
                for depth in 0..<fuel |costs, risks, links, rules, starts, children, previous, heads, selected, space|:
                    for vertex in 0..<given.len |heads, previous, costs, risks, links, rules, starts, children, space|:
                        previous[vertex] <- heads[vertex]
                        heads[vertex] <- -1
                        if given[vertex] != 0:
                            space <- try insert(vertex.i64(), -1 - vertex.i64(), 0.0, 0.0, selected[0:0], space, heads[0:heads.count], costs, risks, links, rules, starts, children)
                    base: usize = Precedence::row_start(schedule, outputs.len, depth.usize())
                    for position in 0..<outputs.len |costs, risks, links, rules, starts, children, heads, selected, space, cursor: mutable usize = 0|:
                        rule: usize = position if schedule.len == 0 else schedule[base + position].usize()
                        first: usize = cursor if schedule.len == 0 else (ends[rule - 1].usize() if rule > 0 else 0)
                        stop: usize = ends[rule].usize()
                        cursor <- stop
                        continue if given[outputs[rule]] != 0 or errors[rule] < 0.0
                        continue if any vertex in inputs[first:stop] where previous[vertex] < 0
                        for port in first..<stop |selected|:
                            selected[port] <- previous[inputs[port]]
                        while more |more: mutable bool = true, costs, risks, links, rules, starts, children, heads, selected, space|:
                            space <-
                                cost, risk =
                                    split: usize = splits[rule].usize() - first
                                    (try objective(prices[rule], costs, selected[first:stop], fixed[first:stop], rates[first:stop], split, length.f64(), compensated), try objective(errors[rule], risks, selected[first:stop], fixed[first:stop], rates[first:stop], split, length.f64(), compensated))
                                try insert(outputs[rule], rule.i64(), cost, risk, selected[first:stop], space, heads[0:heads.count], costs, risks, links, rules, starts, children)
                            more <- advance(previous[0:previous.count], inputs[first:stop], links, selected[first:stop])
                roots[query] <- heads[goal]
                best[query] <-
                    choice: i64 =
                        while cursor >= 0 and risks[cursor] > limit |cursor: mutable i64 = heads[goal]| -> cursor:
                            cursor <- links[cursor]
                    costs[choice] if choice >= 0 else -1.0
                query += 1
