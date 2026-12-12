# A vertex is a goal in one input context. A production has a base price,
# callable dependencies (affine multiplicity), then ordinary arguments.
# The previous depth is immutable throughout a relaxation.
error PlanningError:
    InvalidGraph
    InvalidWorkspace
    InvalidCost
    ResourceLimit

module Planning:
    public:
        def validate(count: usize, outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64]) -> void error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidGraph if count == 0 or outputs.len != splits.len or outputs.len != ends.len or outputs.len != prices.len
            raise PlanningError.InvalidGraph if inputs.len != fixed.len or inputs.len != rates.len
            for vertex in inputs:
                raise PlanningError.InvalidGraph if vertex < 0 or vertex.usize() >= count
            consumed: i64 =
                for rule in 0..<outputs.len |start: mutable i64 = 0| -> start:
                    raise PlanningError.InvalidGraph if outputs[rule] < 0 or outputs[rule].usize() >= count
                    raise PlanningError.InvalidGraph if splits[rule] < start or ends[rule] < splits[rule] or ends[rule].usize() > inputs.len
                    raise PlanningError.InvalidCost if not (prices[rule] >= 0.0 and prices[rule] - prices[rule] == 0.0)
                    for port in start..<splits[rule]:
                        raise PlanningError.InvalidCost if not (fixed[port] >= 0.0 and rates[port] >= 0.0 and fixed[port] - fixed[port] == 0.0 and rates[port] - rates[port] == 0.0)
                    start <- ends[rule]
            raise PlanningError.InvalidGraph if consumed.usize() != inputs.len

        # Nonnegative Neumaier summation matches the independent float reference.
        # A missing dependency is infeasible even when its multiplier is zero.
        def subtotal(previous: view[f64], inputs: view[i64], fixed: view[f64], rates: view[f64], length: f64, weighted: bool, compensated: bool) -> f64 can[Abort.Panic]:
            requires inputs.len == fixed.len and inputs.len == rates.len
            total, correction =
                for vertex in inputs |index: mutable usize = 0, total: mutable f64 = 0.0, correction: mutable f64 = 0.0| -> (total, correction):
                    value: f64 =
                        cost: f64 = previous[vertex]
                        return -1.0 if cost < 0.0
                        (fixed[index] + rates[index] * length) * cost if weighted else cost
                    index += 1
                    prior: f64 = total
                    total <- prior + value
                    if compensated:
                        correction <-
                            if prior >= value:
                                correction + ((prior - total) + value)
                            else:
                                correction + ((value - total) + prior)
            total + correction if correction != 0.0 and correction - correction == 0.0 else total

    private:
        def layer(given: view[u8], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], length: f64, compensated: bool, previous: view[f64], current: mutable view[f64], choices: mutable view[i64]) -> void error[PlanningError] can[Abort.Panic]:
            requires previous.len == current.len and (choices.len == 0 or choices.len == current.len) and given.len == current.len
            for vertex in 0..<given.len |current, choices|:
                current[vertex] <- 0.0 if given[vertex] != 0 else -1.0
                if choices.len > 0:
                    choices[vertex] <- -1
            for rule in 0..<outputs.len |current, choices, start: mutable usize = 0|:
                stop: usize = ends[rule].usize()
                first: usize = start
                start <- stop
                target: i64 = outputs[rule]
                if given[target] == 0 and (current[target] < 0.0 or prices[rule] < current[target]):
                    split: usize = splits[rule].usize()
                    slots: f64 = subtotal(previous, inputs[first:split], fixed[first:split], rates[first:split], length, true, compensated)
                    raise PlanningError.InvalidCost if slots != slots
                    if slots >= 0.0:
                        args: f64 = subtotal(previous, inputs[split:stop], fixed[split:stop], rates[split:stop], length, false, compensated)
                        if args >= 0.0:
                            cost: f64 = prices[rule] + slots + args
                            raise PlanningError.InvalidCost if not (cost - cost == 0.0)
                            if current[target] < 0.0 or cost < current[target]:
                                current[target] <- cost
                                if choices.len > 0:
                                    choices[target] <- rule.i64()

    public:
        # Layout: one final row per query and one decision row per positive depth.
        # An empty choices buffer requests prices only at every depth.
        # -1 cost denotes unreachable. A reachable vertex with choice -1 is given.
        def solve(given: view[u8], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], lengths: view[i64], fuel: i64, compensated: bool, costs: mutable view[f64], choices: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            try validate(given.len, outputs, splits, ends, inputs, prices, fixed, rates)
            raise PlanningError.InvalidWorkspace if fuel < 0 or costs.len % given.len != 0 or costs.len / given.len != lengths.len
            raise PlanningError.InvalidWorkspace if choices.len % given.len != 0
            if lengths.len == 0:
                raise PlanningError.InvalidWorkspace if choices.len != 0
                return 0
            if choices.len > 0:
                raise PlanningError.InvalidWorkspace if choices.len % costs.len != 0 or choices.len / costs.len != fuel.usize()
            for length in lengths:
                raise PlanningError.InvalidCost if length < 0
            scratch: mutable darray[f64] = [0.0 for _ in given]
            for query in 0..<lengths.len |costs, choices, scratch|:
                base: usize = query * given.len
                for vertex in base..<(base + given.len) |costs|:
                    costs[vertex] <- -1.0
                for depth in 0..<fuel.usize() |costs, choices, scratch|:
                    decision_width: usize = given.len if choices.len > 0 else 0
                    offset: usize = (query * fuel.usize() + depth) * decision_width if decision_width > 0 else 0
                    if depth % 2 == 0:
                        try layer(given, outputs, splits, ends, inputs, prices, fixed, rates, lengths[query].f64(), compensated, costs[base:base + given.len], scratch[0:scratch.count], choices[offset:offset + decision_width])
                    else:
                        try layer(given, outputs, splits, ends, inputs, prices, fixed, rates, lengths[query].f64(), compensated, scratch[0:scratch.count], costs[base:base + given.len], choices[offset:offset + decision_width])
                if fuel % 2 == 1:
                    for vertex in 0..<given.len |costs|:
                        costs[base + vertex] <- scratch[vertex]
            lengths.len.i64()

include "./requirements.elisa.inc"
