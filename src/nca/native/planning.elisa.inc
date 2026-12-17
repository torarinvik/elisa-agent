# A vertex is a goal in one input context. A production has a base price,
# callable dependencies (affine multiplicity), then ordinary arguments.
# The previous depth is immutable throughout a relaxation.
error PlanningError:
    InvalidGraph
    InvalidWorkspace
    InvalidCost
    ResourceLimit
    RequiresScope
    # The plan uses what its target cannot run.
    Unsupported
    DecisionLimit

# Each row replaces every optional input, preserving fixed givens.
effect ScopeQuery:
    def check(row: usize) -> void error[PlanningError]
    def evaluate(row: usize, given: view[u8]) -> void error[PlanningError]

effect ScopeEncoding:
    def stride(columns: usize) -> usize
    def unpack(masks: view[u8], first: usize, optional: view[i64], given: mutable view[u8]) -> void error[PlanningError]

permission ScopeInput:
    includes ScopeQuery
    includes ScopeEncoding

handler static ByteMask() for ScopeEncoding:
    def stride(columns: usize) -> usize:
        columns

    def unpack(masks: view[u8], first: usize, optional: view[i64], given: mutable view[u8]) -> void error[PlanningError]:
        for column, vertex in optional.enumerate() |given|:
            given[vertex] <-
                value: u8 = masks[first + column.usize()]
                raise PlanningError.InvalidGraph if value > 1
                value

# Rows begin at byte boundaries. Unused high bits must be zero.
handler static PackedMask() for ScopeEncoding:
    def stride(columns: usize) -> usize:
        columns / 8 + (0 if columns % 8 == 0 else 1)

    def unpack(masks: view[u8], first: usize, optional: view[i64], given: mutable view[u8]) -> void error[PlanningError]:
        if optional.len % 8 != 0:
            raise PlanningError.InvalidGraph if (masks[first + optional.len / 8] >> (optional.len % 8).u8()) != 0
        for column, vertex in optional.enumerate() |given|:
            given[vertex] <- (masks[first + column.usize() / 8] >> (column % 8).u8()) & 1

effect ScopeFrames:
    def receive(frame: usize, masks: mutable view[u8], lengths: mutable view[i64]) -> bool error[PlanningError]
    def publish(frame: usize, prices: view[f64]) -> bool error[PlanningError]

@inline(always)
def scope_stride(columns: usize, bytes: usize, rows: usize) -> usize error[PlanningError] can[ScopeEncoding]:
    stride: usize = ScopeEncoding.stride(columns)
    raise PlanningError.InvalidWorkspace if columns == 0 or stride == 0 or bytes % stride != 0 or bytes / stride != rows
    stride

def scope_givens(base: view[u8], optional: view[i64]) -> darray[u8] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
    given: mutable darray[u8] = [value for value in base]
    for vertex in optional |given|:
        raise PlanningError.InvalidGraph if vertex < 0 or vertex.usize() >= base.len or given[vertex] == 0
        given[vertex] <- 0
    given

@inline(always)
def evaluate_scopes(optional: view[i64], masks: view[u8], stride: usize, rows: usize, given: mutable view[u8]) -> void error[PlanningError] can[ScopeQuery, ScopeEncoding, Abort.Panic]:
    for row in 0..<rows |given|:
        try ScopeQuery.check(row)
        try ScopeEncoding.unpack(masks, row * stride, optional, given)
        try ScopeQuery.evaluate(row, given)

def visit_encoded_scopes(base: view[u8], optional: view[i64], masks: view[u8], rows: usize) -> i64 error[PlanningError] can[ScopeQuery, ScopeEncoding, Memory.Allocate, Abort.Panic]:
    _ =
        stride: usize = try scope_stride(optional.len, masks.len, rows)
        given: mutable darray[u8] = try scope_givens(base, optional)
        try evaluate_scopes(optional, masks, stride, rows, given[0:given.count])
    rows.i64()

@inline(always)
def visit_scopes(base: view[u8], optional: view[i64], masks: view[u8], rows: usize, bit_packed: bool = false) -> i64 error[PlanningError] can[ScopeQuery, ScopeInput, Memory.Allocate, Abort.Panic]:
    can ScopeEncoding as ScopeInput:
        if bit_packed:
            can ScopeEncoding with PackedMask():
                return try visit_encoded_scopes(base, optional, masks, rows)
        else:
            can ScopeEncoding with ByteMask():
                return try visit_encoded_scopes(base, optional, masks, rows)

module Planning:
    public:
        def validate(count: usize, outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64]) -> void error[PlanningError] can[Abort.Panic]:
            ensure inputs.len == fixed.len and inputs.len == rates.len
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
        effect Decisions:
            def record(depth: usize, vertex: usize, rule: i64) -> void

        handler static PricesOnly() for Decisions:
            def record(depth: usize, vertex: usize, rule: i64) -> void:
                pass

        handler static KeepChoices(rows: mutable view[i64], width: usize) for Decisions:
            def record(depth: usize, vertex: usize, rule: i64) -> void:
                rows[depth * width + vertex] <- rule

        @inline(always)
        def layer(schedule: view[i64], depth: usize, given: view[u8], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], length: f64, compensated: bool, previous: view[f64], current: mutable view[f64]) -> void error[PlanningError] can[Decisions, Abort.Panic]:
            requires inputs.len == fixed.len and inputs.len == rates.len
            requires previous.len == current.len and given.len == current.len
            for vertex in 0..<given.len |current|:
                current[vertex] <- 0.0 if given[vertex] != 0 else -1.0
            base: usize = Precedence::row_start(schedule, outputs.len, depth)
            for position in 0..<outputs.len |current, cursor: mutable usize = 0|:
                rule: usize = position if schedule.len == 0 else schedule[base + position].usize()
                first: usize = cursor if schedule.len == 0 else (ends[rule - 1].usize() if rule > 0 else 0)
                stop: usize = ends[rule].usize()
                cursor <- stop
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
                                Decisions.record(depth, target.usize(), rule.i64())

        @inline(always)
        def relax(schedule: view[i64], given: view[u8], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], length: f64, fuel: i64, compensated: bool, costs: mutable view[f64], scratch: mutable view[f64]) -> void error[PlanningError] can[Decisions, Abort.Panic]:
            requires inputs.len == fixed.len and inputs.len == rates.len
            requires given.len == costs.len and given.len == scratch.len and fuel >= 0
            for vertex in 0..<given.len |costs|:
                costs[vertex] <- -1.0
            for depth in 0..<fuel.usize() |costs, scratch|:
                if depth % 2 == 0:
                    try layer(schedule, depth, given, outputs, splits, ends, inputs, prices, fixed, rates, length, compensated, costs, scratch)
                else:
                    try layer(schedule, depth, given, outputs, splits, ends, inputs, prices, fixed, rates, length, compensated, scratch, costs)
            if fuel % 2 == 1:
                for vertex in 0..<given.len |costs|:
                    costs[vertex] <- scratch[vertex]

    public:
        permission SearchOutput:
            includes Decisions

        # Layout: one final row per query and one decision row per positive depth.
        # An empty choices buffer requests prices only at every depth.
        # -1 cost denotes unreachable. A reachable vertex with choice -1 is given.
        def solve(given: view[u8], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], lengths: view[i64], fuel: i64, compensated: bool, costs: mutable view[f64], choices: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            ordered(outputs[0:0], given, outputs, splits, ends, inputs, prices, fixed, rates, lengths, fuel, compensated, costs, choices)

        @inline(always)
        def ordered(schedule: view[i64], given: view[u8], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], lengths: view[i64], fuel: i64, compensated: bool, costs: mutable view[f64], choices: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            try validate(given.len, outputs, splits, ends, inputs, prices, fixed, rates)
            try Precedence::validate(schedule, outputs.len)
            raise PlanningError.InvalidWorkspace if fuel < 0 or costs.len % given.len != 0 or costs.len / given.len != lengths.len
            raise PlanningError.InvalidWorkspace if choices.len % given.len != 0
            if lengths.len == 0:
                raise PlanningError.InvalidWorkspace if choices.len != 0
                return 0
            if choices.len > 0:
                raise PlanningError.InvalidWorkspace if choices.len % costs.len != 0 or choices.len / costs.len != fuel.usize()
            for length in lengths:
                raise PlanningError.InvalidCost if length < 0
            # A rule is recorded only when it improves the current price.
            for index in 0..<choices.len |choices|:
                choices[index] <- -1
            scratch: mutable darray[f64] = [0.0 for _ in given]
            for query, length in lengths.enumerate() |costs, choices, scratch|:
                base: usize = query.usize() * given.len
                raise PlanningError.InvalidWorkspace if base > costs.len or given.len > costs.len - base
                can Decisions as SearchOutput:
                    if choices.len == 0:
                        can Decisions with PricesOnly():
                            try relax(schedule, given, outputs, splits, ends, inputs, prices, fixed, rates, length.f64(), fuel, compensated, costs[base:base + given.len], scratch[0:scratch.count])
                    else:
                        stride: usize = given.len * fuel.usize()
                        can Decisions with KeepChoices(choices[query.usize() * stride:(query.usize() + 1) * stride], given.len):
                            try relax(schedule, given, outputs, splits, ends, inputs, prices, fixed, rates, length.f64(), fuel, compensated, costs[base:base + given.len], scratch[0:scratch.count])
            lengths.len.i64()

    private:
        handler static ScopePrices(outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], lengths: view[i64], fuel: i64, compensated: bool, target: i64, costs: mutable view[f64], scratch: mutable view[f64], result: mutable view[f64]) for ScopeQuery:
            def check(row: usize) -> void error[PlanningError]:
                raise PlanningError.InvalidCost if lengths[row] < 0

            def evaluate(row: usize, given: view[u8]) -> void error[PlanningError]:
                raise PlanningError.InvalidWorkspace if inputs.len != fixed.len or inputs.len != rates.len
                raise PlanningError.InvalidWorkspace if given.len != costs.len or given.len != scratch.len or fuel < 0
                can Decisions as SearchOutput:
                    can Decisions with PricesOnly():
                        try relax(outputs[0:0], given, outputs, splits, ends, inputs, prices, fixed, rates, lengths[row].f64(), fuel, compensated, costs, scratch)
                result[row] <- costs[target]

    public:
        # Each row uses bytes or packed bits per input. Fixed givens in
        # other scopes are preserved. A failed batch has no valid prices.
        @inline(always)
        def scoped(base: view[u8], optional: view[i64], masks: view[u8], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], lengths: view[i64], fuel: i64, compensated: bool, target: i64, result: mutable view[f64], bit_packed: bool = false) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            try validate(base.len, outputs, splits, ends, inputs, prices, fixed, rates)
            raise PlanningError.InvalidGraph if target < 0 or target.usize() >= base.len
            raise PlanningError.InvalidWorkspace if fuel < 0 or result.len != lengths.len or optional.len == 0
            costs: mutable darray[f64] = [0.0 for _ in base]
            scratch: mutable darray[f64] = [0.0 for _ in base]
            can ScopeQuery as ScopeInput:
                can ScopeQuery with ScopePrices(outputs, splits, ends, inputs, prices, fixed, rates, lengths, fuel, compensated, target, costs[0:costs.count], scratch[0:scratch.count], result):
                    return try visit_scopes(base, optional, masks, result.len, bit_packed)

        # Receive and publish complete frames. The producer replaces every
        # mask and length. A false receive ends the stream without a price.
        # A false publish stops after that frame. Feedback can determine
        # the next input. Only fully priced frames reach the consumer.
        def price_frames(base: view[u8], optional: view[i64], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], fuel: i64, compensated: bool, target: i64, masks: mutable view[u8], lengths: mutable view[i64], result: mutable view[f64], limit: usize) -> usize error[PlanningError] can[ScopeFrames, ScopeEncoding, Memory.Allocate, Abort.Panic]:
            try validate(base.len, outputs, splits, ends, inputs, prices, fixed, rates)
            raise PlanningError.InvalidGraph if target < 0 or target.usize() >= base.len
            raise PlanningError.InvalidWorkspace if fuel < 0 or result.len != lengths.len or result.len == 0
            stride: usize = try scope_stride(optional.len, masks.len, result.len)
            given: mutable darray[u8] = try scope_givens(base, optional)
            costs: mutable darray[f64] = [0.0 for _ in base]
            scratch: mutable darray[f64] = [0.0 for _ in base]
            for frame in 0..<limit |masks, lengths, result, given, costs, scratch| -> limit:
                return frame if not (try ScopeFrames.receive(frame, masks, lengths))
                can ScopeQuery as ScopeInput:
                    can ScopeQuery with ScopePrices(outputs, splits, ends, inputs, prices, fixed, rates, lengths, fuel, compensated, target, costs[0:costs.count], scratch[0:scratch.count], result):
                        try evaluate_scopes(optional, masks, stride, result.len, given[0:given.count])
                return frame + 1 if not (try ScopeFrames.publish(frame, result))

include "./requirements.elisa.inc"
include "./precedence.elisa.inc"
