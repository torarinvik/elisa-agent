extern log(x: f64) -> f64
extern nextafter(x: f64, y: f64) -> f64

# A route is a dependency-ordered table. Each row adds its own charge,
# ordinary arguments and weighted slot fillings, in that order. A map
# has one ordinary source and one body with multiplicity equal to length.
module RouteRisk:
    private:
        # Nonnegative sources are earlier rows (the internals of exports).
        # -1 is structural, -2 is unknown, and -3-i names evidence column i.
        def validate(width: i64, sources: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], fixed: view[f64], rates: view[f64], roots: view[i64]) -> void error[PlanningError] can[Abort.Panic]:
            ensure inputs.len == fixed.len and inputs.len == rates.len
            raise PlanningError.InvalidGraph if:
                width < 0 or sources.len != splits.len or sources.len != ends.len
                inputs.len != fixed.len or inputs.len != rates.len
            for root in roots:
                raise PlanningError.InvalidGraph if root < 0 or root.usize() >= sources.len
            consumed: i64 =
                for row, source in sources.enumerate() |start: mutable i64 = 0| -> start:
                    raise PlanningError.InvalidGraph if:
                        source >= row or (source <= -3 and -3 - source >= width)
                        splits[row] < start or ends[row] < splits[row] or ends[row].usize() > inputs.len
                    for child in inputs[start:ends[row]]:
                        raise PlanningError.InvalidGraph if child < 0 or child >= row
                    for port in start..<splits[row]:
                        raise PlanningError.InvalidCost if not (fixed[port] >= 0.0 and rates[port] >= 0.0 and fixed[port] - fixed[port] == 0.0 and rates[port] - rates[port] == 0.0)
                    start <- ends[row]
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

        def own(source: i64, bounds: view[f64], basis: i64, values: view[f64]) -> f64 can[Abort.Panic]:
            return values[source] if source >= 0
            return 0.0 if source == -1
            return -1.0 if source == -2
            column: i64 = -3 - source
            if basis < 0:
                bounds[column]
            else:
                1.0 if column == basis else 0.0

        def fill(sources: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], fixed: view[f64], rates: view[f64], length: i64, bounds: view[f64], basis: i64, compensated: bool, values: mutable view[f64]) -> void error[PlanningError] can[Abort.Panic]:
            requires inputs.len == fixed.len and inputs.len == rates.len
            requires sources.len == values.len and length >= 0
            for row, source in sources.enumerate() |values, start: mutable i64 = 0|:
                values[row] <-
                    unit: f64 = own(source, bounds, basis, values[0:row])
                    arguments, slots =
                        split: i64 = splits[row]
                        stop: i64 = ends[row]
                        (subtotal(values[0:row], inputs[split:stop], fixed[split:stop], rates[split:stop], length.f64(), false, compensated), subtotal(values[0:row], inputs[start:split], fixed[start:split], rates[start:split], length.f64(), true, compensated))
                    if unit < 0.0 or arguments < 0.0 or slots < 0.0:
                        -1.0
                    else:
                        total: f64 = unit + arguments + slots
                        raise PlanningError.InvalidCost if not (total - total == 0.0)
                        total
                start <- ends[row]

    public:
        # A single evidence row broadcasts to all requests. Otherwise
        # provide a complete row per length. Outputs are request-major.
        def evaluate(width: i64, sources: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], fixed: view[f64], rates: view[f64], roots: view[i64], lengths: view[i64], bounds: view[f64], compensated: bool, result: mutable view[f64]) -> i64 error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            try validate(width, sources, splits, ends, inputs, fixed, rates, roots)
            if lengths.len == 0:
                raise PlanningError.InvalidWorkspace if result.len != 0 or (bounds.len != 0 and bounds.len != width.usize())
                return 0
            raise PlanningError.InvalidWorkspace if:
                result.len % lengths.len != 0 or result.len / lengths.len != roots.len
                bounds.len != width.usize() and (bounds.len % lengths.len != 0 or bounds.len / lengths.len != width.usize())
            raise PlanningError.InvalidCost if any length in lengths where length < 0
            for bound in bounds:
                raise PlanningError.InvalidCost if bound != -1.0 and not (bound >= 0.0 and bound - bound == 0.0)
            for query, length in lengths.enumerate() |values: mutable darray[f64] = [0.0 for _ in sources], result, written: mutable i64 = 0| -> written:
                _ =
                    first: i64 = 0 if bounds.len == width.usize() else query * width
                    assert(sources.len == values.count and length >= 0)
                    try fill(sources, splits, ends, inputs, fixed, rates, length, bounds[first:first + width], -1, compensated, values[0:values.count])
                for root in roots |result, written|:
                    result[written] <- values[root]
                    written += 1

        # Evaluate unit columns one at a time without allocating an identity
        # matrix. This preserves the summation order of the route charge.
        def counts(width: i64, sources: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], fixed: view[f64], rates: view[f64], roots: view[i64], length: i64, compensated: bool, result: mutable view[f64]) -> i64 error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            try validate(width, sources, splits, ends, inputs, fixed, rates, roots)
            raise PlanningError.InvalidWorkspace if roots.len != 1 or result.len != width.usize()
            raise PlanningError.InvalidCost if length < 0
            for column in 0..<width |values: mutable darray[f64] = [0.0 for _ in sources], result|:
                try fill(sources, splits, ends, inputs, fixed, rates, length, fixed[0:0], column, compensated, values[0:values.count])
                result[column] <- values[roots[0]]
            width

        # Replace nonnegative weights with lower bounds on their proportional
        # shares. Scaling by the maximum avoids overflow of the raw sum.
        # On error discard the scratch vector.
        def allocate(beta: f64, weights: mutable view[f64]) -> void error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidCost if not (beta > 0.0 and beta < 1.0)
            largest, active =
                for weight in weights |maximum: mutable f64 = 0.0, count: mutable i64 = 0| -> (maximum, count):
                    raise PlanningError.InvalidCost if not (weight >= 0.0 and weight - weight == 0.0)
                    maximum <- weight if weight > maximum else maximum
                    count += 1 if weight > 0.0 else 0
            return if active == 0
            denominator: f64 =
                for weight in weights |total: mutable f64 = 0.0| -> total:
                    if weight > 0.0:
                        upper: f64 = 1.0 if weight == largest else nextafter(weight / largest, 2.0)
                        total <- nextafter(total + upper, -log(0.0))
            for column, weight in weights.enumerate() |weights|:
                if weight > 0.0:
                    weights[column] <-
                        if active == 1:
                            beta
                        else:
                            level: f64 =
                                lower: f64 = 1.0 if weight == largest else nextafter(weight / largest, 0.0)
                                nextafter(nextafter(lower / denominator, 0.0) * beta, 0.0)
                            raise PlanningError.InvalidCost if level <= 0.0
                            level
