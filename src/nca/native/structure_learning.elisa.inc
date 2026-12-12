# A family is a child and its ordered parents. Structures refer to family
# IDs and share their sufficient statistics. Intervened values remain
# available as parents but contribute no likelihood or count for that child.
module StructureLearning:
    private:
        def parent_start(ends: view[i64], family: i64) -> i64 can[Abort.Panic]:
            0 if family == 0 else ends[family - 1]

        def layout(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], cells: i64) -> darray[i64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidGraph if ends.len != children.len
            offsets, used, consumed =
                for family, child in children.enumerate() |offsets: mutable darray[i64] = [], used: mutable i64 = 0, consumed: mutable i64 = 0| -> (offsets, used, consumed):
                    raise CausalError.InvalidGraph if child < 0 or child >= domains.len.i64()
                    used <- |offsets|
                        width: i64 =
                            finish: i64 = ends[family]
                            raise CausalError.InvalidGraph if finish < consumed or finish > parents.len.i64()
                            for parent in parents[consumed:finish] |width: mutable i64 = domains[child] + 1| -> width:
                                raise CausalError.InvalidGraph if parent < 0 or parent >= domains.len.i64() or parent == child
                                raise CausalError.ResourceLimit if width > (cells - used) / domains[parent]
                                width *= domains[parent]
                        raise CausalError.InvalidGraph if width > cells - used
                        offsets.push(used)
                        used + width
                    consumed <- ends[family]
            if consumed != parents.len.i64() or used != cells:
                raise CausalError.InvalidGraph
            else:
                offsets

        def decoded(value: i64) -> i64:
            -1 - value if value < 0 else value

        def context(family: i64, domains: view[i64], ends: view[i64], parents: view[i64], row: view[i64]) -> i64 can[Abort.Panic]:
            for parent in parents[parent_start(ends, family):ends[family]] |index: mutable i64 = 0| -> index:
                index <- index * domains[parent] + decoded(row[parent])

        def observe_family(family: i64, child: i64, domains: view[i64], ends: view[i64], parents: view[i64], offsets: view[i64], concentrations: view[f64], row: view[i64], counts: mutable view[i64]) -> f64 can[Abort.Panic]:
            if row[child] < 0:
                0.0
            else:
                observed, total =
                    cardinality: i64 = domains[child]
                    base: i64 = offsets[family] + (cardinality + 1) * context(family, domains, ends, parents, row)
                    (base + row[child], base + cardinality)
                counts[observed] += 1
                counts[total] += 1
                log((counts[observed] - 1).f64() + concentrations[2 * family]) - log((counts[total] - 1).f64() + concentrations[2 * family + 1])

        def top(weights: view[f64]) -> f64:
            for weight in weights |peak: mutable f64 = log(0.0)| -> peak:
                peak <- weight if weight > peak

        def advance(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], offsets: view[i64], concentrations: view[f64], members: view[i64], row: view[i64], counts: mutable view[i64], weights: mutable view[f64], scores: mutable view[f64]) -> void can[Abort.Panic]:
            for family, child in children.enumerate() |counts, scores|:
                scores[family] <- observe_family(family, child, domains, ends, parents, offsets, concentrations, row, counts)
            peak: f64 = |weights|
                for candidate in 0..<weights.len.i64() |weights, peak: mutable f64 = log(0.0)| -> peak:
                    weights[candidate] <-
                        start: i64 = candidate * domains.len.i64()
                        for family in members[start:start + domains.len.i64()] |score: mutable f64 = weights[candidate]| -> score:
                            score += scores[family]
                    peak <- weights[candidate] if weights[candidate] > peak
            for candidate in 0..<weights.len.i64() |weights|:
                weights[candidate] -= peak

    public:
        # A row contains a value code for each variable. A negative code
        # -1-value marks a setting. Cells for a family are grouped by
        # parent context, with one extra total cell per context.
        def observe(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], members: view[i64], rows: view[i64], sample_size: f64, counts: mutable view[i64], weights: mutable view[f64]) -> void error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raise CausalError.InvalidCost if not (sample_size > 0.0 and sample_size - sample_size == 0.0)
            width: i64 = domains.len.i64()
            raise CausalError.InvalidGraph if width <= 0 or weights.len == 0 or rows.len.i64() % width != 0 or members.len.i64() % width != 0 or members.len.i64() / width != weights.len.i64()
            raise CausalError.InvalidGraph if any size in domains where size < 1 or size == 9223372036854775807
            raise CausalError.InvalidCost if any weight in weights where not (weight - weight == 0.0 or weight == log(0.0))
            raise CausalError.InvalidCost if not (any weight in weights where weight - weight == 0.0)
            offsets: darray[i64] = try layout(domains, children, ends, parents, counts.len.i64())
            alpha: darray[f64] =
                for family, child in children.enumerate() |alpha: mutable darray[f64] = []| -> alpha:
                    mass, concentration =
                        mass: f64 =
                            contexts: i64 =
                                finish: i64 = counts.len.i64() if family + 1 == children.len.i64() else offsets[family + 1]
                                (finish - offsets[family]) / (domains[child] + 1)
                            sample_size / contexts.f64()
                        (mass, mass / domains[child].f64())
                    raise CausalError.InvalidCost if concentration <= 0.0
                    alpha.push(concentration)
                    alpha.push(mass)
            for slot, family in members.enumerate():
                raise CausalError.InvalidGraph if family < 0 or family >= children.len.i64() or children[family] != slot % width
            for index, value in rows.enumerate():
                raise CausalError.InvalidGraph if decoded(value) >= domains[index % width]
            batches: i64 = rows.len.i64() / width
            raise CausalError.ResourceLimit if any count in counts where count < 0 or count > 9223372036854775807 - batches
            for batch in 0..<batches |counts, weights, scores: mutable darray[f64] = [0.0 for _ in children]|:
                advance(domains, children, ends, parents, offsets[0:offsets.count], alpha[0:alpha.count], members, rows[batch * width:(batch + 1) * width], counts, weights, scores[0:scores.count])

        def posterior(weights: view[f64]) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            raw: darray[f64] =
                peak: f64 = top(weights)
                raise CausalError.InvalidCost if peak - peak != 0.0
                [exp(weight - peak) for weight in weights]
            total: f64 =
                for weight in raw |total: mutable f64 = 0.0| -> total:
                    total += weight
            [weight / total for weight in raw]

        def learn(domains: view[i64], children: view[i64], ends: view[i64], parents: view[i64], members: view[i64], rows: view[i64], sample_size: f64, counts: mutable view[i64], weights: mutable view[f64]) -> darray[f64] error[CausalError] can[Memory.Allocate, Abort.Panic]:
            try observe(domains, children, ends, parents, members, rows, sample_size, counts, weights)
            posterior(weights)
