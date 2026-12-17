include "./assignments.elisa.inc"

# Extra storage for constrained variants of the root context.
struct Expansion:
    vertices: i64
    rules: i64
    ports: i64

module Requirements:
    private:
        def variants(options: i64, count: i64, limit: i64) -> i64 error[PlanningError] can[Abort.Panic]:
            requires options > 0 and count > 0 and limit >= 0
            return 0 if options == 1
            raise PlanningError.ResourceLimit if options - 1 > limit
            for _ in 0..<count |total: mutable i64 = 0| -> total:
                raise PlanningError.ResourceLimit if total > (limit - (options - 1)) / options
                total <- total * options + (options - 1)

        def constrained(vertex: i64, mask: i64, types: i64, base: i64) -> i64:
            vertex if mask == 0 else base + (mask - 1) * types + vertex

        # Original argument vertices are below types. The first obligation
        # moves a vertex into the suffix, later bits add whole type blocks.
        handler static Constrain(powers: view[i64], arguments: mutable view[i64], types: i64, base: i64) for Assignments::Placement:
            def place(index: usize, argument: i64) -> void:
                arguments[argument] <-
                    vertex: i64 = arguments[argument]
                    if vertex < types:
                        constrained(vertex, powers[index], types, base)
                    else:
                        vertex + powers[index] * types

    public:
        # Each required input either stays out of the subset or goes to
        # exactly one argument. Remove the unconstrained variant already present.
        def size(types: i64, count: i64, outputs: view[i64], splits: view[i64], ends: view[i64], limit: i64) -> Expansion error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidGraph if types <= 0 or count <= 0 or outputs.len != splits.len or outputs.len != ends.len
            raise PlanningError.ResourceLimit if limit < 0
            for index in 0..<outputs.len |start: mutable i64 = 0|:
                raise PlanningError.InvalidGraph if outputs[index] < 0 or splits[index] < start or ends[index] < splits[index]
                start <- ends[index]
            if count > 1 and not (any index in 0..<outputs.len where outputs[index] < types and ends[index] - splits[index] > 1):
                raise PlanningError.ResourceLimit if types > limit
                return Expansion{vertices: types, rules: 0, ports: 0}
            vertices: i64 =
                subsets: i64 = try variants(2, count, limit)
                raise PlanningError.ResourceLimit if types > limit / subsets
                types * subsets
            for rule in 0..<outputs.len |remaining: mutable i64 = limit - vertices, rules: mutable i64 = 0, ports: mutable i64 = 0, first: mutable i64 = 0| -> Expansion{vertices: vertices, rules: rules, ports: ports}:
                if outputs[rule] < types:
                    copies: i64 =
                        arity: i64 = ends[rule] - splits[rule]
                        raise PlanningError.ResourceLimit if arity < 0 or arity == 9223372036854775807
                        try variants(arity + 1, count, limit)
                    raise PlanningError.ResourceLimit if copies > remaining / 40
                    remaining <- remaining - 40 * copies
                    rules += copies
                    if copies > 0:
                        width: i64 = ends[rule] - first
                        raise PlanningError.ResourceLimit if width > remaining / 24 / copies
                        ports += width * copies
                        remaining <- remaining - 24 * copies * width
                first <- ends[rule]

        # The prefix is the original graph. The caller supplies disjoint,
        # exactly sized suffixes. Only ordinary arguments inherit obligations.
        def expand(types: i64, required: view[i64], base: Expansion, given: mutable view[u8], outputs: mutable view[i64], splits: mutable view[i64], ends: mutable view[i64], inputs: mutable view[i64], prices: mutable view[f64], fixed: mutable view[f64], rates: mutable view[f64], origins: mutable view[i64]) -> i64 error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            raise PlanningError.InvalidGraph if types <= 0 or base.vertices < types or base.rules < 0 or base.ports < 0
            raise PlanningError.InvalidWorkspace if base.vertices.usize() > given.len or base.rules.usize() > outputs.len or base.ports.usize() > inputs.len
            raise PlanningError.InvalidWorkspace if outputs.len != splits.len or outputs.len != ends.len or outputs.len != prices.len or inputs.len != fixed.len or inputs.len != rates.len
            for vertex in required:
                raise PlanningError.InvalidGraph if vertex < 0 or vertex >= types or given[vertex] == 0
            for index in 0..<base.rules:
                raise PlanningError.InvalidGraph if outputs[index] >= base.vertices or ends[index] > base.ports
            raise PlanningError.InvalidGraph if base.ports != (ends[base.rules - 1] if base.rules > 0 else 0)
            for vertex in inputs[0:base.ports]:
                raise PlanningError.InvalidGraph if vertex < 0 or vertex >= base.vertices
            extra: Expansion = try size(types, required.len.i64(), outputs[0:base.rules], splits[0:base.rules], ends[0:base.rules], 9223372036854775807)
            raise PlanningError.InvalidWorkspace if given.len.i64() - base.vertices != extra.vertices or outputs.len.i64() - base.rules != extra.rules or inputs.len.i64() - base.ports != extra.ports or origins.len.i64() != extra.rules
            for rule in 0..<base.rules:
                if outputs[rule] < types:
                    for vertex in inputs[splits[rule]:ends[rule]]:
                        raise PlanningError.InvalidGraph if vertex >= types
            for index in base.vertices..<given.len.i64() |given|:
                given[index] <- 0
            # Multiple obligations cannot be discharged without a branching rule.
            return base.vertices if required.len > 1 and extra.vertices == types
            for vertex in required |given, bit: mutable i64 = 1|:
                given[constrained(vertex, bit, types, base.vertices)] <- 1
                bit <- bit * 2
            active: mutable darray[i64] = [0 for _ in required]
            for rule in 0..<base.rules |active, outputs, splits, ends, inputs, prices, fixed, rates, origins, next: mutable i64 = base.rules, port: mutable i64 = base.ports| -> given.len.i64() - types:
                continue if outputs[rule] >= types or ends[rule] == splits[rule]
                start: i64 = ends[rule - 1] if rule > 0 else 0
                arity: i64 = ends[rule] - splits[rule]
                for subset in 1..<(extra.vertices / types + 1) |active, outputs, splits, ends, inputs, prices, fixed, rates, origins, next, port|:
                    count: usize =
                        while rest > 0 |active, rest: mutable i64 = subset, bit: mutable i64 = 1, used: mutable usize = 0| -> used:
                            if rest % 2 == 1:
                                active[used] <- bit
                                used += 1
                            rest <- rest / 2
                            bit <- bit * 2
                    codes: darray[i64] = try Assignments::order(arity, count.i64(), extra.rules) else raise PlanningError.InvalidGraph
                    raise PlanningError.InvalidGraph if codes.count == 0
                    for code in codes |outputs, splits, ends, inputs, prices, fixed, rates, origins, next, port|:
                        origins[next - base.rules] <- rule
                        outputs[next] <- constrained(outputs[rule], subset, types, base.vertices)
                        prices[next] <- prices[rule]
                        splits[next] <- port + (splits[rule] - start)
                        for source in start..<ends[rule] |inputs, fixed, rates, port|:
                            inputs[port] <- inputs[source]
                            fixed[port] <- fixed[source]
                            rates[port] <- rates[source]
                            port += 1
                        can Assignments::Placement as Assignments::Destination:
                            can Assignments::Placement with Constrain(active[0:count], inputs[splits[next]:port], types, base.vertices):
                                _ = try Assignments::decode(arity, code, count) else raise PlanningError.InvalidGraph
                        ends[next] <- port
                        next += 1
