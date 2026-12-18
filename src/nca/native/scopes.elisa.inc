# Each declaration is packed once, at the front of the output columns.
# Slot ports already name absolute vertices. Ordinary arguments are local
# to the calling scope. Sequence rows are (type, element, body scope).
# A destination-only sequence has no body scope (-1).
module Scopes:
    private:
        def validate(types: i64, scopes: i64, sequences: view[i64], sources: view[i64], limits: view[i64]) -> void error[PlanningError] can[Abort.Panic]:
            requires types > 0 and scopes > 0
            raise PlanningError.InvalidGraph if sequences.len % 3 != 0 or limits.len.i64() != scopes
            for row in 0..<sequences.len / 3:
                for column in 0..<3:
                    value: i64 = sequences[row * 3 + column]
                    raise PlanningError.InvalidGraph if value < (-1 if column == 2 else 0) or value >= (scopes if column == 2 else types)
            for source in sources:
                raise PlanningError.InvalidGraph if:
                    source < 0 or source.usize() >= sequences.len / 3
                    sequences[source * 3 + 2] < 0
            consumed: i64 =
                for limit in limits |start: mutable i64 = 0| -> start:
                    raise PlanningError.InvalidGraph if limit < start or limit.usize() > sources.len
                    start <- limit
            raise PlanningError.InvalidGraph if consumed.usize() != sources.len

    public:
        # Convert local type numbers to ordered absolute vertices in place.
        # Keep duplicates for position queries while marking each vertex once.
        # Discard both output buffers on error.
        def pack_givens(types: i64, limits: view[i64], members: mutable view[i64], given: mutable view[u8]) -> void error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidGraph if types <= 0 or limits.len == 0
            raise PlanningError.ResourceLimit if types > 9223372036854775807 / limits.len.i64()
            raise PlanningError.InvalidWorkspace if given.len.i64() != types * limits.len.i64()
            for place in 0..<given.len |given|:
                given[place] <- 0
            consumed =
                for scope, stop in limits.enumerate() |start: mutable i64 = 0, members, given| -> start:
                    raise PlanningError.InvalidGraph if stop < start or stop.usize() > members.len
                    for position in start..<stop |members, given|:
                        vertex =
                            local = members[position]
                            raise PlanningError.InvalidGraph if local < 0 or local >= types
                            scope.i64() * types + local
                        members[position] <- vertex
                        given[vertex] <- 1
                    start <- stop
            raise PlanningError.InvalidGraph if consumed.usize() != members.len

        def populate(types: i64, count: i64, sequences: view[i64], sources: view[i64], limits: view[i64], origins: mutable view[i64], outputs: mutable view[i64], splits: mutable view[i64], ends: mutable view[i64], inputs: mutable view[i64], prices: mutable view[f64], fixed: mutable view[f64], rates: mutable view[f64]) -> i64 error[PlanningError] can[Abort.Panic]:
            scopes: i64 = limits.len.i64()
            raise PlanningError.InvalidGraph if types <= 0 or scopes <= 0 or count < 0
            raise PlanningError.ResourceLimit if types > 9223372036854775807 / scopes
            try validate(types, scopes, sequences, sources, limits)
            raise PlanningError.InvalidWorkspace if:
                origins.len != outputs.len or outputs.len != splits.len or outputs.len != ends.len or outputs.len != prices.len
                inputs.len != fixed.len or inputs.len != rates.len or count > outputs.len.i64() / scopes
            _ =
                ports: i64 =
                    length: i64 = ends[count - 1] if count > 0 else 0
                    raise PlanningError.InvalidWorkspace if length < 0 or length > inputs.len.i64() / scopes
                    maps: i64 =
                        targets: i64 = sequences.len.i64() / 3
                        raise PlanningError.InvalidWorkspace if targets > 0 and sources.len.i64() > outputs.len.i64() / targets
                        targets * sources.len.i64()
                    raise PlanningError.InvalidWorkspace if outputs.len.i64() - count * scopes != maps
                    if maps > inputs.len.i64() / 2 or inputs.len.i64() - length * scopes != 2 * maps:
                        raise PlanningError.InvalidWorkspace
                    else:
                        length
                try Planning::validate((types * scopes).usize(), outputs[0:count], splits[0:count], ends[0:count], inputs[0:ports], prices[0:count], fixed[0:ports], rates[0:ports])
            for index in 0..<count:
                raise PlanningError.InvalidGraph if outputs[index] >= types
                for argument in inputs[splits[index]:ends[index]]:
                    raise PlanningError.InvalidGraph if argument >= types
            for scope in 0..<scopes |rule: mutable i64 = 0, port: mutable i64 = 0, origins, outputs, splits, ends, inputs, prices, fixed, rates| -> rule:
                first: i64 = limits[scope - 1] if scope > 0 else 0
                base: i64 = scope * types
                for index in 0..<count |start: mutable i64 = 0, rule, port, origins, outputs, splits, ends, inputs, prices, fixed, rates|:
                    origins[rule] <- index
                    outputs[rule] <- base + outputs[index]
                    prices[rule] <- prices[index]
                    splits[rule] <- port + (splits[index] - start)
                    for edge in start..<ends[index] |port, inputs, fixed, rates|:
                        inputs[port] <- inputs[edge] + (0 if edge < splits[index] else base)
                        fixed[port] <- fixed[edge]
                        rates[port] <- rates[edge]
                        port += 1
                    start <- ends[index]
                    ends[rule] <- port
                    rule += 1
                for target in 0..<sequences.len.i64() / 3 |rule, port, origins, outputs, splits, ends, inputs, prices, fixed, rates|:
                    for source in sources[first:limits[scope]] |rule, port, origins, outputs, splits, ends, inputs, prices, fixed, rates|:
                        # The body runs once per element. Its givens come
                        # from the source element's singleton scope.
                        origins[rule] <- -1 - sequences[source * 3 + 1]
                        outputs[rule] <- base + sequences[target * 3]
                        prices[rule] <- 0.0
                        splits[rule] <- port + 1
                        ends[rule] <- port + 2
                        inputs[port] <- types * sequences[source * 3 + 2] + sequences[target * 3 + 1]
                        inputs[port + 1] <- base + sequences[source * 3]
                        fixed[port] <- 0.0
                        rates[port] <- 1.0
                        fixed[port + 1] <- 0.0
                        rates[port + 1] <- 0.0
                        port += 2
                        rule += 1
