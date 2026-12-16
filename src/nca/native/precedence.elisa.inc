# An input pattern sees givens first and producers in declaration order.
# Producer eligibility depends only on derivability at the preceding
# depth. Required positions and unknown error rates affect pricing later.
module Precedence:
    private:
        def rank(given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], order: view[i64], prior: view[i64], absent: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            initial: mutable darray[i64] = [i.i64() if given[i] != 0 else absent for i in 0..<given.len]
            for position, rule in order.enumerate() |initial| -> initial:
                target: i64 = outputs[rule]
                start: i64 = ends[rule - 1] if rule > 0 else 0
                if initial[target] == absent and (all v in inputs[start:ends[rule]] where prior[v] != absent):
                    initial[target] <- given.len.i64() + position

        # Stable least-significant-key passes. Distinct instances of the
        # same declaration first differ at a port introducing a binding.
        def sorted_rules(groups: view[i64], ends: view[i64], inputs: view[i64], ranks: view[i64], absent: i64, arity: i64) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            while port >= 0 |port: mutable i64 = arity, order: mutable darray[i64] = [i.i64() for i in 0..<groups.len]| -> order:
                port <- port - 1
                order <-
                    permutation: darray[i64] =
                        keys: darray[i64] =
                            for rule in order |keys: mutable darray[i64] = []| -> keys:
                                key: i64 =
                                    if port < 0:
                                        groups[rule]
                                    else:
                                        start: i64 = ends[rule - 1] if rule > 0 else 0
                                        ranks[inputs[start + port]] if port < ends[rule] - start else absent
                                keys.push(key)
                        try StableBuckets::order(keys[0:keys.count], absent) else raise PlanningError.InvalidGraph
                    [order[i] for i in permutation]

        # The base graph determines eligibility, even when a rule has
        # many position assignments or none. Late producers cannot
        # enable earlier bindings in a previously installed prefix.
        def arrange(given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], declarations: view[i64], active: usize, variants: view[i64], projected: bool, schedule: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            requires active <= outputs.len
            raise PlanningError.InvalidGraph if outputs.len == 0 or ends.len != outputs.len or declarations.len != outputs.len
            raise PlanningError.InvalidGraph if ends[ends.len - 1] != inputs.len.i64()
            for vertex in inputs:
                raise PlanningError.InvalidGraph if vertex < 0 or vertex.usize() >= given.len
            arity, groups =
                for rule in 0..<outputs.len |start: mutable i64 = 0, largest: mutable i64 = 0, previous: mutable i64 = -1, group: mutable i64 = -1, groups: mutable darray[i64] = []| -> (largest, groups):
                    raise PlanningError.InvalidGraph if outputs[rule] < 0 or outputs[rule].usize() >= given.len or ends[rule] < start
                    largest <- ends[rule] - start if ends[rule] - start > largest
                    start <- ends[rule]
                    previous <- |group|
                        declaration: i64 = declarations[rule]
                        raise PlanningError.InvalidGraph if declaration < 0 or declaration < previous
                        group += 1 if declaration != previous
                        declaration
                    groups.push(group)
            width: usize = variants.len if projected else outputs.len + variants.len
            raise PlanningError.InvalidWorkspace if width == 0 or schedule.len % width != 0
            boundaries: darray[i64] =
                if projected:
                    raise PlanningError.InvalidGraph if (any origin in variants where origin < 0 or origin.usize() >= outputs.len)
                    []
                else:
                    for rule in 0..<(outputs.len + 1) |position: mutable usize = 0, boundaries: mutable darray[i64] = []| -> boundaries:
                        boundaries.push(outputs.len.i64() + position.i64())
                        break if rule == outputs.len and position == variants.len
                        raise PlanningError.InvalidGraph if rule == outputs.len
                        while position < variants.len and variants[position] == rule.i64() |position|:
                            position += 1
            absent: i64 = given.len.i64() + outputs.len.i64()
            for depth in 0..<(schedule.len / width) |schedule, prior: mutable darray[i64] = [absent for _ in given]| -> (schedule.len / width).i64():
                prior <- |schedule|
                    order: darray[i64] = try sorted_rules(groups[0:groups.count], ends, inputs, prior[0:prior.count], absent, arity)
                    if projected:
                        # Stable grouping preserves assignment order within
                        # each instance, including noncontiguous variants.
                        permutation: darray[i64] =
                            keys: darray[i64] =
                                inverse: darray[i64] =
                                    for position, rule in order.enumerate() |inverse: mutable darray[i64] = [0 for _ in outputs]| -> inverse:
                                        inverse[rule] <- position
                                [inverse[origin] for origin in variants]
                            try StableBuckets::order(keys[0:keys.count], outputs.len.i64() - 1) else raise PlanningError.InvalidGraph
                        for index, rule in permutation.enumerate() |schedule|:
                            schedule[depth * width + index.usize()] <- rule
                    else:
                        for rule in order |schedule, position: mutable usize = depth * width, suffix: mutable usize = depth * width + outputs.len|:
                            schedule[position] <- rule
                            position += 1
                            for variant in boundaries[rule]..<boundaries[rule + 1] |schedule, suffix|:
                                schedule[suffix] <- variant
                                suffix += 1
                    rank(given, outputs, ends, inputs, order[0:active], prior[0:prior.count], absent)

    public:
        # The suffix consists of position variants grouped by base rule.
        # Apply the same permutation to their runs, preserving share order.
        def build(given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], offsets: view[i64], records: view[i64], variants: view[i64], schedule: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            declarations: darray[i64] =
                for offset in offsets |values: mutable darray[i64] = []| -> values:
                    raise PlanningError.InvalidGraph if offset < 0 or offset.usize() >= records.len
                    values.push(records[offset])
            arrange(given, outputs, ends, inputs, declarations[0:declarations.count], outputs.len, variants, false, schedule)

        def restricted(given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], generations: view[i64], limit: i64, origins: view[i64], schedule: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            active: usize =
                for generation in generations |count: mutable usize = 0| -> count:
                    break if generation > limit
                    count += 1
            raise PlanningError.InvalidGraph if active > outputs.len
            arrange(given, outputs, ends, inputs, generations, active, origins, origins.len != 0, schedule)

        def validate(schedule: view[i64], width: usize) -> void error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            if schedule.len > 0:
                raise PlanningError.InvalidWorkspace if width == 0 or schedule.len % width != 0
                seen: mutable darray[i64] = [-1 for _ in 0..<width]
                for rule in schedule |seen, index: mutable usize = 0|:
                    raise PlanningError.InvalidGraph if rule < 0 or rule.usize() >= width or seen[rule] == (index / width).i64()
                    seen[rule] <- (index / width).i64()
                    index += 1

        def row_start(schedule: view[i64], width: usize, depth: usize) -> usize can[Abort.Panic]:
            if schedule.len == 0:
                0
            else:
                last: usize = schedule.len / width - 1
                (depth if depth < last else last) * width
