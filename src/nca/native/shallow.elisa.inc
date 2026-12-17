# Zero denotes an unreachable vertex. Rules consume strictly earlier
# depths, so a whole layer can share one table of first arrivals.
module Shallow:
    private:
        def validate(given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64) -> void error[PlanningError] can[Abort.Panic]:
            ensure fuel >= 0
            raise PlanningError.InvalidGraph if fuel < 0 or goal < 0 or goal.usize() >= given.len or outputs.len != ends.len
            for vertex in inputs:
                raise PlanningError.InvalidGraph if vertex < 0 or vertex.usize() >= given.len
            consumed: i64 =
                for rule, target in outputs.enumerate() |start: mutable i64 = 0| -> start:
                    raise PlanningError.InvalidGraph if target < 0 or target.usize() >= given.len or ends[rule] < start
                    start <- ends[rule]
            raise PlanningError.InvalidGraph if consumed.usize() != inputs.len

        @inline(always)
        def ready(ports: view[i64], arrivals: view[i64], depth: i64) -> bool can[Abort.Panic]:
            all vertex in ports where arrivals[vertex] > 0 and arrivals[vertex] < depth

        def search(generations: view[i64], limit: i64, given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, arrivals: mutable view[i64]) -> i64 can[Abort.Panic]:
            requires arrivals.len == given.len and fuel >= 0
            ensure result >= 0
            return 0 if fuel == 0
            for vertex, present in given.enumerate() |arrivals|:
                arrivals[vertex] <- 1 if present != 0 else 0
            return 1 if arrivals[goal] == 1
            for layer in 0..<fuel |arrivals|:
                changed: bool = |arrivals|
                    for rule, target in outputs.enumerate() |start: mutable i64 = 0, changed: mutable bool = false, arrivals| -> changed:
                        if arrivals[target] == 0 and (generations.len == 0 or generations[rule] <= limit) and ready(inputs[start:ends[rule]], arrivals, layer + 1):
                            arrivals[target] <- layer + 1
                            changed <- true
                        start <- ends[rule]
                return layer + 1 if arrivals[goal] != 0
                break if layer > 0 and not changed
            0

        # The least prefix for a rule includes its own declaration and
        # the prefixes of every child. Minus one means unavailable.
        def needed(generation: i64, ports: view[i64], previous: view[i64]) -> i64 can[Abort.Panic]:
            for vertex in ports |limit: mutable i64 = generation| -> limit:
                return -1 if previous[vertex] < 0
                limit <- previous[vertex] if previous[vertex] > limit

        def advance(generations: view[i64], outputs: view[i64], ends: view[i64], inputs: view[i64], previous: view[i64], current: mutable view[i64]) -> bool can[Abort.Panic]:
            requires previous.len == current.len and generations.len == outputs.len
            for vertex, value in previous.enumerate() |current|:
                current[vertex] <- value
            for rule, target in outputs.enumerate() |current, start: mutable i64 = 0, changed: mutable bool = false| -> changed:
                if current[target] < 0 or generations[rule] < current[target]:
                    limit: i64 = needed(generations[rule], inputs[start:ends[rule]], previous)
                    if limit >= 0 and (current[target] < 0 or limit < current[target]):
                        current[target] <- limit
                        changed <- true
                start <- ends[rule]

        def earliest(generations: view[i64], given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, left: mutable view[i64], right: mutable view[i64]) -> i64 can[Abort.Panic]:
            requires given.len == left.len and given.len == right.len
            requires generations.len == outputs.len
            return -1 if fuel == 0
            for vertex, present in given.enumerate() |left|:
                left[vertex] <- 0 if present != 0 else -1
            # Givens and nullary rules both first appear at depth one.
            for rule, target in outputs.enumerate() |left, start: mutable i64 = 0|:
                if start == ends[rule] and (left[target] < 0 or generations[rule] < left[target]):
                    left[target] <- generations[rule]
                start <- ends[rule]
            for layer in 1..<fuel |left, right|:
                if layer % 2 == 1:
                    if not advance(generations, outputs, ends, inputs, left, right):
                        return right[goal]
                else:
                    if not advance(generations, outputs, ends, inputs, right, left):
                        return left[goal]
            left[goal] if fuel % 2 == 1 else right[goal]

        def check_generations(generations: view[i64], outputs: view[i64]) -> void error[PlanningError] can[Abort.Panic]:
            ensure generations.len == outputs.len
            raise PlanningError.InvalidGraph if generations.len != outputs.len or (any value in generations where value < 0)

        def witness(generations: view[i64], limit: i64, schedule: view[i64], given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, cells: i64) -> darray[i64] error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            requires fuel >= 0
            raise PlanningError.InvalidWorkspace if cells < 0
            arrivals: mutable darray[i64] = [0 for _ in given]
            depth: i64 = search(generations, limit, given, outputs, ends, inputs, goal, fuel, arrivals[0:arrivals.count])
            if depth == 0:
                empty: darray[i64] = []
                return empty
            raise PlanningError.ResourceLimit if depth > cells / given.len.i64()
            reconstruct(generations, limit, schedule, given, outputs, ends, inputs, goal, depth, arrivals[0:arrivals.count])

        # Reconsider earlier rules at every remaining depth. A sibling
        # may give this child more depth than its earliest arrival.
        def reconstruct(generations: view[i64], limit: i64, schedule: view[i64], given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, depth: i64, arrivals: view[i64]) -> darray[i64] error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            requires depth > 0 and given.len == arrivals.len
            choices: darray[i64] =
                for layer in 0..<depth |choices: mutable darray[i64] = []| -> choices:
                    for _ in given |choices|:
                        choices.push(-1)
                    base: usize = Precedence::row_start(schedule, outputs.len, layer.usize())
                    for position, output in outputs.enumerate() |choices|:
                        rule: i64 = position if schedule.len == 0 else schedule[base + position.usize()]
                        continue if generations.len > 0 and generations[rule] > limit
                        vertex: i64 = output if schedule.len == 0 else outputs[rule]
                        index: i64 = layer * given.len.i64() + vertex
                        if given[vertex] == 0 and choices[index] < 0:
                            start: i64 = ends[rule - 1] if rule > 0 else 0
                            if ready(inputs[start:ends[rule]], arrivals, layer + 1):
                                choices[index] <- rule
            Witness::extract(given, outputs, ends, inputs, choices[0:choices.count], inputs[0:0], inputs[0:0], inputs[0:0], 0, (depth - 1) * given.len.i64() + goal, goal)

        def first_prefix(generations: view[i64], given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64) -> i64 can[Abort.Panic, Memory.Allocate]:
            requires generations.len == outputs.len
            left: mutable darray[i64] = [0 for _ in given]
            right: mutable darray[i64] = [0 for _ in given]
            earliest(generations, given, outputs, ends, inputs, goal, fuel, left[0:left.count], right[0:right.count])

    public:
        # Map source candidates enter the catalog when first supplied
        # or declared, even if that declaration itself cannot fire.
        def generations(given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], registrations: view[i64], origins: view[i64], records: view[i64], variants: view[i64], result: mutable view[i64]) -> void error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            try validate(given, outputs, ends, inputs, 0, 0)
            raise PlanningError.InvalidWorkspace if origins.len + variants.len != outputs.len or result.len != outputs.len
            declarations: darray[i64] =
                for origin in origins |values: mutable darray[i64] = []| -> values:
                    if records.len == 0 and origin < 0:
                        values.push(-1)
                    else:
                        index: i64 =
                            if records.len == 0:
                                origin
                            else:
                                raise PlanningError.InvalidGraph if origin < 0 or origin.usize() >= records.len
                                records[origin]
                        raise PlanningError.InvalidGraph if index < 0 or index.usize() >= registrations.len or registrations[index] <= 0
                        values.push(registrations[index])
            _ = |result|
                first: darray[i64] =
                    for rule, generation in declarations.enumerate() |first: mutable darray[i64] = [0 if value != 0 else -1 for value in given]| -> first:
                        if generation >= 0:
                            target: i64 = outputs[rule]
                            first[target] <- generation if first[target] < 0 or generation < first[target]
                for rule, generation in declarations.enumerate() |result|:
                    result[rule] <-
                        if generation >= 0:
                            generation
                        else:
                            raise PlanningError.InvalidGraph if ends[rule] - (ends[rule - 1] if rule > 0 else 0) != 2
                            source: i64 = inputs[ends[rule] - 1]
                            raise PlanningError.InvalidGraph if first[source] < 0
                            first[source]
            for index, rule in variants.enumerate() |result|:
                raise PlanningError.InvalidGraph if rule < 0 or rule.usize() >= declarations.count
                result[declarations.count + index.usize()] <- result[rule]

        def plan(schedule: view[i64], given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, cells: i64) -> darray[i64] error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            try validate(given, outputs, ends, inputs, goal, fuel)
            try Precedence::validate(schedule, outputs.len)
            witness(outputs[0:0], 0, schedule, given, outputs, ends, inputs, goal, fuel, cells)

        def stable(generations: view[i64], given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, cells: i64, prefix: mutable view[i64]) -> darray[i64] error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            try validate(given, outputs, ends, inputs, goal, fuel)
            try check_generations(generations, outputs)
            raise PlanningError.InvalidWorkspace if prefix.len != 1 or cells < 0
            prefix[0] <- first_prefix(generations, given, outputs, ends, inputs, goal, fuel)
            if prefix[0] < 0:
                empty: darray[i64] = []
                return empty
            witness(generations, prefix[0], outputs[0:0], given, outputs, ends, inputs, goal, fuel, cells)

        def ordered_witness(base: view[u8], producers: view[i64], boundaries: view[i64], ports: view[i64], installed: view[i64], origins: view[i64], generations: view[i64], given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, cells: i64, capacity: i64, stable_order: bool, prefix: mutable view[i64]) -> darray[i64] error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            try validate(given, outputs, ends, inputs, goal, fuel)
            try check_generations(generations, outputs)
            raise PlanningError.InvalidWorkspace if capacity < 0 or cells < 0 or prefix.len != 1
            raise PlanningError.InvalidGraph if installed.len != producers.len or producers.len == 0 or base.len == 0
            if origins.len == 0:
                raise PlanningError.InvalidGraph if outputs.len != producers.len
                for rule, generation in generations.enumerate():
                    raise PlanningError.InvalidGraph if generation != installed[rule]
            else:
                raise PlanningError.InvalidGraph if origins.len != outputs.len
                for rule, origin in origins.enumerate():
                    raise PlanningError.InvalidGraph if origin < 0 or origin.usize() >= installed.len or generations[rule] != installed[origin]
            limit: i64 =
                if stable_order:
                    first_prefix(generations, given, outputs, ends, inputs, goal, fuel)
                else:
                    installed[installed.len - 1]
            prefix[0] <- limit if stable_order else -1
            if limit < 0:
                empty: darray[i64] = []
                return empty
            # Eligibility ignores tie order. Discover the actual depth
            # before building any prefix-dependent permutations.
            arrivals: mutable darray[i64] = [0 for _ in given]
            depth: i64 = search(generations, limit, given, outputs, ends, inputs, goal, fuel, arrivals[0:arrivals.count])
            if depth == 0:
                empty: darray[i64] = []
                return empty
            raise PlanningError.ResourceLimit if depth > cells / given.len.i64()
            schedule: mutable darray[i64] =
                rows: i64 =
                    # A declaration with multiple outputs can transmit a
                    # new ordering even after reachability stabilizes.
                    dynamic: bool = any i in 1..<installed.len where installed[i] == installed[i - 1] and producers[i] != producers[i - 1]
                    depth if dynamic or depth < base.len.i64() + 2 else base.len.i64() + 2
                raise PlanningError.ResourceLimit if rows > capacity / outputs.len.i64()
                [0 for _ in 0..<(rows * outputs.len.i64())]
            _ = try Precedence::restricted(base, producers, boundaries, ports, installed, limit, origins, schedule[0:schedule.count])
            reconstruct(generations, limit, schedule[0:schedule.count], given, outputs, ends, inputs, goal, depth, arrivals[0:arrivals.count])

    private:
        handler static ScopeDepths(outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, arrivals: mutable view[i64], result: mutable view[i64]) for ScopeQuery:
            def check(row: usize) -> void error[PlanningError]:
                pass

            def evaluate(row: usize, given: view[u8]) -> void error[PlanningError]:
                raise PlanningError.InvalidWorkspace if arrivals.len != given.len or fuel < 0
                result[row] <- search(outputs[0:0], 0, given, outputs, ends, inputs, goal, fuel, arrivals)

        handler static ScopePrefixes(generations: view[i64], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, arrivals: mutable view[i64], scratch: mutable view[i64], result: mutable view[i64]) for ScopeQuery:
            def check(row: usize) -> void error[PlanningError]:
                pass

            def evaluate(row: usize, given: view[u8]) -> void error[PlanningError]:
                raise PlanningError.InvalidWorkspace if arrivals.len != given.len or scratch.len != given.len or generations.len != outputs.len
                result[row] <- earliest(generations, given, outputs, ends, inputs, goal, fuel, arrivals, scratch)

    public:
        def masked(stable: bool, generations: view[i64], base: view[u8], optional: view[i64], masks: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, result: mutable view[i64]) -> i64 error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            try validate(base, outputs, ends, inputs, goal, fuel)
            arrivals: mutable darray[i64] = [0 for _ in base]
            can ScopeQuery as ScopeInput:
                if stable:
                    try check_generations(generations, outputs)
                    scratch: mutable darray[i64] = [0 for _ in base]
                    can ScopeQuery with ScopePrefixes(generations, outputs, ends, inputs, goal, fuel, arrivals[0:arrivals.count], scratch[0:scratch.count], result):
                        return try visit_scopes(base, optional, masks, result.len)
                else:
                    can ScopeQuery with ScopeDepths(outputs, ends, inputs, goal, fuel, arrivals[0:arrivals.count], result):
                        return try visit_scopes(base, optional, masks, result.len)

        def depths(base: view[u8], optional: view[i64], masks: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, result: mutable view[i64]) -> i64 error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            masked(false, outputs[0:0], base, optional, masks, outputs, ends, inputs, goal, fuel, result)

        # Four columns per installed graph: cumulative vertices, rules,
        # ports and depth limit (-1 for unrestricted). Indices stay local
        # to the graph. Requests are graph, target, fuel and stable flag.
        # Result starts with one exclusive end per query. Each segment
        # holds graph index and prefix (-1 for plain search or failure), then a witness.
        def batch(layout: view[i64], allowed: view[u8], given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], generations: view[i64], requests: view[i64], override_depth: i64, cells: i64, result: mutable view[i64]) -> i64 error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            ordered_batch(layout[0:0], given[0:0], outputs[0:0], ends[0:0], inputs[0:0], generations[0:0], inputs[0:0], layout, allowed, given, outputs, ends, inputs, generations, requests, override_depth, cells, result)

        # Optional rows of cumulative base vertices, rules, ports,
        # projection entries and the schedule capacity (-1 for fixed order).
        def ordered_batch(orders: view[i64], base: view[u8], producers: view[i64], boundaries: view[i64], dependencies: view[i64], installed: view[i64], origins: view[i64], layout: view[i64], allowed: view[u8], given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], generations: view[i64], requests: view[i64], override_depth: i64, cells: i64, result: mutable view[i64]) -> i64 error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            if orders.len != 0:
                raise PlanningError.InvalidGraph if orders.len % 5 != 0 or orders.len / 5 != layout.len / 4
                raise PlanningError.InvalidGraph if boundaries.len != producers.len or installed.len != producers.len
                for row in 0..<orders.len / 5:
                    start: usize = row * 5
                    raise PlanningError.InvalidGraph if orders[start + 4] < -1
                    for column in 0..<4:
                        index: usize = start + column
                        raise PlanningError.InvalidGraph if orders[index] < (orders[index - 5] if row > 0 else 0)
                raise PlanningError.InvalidGraph if orders[orders.len - 5].usize() != base.len or orders[orders.len - 4].usize() != producers.len
                raise PlanningError.InvalidGraph if orders[orders.len - 3].usize() != dependencies.len or orders[orders.len - 2].usize() != origins.len
            raise PlanningError.InvalidGraph if allowed.len != given.len or override_depth < -1
            raise PlanningError.InvalidGraph if layout.len % 4 != 0 or requests.len % 4 != 0
            raise PlanningError.InvalidGraph if outputs.len != ends.len or outputs.len != generations.len
            raise PlanningError.InvalidWorkspace if cells < 0
            raise PlanningError.ResourceLimit if result.len / 3 < requests.len / 4
            for graph in 0..<layout.len / 4 |vertices: mutable i64 = 0, rules: mutable i64 = 0, ports: mutable i64 = 0|:
                start: usize = graph * 4
                raise PlanningError.InvalidGraph if layout[start] <= vertices or layout[start + 1] < rules or layout[start + 2] < ports or layout[start + 3] < -1
                vertices <- layout[start]
                rules <- layout[start + 1]
                ports <- layout[start + 2]
            if layout.len == 0:
                raise PlanningError.InvalidGraph if given.len != 0 or outputs.len != 0 or inputs.len != 0
            else:
                raise PlanningError.InvalidGraph if layout[layout.len - 4].usize() != given.len or layout[layout.len - 3].usize() != outputs.len or layout[layout.len - 2].usize() != inputs.len
            for query in 0..<requests.len / 4 |written: mutable i64 = requests.len.i64() / 4, result| -> written:
                written <- |result|
                    records: darray[i64] = |result|
                        raise PlanningError.ResourceLimit if result.len.i64() - written < 2
                        result[written] <- requests[query * 4]
                        result[written + 1] <- -1
                        graph: i64 =
                            index: i64 = requests[query * 4]
                            raise PlanningError.InvalidGraph if index < 0 or index.usize() >= layout.len / 4
                            index * 4
                        goal: i64 = requests[query * 4 + 1]
                        fuel: i64 = requests[query * 4 + 2] if override_depth == -1 else override_depth
                        raise PlanningError.InvalidGraph if layout[graph + 3] >= 0 and fuel > layout[graph + 3]
                        vertices: i64 = layout[graph - 4] if graph > 0 else 0
                        raise PlanningError.InvalidGraph if goal < 0 or goal >= layout[graph] - vertices or allowed[vertices + goal] == 0
                        rules: i64 = layout[graph - 3] if graph > 0 else 0
                        ports: i64 = layout[graph - 2] if graph > 0 else 0
                        order: i64 = graph / 4 * 5
                        if orders.len != 0 and orders[order + 4] >= 0:
                            strategy: i64 = requests[query * 4 + 3]
                            raise PlanningError.InvalidGraph if strategy < 0 or strategy > 1
                            first_vertex: i64 = orders[order - 5] if order > 0 else 0
                            first_rule: i64 = orders[order - 4] if order > 0 else 0
                            first_port: i64 = orders[order - 3] if order > 0 else 0
                            first_origin: i64 = orders[order - 2] if order > 0 else 0
                            try ordered_witness(base[first_vertex:orders[order]], producers[first_rule:orders[order + 1]], boundaries[first_rule:orders[order + 1]], dependencies[first_port:orders[order + 2]], installed[first_rule:orders[order + 1]], origins[first_origin:orders[order + 3]], generations[rules:layout[graph + 1]], given[vertices:layout[graph]], outputs[rules:layout[graph + 1]], ends[rules:layout[graph + 1]], inputs[ports:layout[graph + 2]], goal, fuel, cells, orders[order + 4], strategy == 1, result[written + 1:written + 2])
                        elif requests[query * 4 + 3] == 0:
                            try plan(outputs[0:0], given[vertices:layout[graph]], outputs[rules:layout[graph + 1]], ends[rules:layout[graph + 1]], inputs[ports:layout[graph + 2]], goal, fuel, cells)
                        elif requests[query * 4 + 3] == 1:
                            try stable(generations[rules:layout[graph + 1]], given[vertices:layout[graph]], outputs[rules:layout[graph + 1]], ends[rules:layout[graph + 1]], inputs[ports:layout[graph + 2]], goal, fuel, cells, result[written + 1:written + 2])
                        else:
                            raise PlanningError.InvalidGraph
                    raise PlanningError.ResourceLimit if records.count.i64() > result.len.i64() - written - 2
                    for word in records |result, stop: mutable i64 = written + 2| -> stop:
                        result[stop] <- word
                        stop += 1
                result[query] <- written
