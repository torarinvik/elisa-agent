# Each vertex in this graph pairs a scoped type with a sorted list of
# positions it must consume. Discover children on demand, including when
# the same rule introduces new obligations below a recursive application.
module Positions:
    private:
        def obligations(available: view[i64], arguments: view[i64], inherited: view[i64]) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for position, vertex in available.enumerate() |result: mutable darray[i64] = []| -> result:
                if any requested in inherited where requested == position:
                    result.push(position)
                else:
                    count: i64 =
                        for argument in arguments |matches: mutable i64 = 0| -> matches:
                            matches += 1 if argument == vertex
                    if count > 1:
                        earlier: i64 =
                            for prior in available[0:position] |same: mutable i64 = 0| -> same:
                                same += 1 if prior == vertex
                        if earlier < count:
                            result.push(position)

        handler static Arguments(digits: mutable view[i64]) for Assignments::Placement:
            def place(index: usize, argument: i64) -> void:
                digits[index] <- argument

        def assigned(active: view[i64], digits: view[i64], argument: i64, wanted: mutable view[i64]) -> usize can[Abort.Panic]:
            requires active.len == digits.len and active.len == wanted.len
            for index, digit in digits.enumerate() |wanted, used: mutable usize = 0| -> used:
                if digit == argument:
                    wanted[used] <- active[index]
                    used += 1

        def intern(vertex: i64, wanted: view[i64], size: i64, heads: mutable view[i64], links: mutable view[i64], stops: mutable view[i64], claims: mutable view[i64], vertices: mutable view[i64]) -> i64 error[PlanningError] can[Abort.Panic]:
            requires size > 0 and size.usize() <= vertices.len and links.len == vertices.len and stops.len == vertices.len
            while node >= 0 |node: mutable i64 = heads[vertex]|:
                node <-
                    start: i64 = stops[node - 1] if node > 0 else 0
                    if stops[node] - start == wanted.len.i64() and (all i in 0..<wanted.len where wanted[i] == claims[start.usize() + i]):
                        return node
                    else:
                        links[node]
            raise PlanningError.ResourceLimit if size.usize() >= vertices.len or wanted.len.i64() > claims.len.i64() - stops[size - 1]
            vertices[size] <- vertex
            links[size] <- heads[vertex]
            heads[vertex] <- size
            stops[size] <- |claims|
                for position in wanted |claims, used: mutable i64 = stops[size - 1]| -> used:
                    claims[used] <- position
                    used += 1
            size

        def validate(width: i64, limits: view[i64], supplied: view[i64], required: view[i64], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64]) -> void error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidGraph if:
                width <= 0 or limits.len == 0 or outputs.len != splits.len or outputs.len != ends.len
                limits.len.i64() > 9223372036854775807 / width
                limits[limits.len - 1] != supplied.len.i64()
            for available, stop in limits.enumerate() |start: mutable i64 = 0|:
                raise PlanningError.InvalidGraph if stop < start or stop.usize() > supplied.len
                for vertex in supplied[start:stop]:
                    raise PlanningError.InvalidGraph if vertex < 0 or vertex / width != available
                start <- stop
            for position in required |previous: mutable i64 = -1|:
                raise PlanningError.InvalidGraph if position <= previous or position >= limits[0]
                previous <- position
            raise PlanningError.InvalidGraph if inputs.len.i64() != (0 if ends.len == 0 else ends[ends.len - 1])
            for rule, target in outputs.enumerate() |start: mutable i64 = 0|:
                raise PlanningError.InvalidGraph if:
                    target < 0 or target / width >= limits.len.i64()
                    splits[rule] < start or ends[rule] < splits[rule] or ends[rule].usize() > inputs.len
                for source in inputs[start:splits[rule]]:
                    raise PlanningError.InvalidGraph if source < 0 or source / width >= limits.len.i64()
                for source in inputs[splits[rule]:ends[rule]]:
                    raise PlanningError.InvalidGraph if source < 0 or source / width != target / width
                start <- ends[rule]

    public:
        # Each type is absent, available, or already seen in this rule.
        # Empty splits denote rows of ordinary arguments without slot ports.
        def repeats(supplied: mutable view[u8], splits: view[i64], ends: view[i64], inputs: view[i64]) -> bool error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidGraph if splits.len != 0 and splits.len != ends.len
            for rule, stop in ends.enumerate() |previous: mutable i64 = 0, found: mutable bool = false, supplied| -> found:
                _ = |found, supplied|
                    arguments =
                        start = previous if splits.len == 0 else splits[rule]
                        raise PlanningError.InvalidGraph if start < previous or stop < start or stop.usize() > inputs.len
                        inputs[start:stop]
                    for argument in arguments |found, supplied|:
                        raise PlanningError.InvalidGraph if argument < 0 or argument.usize() >= supplied.len
                        if supplied[argument] != 0:
                            found <- true if supplied[argument] == 2
                            supplied[argument] <- 2
                    for argument in arguments |supplied|:
                        supplied[argument] <- 1 if supplied[argument] == 2
                previous <- stop

        def needs_positions(width: usize, given: view[u8], splits: view[i64], ends: view[i64], inputs: view[i64]) -> bool error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            raise PlanningError.InvalidGraph if:
                width == 0 or given.len == 0 or given.len % width != 0
                splits.len != ends.len
            supplied: mutable darray[u8] =
                for vertex, mark in given.enumerate() |flags: mutable darray[u8] = [0.u8() for _ in 0..<width]| -> flags:
                    flags[vertex.usize() % width] <- 1 if mark != 0
            try repeats(supplied[:], splits, ends, inputs)

        # Root type indices remain unchanged. The given position is -1
        # for the first occurrence. Discard partial output on error.
        def expand(width: i64, limits: view[i64], supplied: view[i64], required: view[i64], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], vertices: mutable view[i64], given: mutable view[u8], positions: mutable view[i64], targets: mutable view[i64], origins: mutable view[i64], boundaries: mutable view[i64], children: mutable view[i64], claims: mutable view[i64], installed: view[i64], generations: mutable view[i64], patterns: view[u8]) -> Expansion error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            try validate(width, limits, supplied, required, outputs, splits, ends, inputs)
            raise PlanningError.InvalidWorkspace if:
                installed.len != outputs.len or generations.len != targets.len
                given.len != vertices.len or positions.len != vertices.len or origins.len != targets.len or boundaries.len != targets.len
            raise PlanningError.ResourceLimit if width.usize() > vertices.len or required.len > claims.len / width.usize()
            for generation in installed:
                raise PlanningError.InvalidGraph if generation < 0 or (patterns.len > 0 and (generation == 0 or generation.usize() > patterns.len))
            heads: mutable darray[i64] = [-1 for _ in 0..<(width * limits.len.i64())]
            links: mutable darray[i64] = [-1 for _ in vertices]
            stops: mutable darray[i64] =
                for vertex in 0..<width |vertices, heads, claims, used: mutable i64 = 0, stops: mutable darray[i64] = [0 for _ in vertices]| -> stops:
                    vertices[vertex] <- vertex
                    heads[vertex] <- vertex
                    for position in required |claims, used|:
                        claims[used] <- position
                        used += 1
                    stops[vertex] <- used
            while current < size |current: mutable i64 = 0, size: mutable i64 = width, rules: mutable i64 = 0, ports: mutable i64 = 0, heads, links, stops, claims, vertices, given, positions, targets, origins, boundaries, children, generations| -> Expansion{vertices: size, rules: rules, ports: ports}:
                current <- |size, rules, ports, heads, links, stops, claims, vertices, given, positions, targets, origins, boundaries, children, generations|
                    vertex: i64 = vertices[current]
                    available: view[i64] =
                        index: i64 = vertex / width
                        supplied[(limits[index - 1] if index > 0 else 0):limits[index]]
                    first: i64 = stops[current - 1] if current > 0 else 0
                    positions[current] <- -1
                    given[current] <- |positions|
                        if first == stops[current]:
                            1 if (any source in available where source == vertex) else 0
                        elif stops[current] == first + 1 and available[claims[first]] == vertex:
                            positions[current] <-
                                position: i64 = claims[first]
                                position if (any prior in available[0:position] where prior == vertex) else -1
                            1
                        else:
                            0
                    for rule, output in outputs.enumerate() |size, rules, ports, heads, links, stops, claims, vertices, targets, origins, boundaries, children, generations| -> current + 1:
                        continue if output != vertex
                        start: i64 = ends[rule - 1] if rule > 0 else 0
                        arity: i64 = ends[rule] - splits[rule]
                        continue if arity == 0 and first != stops[current]
                        # An unconstrained free instance keeps the arguments
                        # selected by pattern search, including repeated uses.
                        active: darray[i64] =
                            if first == stops[current] and patterns.len > 0 and patterns[installed[rule] - 1] != 0:
                                []
                            else:
                                obligations(available, inputs[splits[rule]:ends[rule]], claims[first:stops[current]])
                        codes: darray[i64] =
                            if active.count == 0:
                                [0]
                            else:
                                try Assignments::order(arity, active.count.i64(), targets.len.i64() - rules) else raise PlanningError.InvalidGraph
                        raise PlanningError.ResourceLimit if codes.count == 0 or codes.count.i64() > targets.len.i64() - rules
                        # A single argument inherits the entire ordered list.
                        partition: bool = arity > 1 and active.count > 0
                        digits: mutable darray[i64] = [0 for _ in active if partition]
                        wanted: mutable darray[i64] = [0 for _ in active if partition]
                        for code in codes |digits, wanted, size, rules, ports, heads, links, stops, claims, vertices, targets, origins, boundaries, children, generations|:
                            if partition:
                                can Assignments::Placement as Assignments::Destination:
                                    can Assignments::Placement with Arguments(digits[0:digits.count]):
                                        _ = try Assignments::decode(arity, code, active.count) else raise PlanningError.InvalidGraph
                            raise PlanningError.ResourceLimit if ends[rule] - start > children.len.i64() - ports
                            for port in start..<ends[rule] |wanted, size, ports, heads, links, stops, claims, vertices, children|:
                                children[ports] <- |wanted, size, heads, links, stops, claims, vertices|
                                    node: i64 = |wanted, heads, links, stops, claims, vertices|
                                        obligations_for_port: view[i64] =
                                            if port < splits[rule]:
                                                active[0:0]
                                            elif not partition:
                                                active[0:active.count]
                                            else:
                                                raise PlanningError.InvalidWorkspace if digits.count != active.count or wanted.count != active.count
                                                count: usize = assigned(active[0:active.count], digits[0:digits.count], port - splits[rule], wanted[0:wanted.count])
                                                wanted[0:count]
                                        raise PlanningError.InvalidWorkspace if size <= 0 or size.usize() > vertices.len or links.count != vertices.len or stops.count != vertices.len
                                        try intern(inputs[port], obligations_for_port, size, heads[0:heads.count], links[0:links.count], stops[0:stops.count], claims, vertices)
                                    size += 1 if node == size
                                    node
                                ports += 1
                            origins[rules] <- rule
                            generations[rules] <- installed[rule]
                            targets[rules] <- current
                            boundaries[rules] <- ports
                            rules += 1
