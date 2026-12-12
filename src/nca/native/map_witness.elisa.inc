# Shallow search over an ordered list of admissible root map sources.
# Nonnegative origins identify expansion records. Negative origins encode
# a term offset (-1 - offset) for a given (arity zero) or map (arity two).
extend Specialize:
    private:
        struct RuleLayout:
            bindings: i64
            arguments: i64

        struct SearchColumns:
            outputs: mutable darray[i64]
            ends: mutable darray[i64]
            inputs: mutable darray[i64]
            origins: mutable darray[i64]

        # Expansion already validates each pattern. Recover record widths
        # from the same program rather than trusting external dimensions.
        def layouts(arities: view[i64], program: view[i64], ends: view[i64]) -> darray[RuleLayout] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            for stop in ends |start: mutable i64 = 0, result: mutable darray[RuleLayout] = []| -> result:
                _ = |result|
                    output: i64 = try end_of(program, arities, start)
                    count: i64 =
                        while cursor < stop |cursor: mutable i64 = output, size: mutable i64 = 0| -> size:
                            cursor <- try end_of(program, arities, cursor)
                            size += 1
                    result.push(RuleLayout{bindings: 2 * (try width_after(program[start:output], 0)), arguments: count})
                start <- stop

        def locations(tokens: view[i64], arities: view[i64], pool: view[i64]) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            for token in tokens:
                raise PlanningError.InvalidGraph if token < 0
            while cursor.usize() < tokens.len |cursor: mutable i64 = 0, result: mutable darray[i64] = []| -> result:
                cursor <- |result|
                    stop: i64 = try end_of(tokens, arities, cursor)
                    while offset.usize() < pool.len |offset: mutable i64 = 0, result|:
                        if equal(tokens[cursor:stop], pool[offset + 1:pool[offset]]):
                            result.push(offset) if not (any earlier in result where earlier == offset)
                            break
                        offset <- pool[offset]
                    stop

        def columns(records: view[i64], layout: view[RuleLayout], ids: view[i64], sources: view[i64], given: view[u8], width: i64) -> SearchColumns error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            # Expansion visits declarations in order at each goal. Its
            # final synthetic rule connects a destination to its element.
            for scope in 0..<(sources.len.i64() + 1) |graph: mutable SearchColumns = SearchColumns{outputs: [], ends: [], inputs: [], origins: []}| -> graph:
                while cursor.usize() < records.len |cursor: mutable i64 = 0, graph|:
                    cursor <- |graph|
                        rule: i64 = records[cursor]
                        target: i64 = ids[records[cursor + 1]]
                        start: i64 = cursor + 2 + layout[rule].bindings
                        stop: i64 = start + layout[rule].arguments
                        if rule == layout.len.i64() - 1:
                            if scope == 0:
                                for index, source in sources.enumerate() |graph|:
                                    graph.outputs.push(target)
                                    graph.inputs.push((index + 1) * width + ids[records[start]])
                                    graph.inputs.push(ids[source])
                                    graph.ends.push(graph.inputs.count.i64())
                                    graph.origins.push(-1 - source)
                            stop
                        else:
                            graph.outputs.push(scope * width + target)
                            graph.origins.push(cursor)
                            for offset in records[start:stop] |graph|:
                                vertex: i64 = scope * width + ids[offset]
                                # Duplicate supplied arguments require
                                # position expansion, handled separately.
                                if given[vertex] != 0:
                                    previous: i64 = graph.ends[graph.ends.count - 1] if graph.ends.count > 0 else 0
                                    raise PlanningError.RequiresScope if any prior in graph.inputs[previous:graph.inputs.count] where prior == vertex
                                graph.inputs.push(vertex)
                            graph.ends.push(graph.inputs.count.i64())
                            stop

    public:
        # Goal and sources are packed ground terms. The last rule must
        # project the singleton body goal from the unary constructor.
        def map_witness(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], goal: view[i64], sources: view[i64], fuel: i64, cells: i64, pool: mutable view[i64], records: mutable view[i64]) -> darray[i64] error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            raise PlanningError.InvalidGraph if ends.len == 0 or program.len < 3 or fuel <= 0
            raise PlanningError.InvalidWorkspace if cells < 0
            offsets, given, graph = |pool, records|
                raise PlanningError.InvalidGraph if (try end_of(goal, arities, 0)) != goal.len.i64()
                expanded: Specialization = |pool, records|
                    seeds: mutable darray[i64] = [token for token in goal]
                    seeds.extend(sources)
                    try expand(arities, program, ends, seeds[0:seeds.count], fuel, pool, records)
                candidates: darray[i64] =
                    rows: darray[i64] = try locations(sources, arities, pool[0:expanded.terms])
                    head: i64 =
                        start: i64 = program.len.i64() - 3
                        raise PlanningError.InvalidGraph if (ends[ends.len - 2] if ends.len > 1 else 0) != start
                        raise PlanningError.InvalidGraph if program[start + 1] != -1 or program[start + 2] != -1
                        program[start]
                    raise PlanningError.InvalidGraph if head < 0 or head.usize() >= arities.len or arities[head] != 1
                    if any source in rows where pool[source + 1] != head:
                        raise PlanningError.InvalidGraph
                    else:
                        rows
                offsets, ids =
                    while offset < expanded.terms |offset: mutable i64 = 0, offsets: mutable darray[i64] = [], ids: mutable darray[i64] = [0 for _ in 0..<expanded.terms]| -> (offsets, ids):
                        ids[offset] <- offsets.count.i64()
                        offsets.push(offset)
                        offset <- pool[offset]
                width: i64 = offsets.count.i64()
                raise PlanningError.ResourceLimit if width > cells / (1 + candidates.count.i64())
                given: darray[u8] =
                    flags: mutable darray[u8] =
                        root: darray[i64] = try locations(available, arities, pool[0:expanded.terms])
                        initial: mutable darray[u8] = [0 for _ in 0..<(width * (1 + candidates.count.i64()))]
                        for offset in root |initial| -> initial:
                            initial[ids[offset]] <- 1
                    for index, source in candidates.enumerate() |flags| -> flags:
                        element: i64 =
                            while cursor < expanded.terms |cursor: mutable i64 = 0| -> cursor:
                                break if equal(pool[source + 2:pool[source]], pool[cursor + 1:pool[cursor]])
                                cursor <- pool[cursor]
                        raise PlanningError.InvalidGraph if element == expanded.terms
                        flags[(index + 1) * width + ids[element]] <- 1
                layout: darray[RuleLayout] = try layouts(arities, program, ends)
                raise PlanningError.ResourceLimit if expanded.records > cells / (1 + candidates.count.i64())
                (offsets, given, try columns(records[0:expanded.records], layout[0:layout.count], ids[0:ids.count], candidates[0:candidates.count], given[0:given.count], width))
            while cursor.usize() < decisions.count |cursor: mutable i64 = 0, decisions: mutable darray[i64] = try Shallow::plan(ends[0:0], given[0:given.count], graph.outputs[0:graph.outputs.count], graph.ends[0:graph.ends.count], graph.inputs[0:graph.inputs.count], 0, fuel, cells)| -> decisions:
                arity: i64 = decisions[cursor + 1]
                break if arity < 0
                decisions[cursor] <- |decisions|
                    rule: i64 = decisions[cursor]
                    graph.origins[rule] if rule >= 0 else -1 - offsets[(-1 - rule) % offsets.count.i64()]
                cursor += arity + 2

    private:
        # Backward patterns number variables by output occurrence. The
        # forward join introduces them in argument order instead.
        def forward_rules(arities: view[i64], program: view[i64], ends: view[i64]) -> darray[i64] error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            raise PlanningError.InvalidGraph if (ends[ends.len - 1] if ends.len > 0 else 0) != program.len.i64()
            for stop in ends |start: mutable i64 = 0, rules: mutable darray[i64] = [token for token in program]| -> rules:
                raise PlanningError.InvalidGraph if stop <= start or stop.usize() > program.len
                _ = |rules|
                    output: i64 = try end_of(program, arities, start)
                    raise PlanningError.InvalidGraph if output > stop
                    names: darray[i64] = |rules|
                        width: i64 = try width_after(program[start:output], 0)
                        for index in output..<stop |next: mutable i64 = -1, names: mutable darray[i64] = [0 for _ in 0..<width], rules| -> names:
                            if program[index] < 0:
                                variable: i64 = -1 - program[index]
                                raise PlanningError.InvalidGraph if variable >= width
                                if names[variable] == 0:
                                    names[variable] <- next
                                    next <- next - 1
                                rules[index] <- names[variable]
                    for index in start..<output |rules|:
                        if program[index] < 0:
                            token: i64 = names[-1 - program[index]]
                            raise PlanningError.InvalidGraph if token == 0
                            rules[index] <- token
                start <- stop

        def admitted(search: InstalledGraph, arities: view[i64], program: view[i64], ends: view[i64], pool: view[i64], cache: view[i64], terms: view[i64]) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            sources: mutable darray[i64] = []
            if search.source >= 0:
                sources.extend(pool[search.source + 1:pool[search.source]])
            if search.final_source >= 0:
                extra: view[i64] = terms[search.final_source + 1:terms[search.final_source]]
                sources.extend(extra) if not equal(extra, sources[0:sources.count])
            for index in 0..<search.priority_outputs |sources| -> sources:
                start: i64 = ends[cache[index] - 1] if cache[index] > 0 else 0
                sources.extend(program[start:try end_of(program, arities, start)])

        # Payloads contain no scratch references. Store each selected
        # binding (or given/map element) as length followed by tokens.
        def write_term(term: view[i64], result: mutable view[i64], cursor: i64) -> i64 error[PlanningError] can[Abort.Panic]:
            requires cursor >= 0
            raise PlanningError.ResourceLimit if result.len.i64() - cursor <= term.len.i64()
            result[cursor] <- term.len.i64()
            for index, token in term.enumerate() |result| -> cursor + 1 + term.len.i64():
                result[cursor + index + 1] <- token

        def write_route(nodes: view[i64], pool: view[i64], records: view[i64], layout: view[RuleLayout], result: mutable view[i64], first: i64) -> i64 error[PlanningError] can[Abort.Panic]:
            while index.usize() < nodes.len |index: mutable i64 = 0, cursor: mutable i64 = first, result| -> cursor:
                arity: i64 = nodes[index + 1]
                break if arity < 0
                raise PlanningError.ResourceLimit if result.len.i64() - cursor < 2 + arity
                result[cursor + 1] <- arity
                cursor <- |result|
                    origin: i64 = nodes[index]
                    if origin < 0:
                        offset: i64 = -1 - origin
                        result[cursor] <- -1 if arity == 0 else -2
                        try write_term(pool[offset + (1 if arity == 0 else 2):pool[offset]], result, cursor + 2)
                    else:
                        result[cursor] <- records[origin]
                        for binding in 0..<(layout[records[origin]].bindings / 2) |position: mutable i64 = cursor + 2, result| -> position:
                            span: i64 = origin + 2 + 2 * binding
                            position <- try write_term(pool[records[span]:records[span + 1]], result, position)
                raise PlanningError.ResourceLimit if result.len.i64() - cursor < arity
                for ordinal in nodes[index + 2:index + 2 + arity] |cursor, result|:
                    result[cursor] <- ordinal
                    cursor += 1
                index += arity + 2

        def ordered_request(arities: view[i64], program: view[i64], ends: view[i64], rules: view[i64], layout: view[RuleLayout], available: view[i64], goal: view[i64], fuel: i64, cells: i64, pool: mutable view[i64], records: mutable view[i64], cache: mutable view[i64], terms: mutable view[i64], result: mutable view[i64], cursor: i64) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if fuel <= 0
            nodes: darray[i64] = |pool, records, cache, terms|
                search: InstalledGraph = try discover(fuel, goal, arities, rules, ends[0:ends.len - 1], available, pool, records, cache, terms, program[program.len - 3], true)
                answer: darray[i64] = |pool, records|
                    sources: darray[i64] = try admitted(search, arities, rules, ends, pool, cache, terms)
                    depth: i64 =
                        if search.source < 0:
                            fuel
                        elif search.final_source >= 0 or search.priority_outputs >= 0:
                            search.map_depth + 1
                        else:
                            search.map_depth
                    try map_witness(arities, program, ends, available, goal, sources[0:sources.count], depth, cells, pool, records)
                if answer.count == 0 and search.source >= 0 and search.map_depth < fuel:
                    raise PlanningError.RequiresScope
                else:
                    answer
            try write_route(nodes[0:nodes.count], pool, records, layout, result, cursor)

    public:
        # Exclusive ends for available terms and the single goal, then
        # fuel. Each result row ends at result[row]. A miss has no nodes.
        def map_batch(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], goals: view[i64], requests: view[i64], cells: i64, pool: mutable view[i64], records: mutable view[i64], cache: mutable view[i64], terms: mutable view[i64], result: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if program.len < 3 or ends.len == 0 or ends[ends.len - 1] != program.len.i64()
            raise PlanningError.InvalidWorkspace if requests.len % 3 != 0 or cells < 0
            count: i64 = requests.len.i64() / 3
            raise PlanningError.ResourceLimit if result.len.i64() < count
            raise PlanningError.InvalidWorkspace if (requests[requests.len - 3] if count > 0 else 0) != available.len.i64()
            raise PlanningError.InvalidWorkspace if (requests[requests.len - 2] if count > 0 else 0) != goals.len.i64()
            rules: darray[i64] = try forward_rules(arities, program[0:program.len - 3], ends[0:ends.len - 1])
            layout: darray[RuleLayout] = try layouts(arities, program, ends)
            for row in 0..<count |start: mutable i64 = 0, first: mutable i64 = 0, cursor: mutable i64 = count, pool, records, cache, terms, result| -> cursor:
                stop: i64 = requests[row * 3]
                last: i64 = requests[row * 3 + 1]
                raise PlanningError.InvalidWorkspace if stop < start or stop.usize() > available.len or last <= first or last.usize() > goals.len
                cursor <- try ordered_request(arities, program, ends, rules[0:rules.count], layout[0:layout.count], available[start:stop], goals[first:last], requests[row * 3 + 2], cells, pool, records, cache, terms, result, cursor)
                result[row] <- cursor
                start, first <- stop, last
