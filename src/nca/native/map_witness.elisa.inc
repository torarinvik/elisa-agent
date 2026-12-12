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
                            result.push(offset)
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
