extend Native:
    private:
        struct MapStage:
            first: i64
            limit: i64
            checked: CheckedMap

        struct GraphMapLayout:
            given_count: i64
            map_capacity: i64
            source_capacity: i64
            code_end: i64
            price: TapePrice
            map_occurrences: i64
            stages: darray[MapStage]

        def check_composed(program: view[i64], calls: view[GraphCall]) -> GraphMapLayout error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if program.len < 8 or program[0] < 0 or program[1] < 0 or program[2] <= 0 or program[3] <= 0 or program[4] < 8 or program[5] < 8
            code_end: i64 =
                size: i64 = program[6]
                raise EpisodeError.InvalidContract if size <= 0 or size > program.len.i64() - 8
                8 + size
            raise EpisodeError.InvalidContract if program[code_end - 1] < 0
            stages: darray[MapStage] =
                cursor, stages =
                    stage_count: i64 = program[7]
                    raise EpisodeError.InvalidContract if stage_count <= 0 or stage_count > (program.len.i64() - code_end) / 10 or program[0] > 9223372036854775807 - stage_count
                    for _ in 0..<stage_count |cursor: mutable i64 = code_end, stages: mutable darray[MapStage] = []| -> (cursor, stages):
                        cursor <- |stages|
                            stage: MapStage =
                                raise EpisodeError.InvalidContract if cursor.usize() >= program.len
                                first, limit =
                                    size: i64 = program[cursor]
                                    first: i64 = cursor + 1
                                    raise EpisodeError.InvalidContract if size < 9 or size > program.len.i64() - first
                                    (first, first + size)
                                raise EpisodeError.InvalidContract if program[first + 1] != program[0] or program[first + 2] != program[1] or program[first + 3] != program[5]
                                MapStage{first: first, limit: limit, checked: try check_computed(program[first:limit], calls)}
                            stages.push(stage)
                            stage.limit
                if cursor == program.len.i64():
                    stages
                else:
                    raise EpisodeError.InvalidContract
            price: TapePrice =
                cost, applications, ports = try tape_statistics(program[8:code_end], calls, program[0] + stages.count.i64(), program[1])
                TapePrice{cost: cost, applications: applications, ports: ports}
            occurrences: i64 =
                for word in program[8:code_end] |count: mutable i64 = 0| -> count:
                    count += 1 if word < -program[0]
            GraphMapLayout{given_count: program[0], map_capacity: program[4], source_capacity: program[5], code_end: code_end, price: price, map_occurrences: occurrences, stages: stages}

        def composed_observation(program: view[i64], calls: view[GraphCall], layout: GraphMapLayout&, loaded: mutable view[BoundStep?], episode: GraphEpisode, payload: view[u8], ends: view[i64], arena: mutable view[u8], map_scratch: mutable view[u8], sequence: mutable view[u8], previous: view[u8], frame: mutable GraphScratch&, output: mutable view[u8], offset: i64) -> Traversal error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            arena[0:payload.len] <- payload
            frame.values.clear()
            for position, code in program[8:layout.code_end].enumerate() |loaded, arena, map_scratch, sequence, frame, output, used: mutable i64 = payload.len.i64(), reserved: mutable i64 = layout.price.cost, spent: mutable i64 = 0, attempts: mutable i64 = 0, score: mutable f64 = 1.0, choice: mutable i64 = -1, length: mutable i64 = 0| -> Traversal{cost: spent, calls: attempts, choice: choice, length: length, failure: Failure.None}:
                if code < 0:
                    if code >= -layout.given_count:
                        given: i64 = -1 - code
                        raise EpisodeError.InvalidResponse if given.usize() >= ends.len
                        frame.values.push(input_span(ends, given))
                    else:
                        mapped: SequenceOutcome = |loaded, arena, map_scratch, sequence|
                            stage: MapStage = layout.stages[-1 - code - layout.given_count]
                            try apply_computed(program[stage.first:stage.limit], stage.checked, calls, loaded, episode.budget - spent - reserved, episode.confidence, payload, ends, map_scratch, sequence, arena[used:used + layout.map_capacity]) can Global{Read,Write}
                        spent += mapped.spent
                        attempts += mapped.attempts
                        break if mapped.written == 0
                        frame.values.push(Span{first: used, limit: used + mapped.written})
                        used += mapped.written
                    continue
                if loaded[code] == null:
                    loaded[code] <- bound_step(calls[code].library, calls[code].abi) can Global{Read,Write}
                if loaded[code] is expert:
                    final: bool = position.i64() + 9 == layout.code_end
                    reply: Reply = |frame, arena, output|
                        inputs: i64 = calls[code].ports
                        pop_ports(frame, inputs)
                        if final:
                            invoke_ports(expert, false, arena[0:used], frame.starts[0:inputs], frame.stops[0:inputs], previous, output, offset, episode.capacity)
                        else:
                            invoke_ports(expert, true, previous[0:0], frame.starts[0:inputs], frame.stops[0:inputs], previous[0:0], arena, used, episode.intermediate_capacity)
                    if reply.length < 0 or not (reply.confidence >= 0.0 and reply.confidence <= 1.0):
                        raise EpisodeError.Unavailable if refusal(reply.length) == Failure.Unavailable
                        raise EpisodeError.InvalidResponse
                    spent += calls[code].cost
                    reserved -= calls[code].cost
                    attempts += 1
                    choice <- code
                    score *= reply.confidence
                    break if reply.length == 0 or score < episode.confidence
                    if final:
                        length <- reply.length
                    else:
                        frame.values.push(Span{first: used, limit: used + reply.length})
                        used += reply.length
                else:
                    raise EpisodeError.Unavailable

        def execute_composed(program: view[i64], calls: view[GraphCall], layout: GraphMapLayout&, loaded: mutable view[BoundStep?], episode: GraphEpisode, payload: view[u8], ends: view[i64], arena: mutable view[u8], map_scratch: mutable view[u8], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Experts::Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            frame: mutable GraphScratch = GraphScratch{values: [], starts: [0 for _ in 0..<layout.price.ports], stops: [0 for _ in 0..<layout.price.ports]}
            row_ends: mutable darray[i64] = [0 for _ in 0..<layout.given_count]
            sequence: mutable darray[u8] = [0 for _ in 0..<layout.source_capacity]
            previous: mutable darray[u8] = [0 for _ in 0..<episode.capacity]
            for row in 0..<lengths.len |loaded, frame, row_ends, sequence, arena, map_scratch, output, lengths, choices, previous, previous_length: mutable i64 = 0, spent: mutable i64 = 0, attempts: mutable i64 = 0, accepted: mutable i64 = 0| -> Experts::Outcome{spent: spent, attempts: attempts, accepted: accepted}:
                lengths[row] <- 0
                choices[row] <- -1
                continue if layout.price.cost < 0 or layout.price.cost > episode.budget - spent
                offset: i64 = row.i64() * episode.capacity
                result: Traversal = |loaded, frame, row_ends, sequence, arena, map_scratch, output|
                    start, stop =
                        index: i64 = row.i64() * layout.given_count
                        start: i64 = ends[index - 1] if index > 0 else 0
                        for port, end in ends[index:index + layout.given_count].enumerate() |row_ends, stop: mutable i64 = start| -> (start, stop):
                            row_ends[port] <- end - start
                            stop <- end
                    row_episode: GraphEpisode = GraphEpisode{target: 0, budget: episode.budget - spent, confidence: episode.confidence, capacity: episode.capacity, intermediate_capacity: episode.intermediate_capacity, tape_cells: 0}
                    try composed_observation(program, calls, layout, loaded, row_episode, payload[start:stop], row_ends[0:row_ends.count], arena, map_scratch, sequence[0:sequence.count], previous[0:previous_length], frame, output, offset) can Global{Read,Write}
                spent += result.cost
                attempts += result.calls
                choices[row] <- result.choice
                lengths[row] <- result.length
                if result.length > 0:
                    previous_length <- result.length
                    previous[0:result.length] <- output[offset:offset + result.length]
                    accepted += 1

    public:
        def prepare_graph_maps(contracts: GraphContracts, givens: darray[PortType], sequence: i64, target: view[i64], episode: GraphEpisode, map_capacity: i64, source_capacity: i64, leaf_capacity: i64, witness: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if map_capacity < 8 or source_capacity < 8 or leaf_capacity <= 0
            composition: GraphTape::Composition = try GraphTape::compose(witness, givens, contracts, target, episode, sequence)
            raise EpisodeError.UnsupportedWitness if composition.maps.count == 0
            widths: darray[i64] = try GraphTape::binding_widths(contracts)
            prefix: mutable darray[i64] = [givens.count.i64(), episode.budget, episode.capacity, episode.intermediate_capacity, map_capacity, source_capacity, composition.codes.count.i64(), composition.maps.count.i64()]
            prefix.extend(composition.codes)
            for stage in composition.maps |program: mutable darray[i64] = prefix| -> program:
                prepared: darray[i64] =
                    piece: darray[i64] = try MapWitness::map_subtree(witness, widths[0:widths.count], stage.ordinal, episode.tape_cells)
                    element: PortType = PortType{handle: 0, tokens: stage.source[1:stage.source.count].clone()}
                    source: PortType = PortType{handle: 0, tokens: stage.source}
                    body_episode: GraphEpisode = source_episode(episode, 0, leaf_capacity)
                    if stage.nested:
                        try prepare_nested_computed_map(contracts, givens, element, source, source_capacity, body_episode, stage.target[1:stage.target.count], piece[0:piece.count])
                    else:
                        try prepare_typed_computed_map(contracts, givens, element, source, source_capacity, body_episode, stage.target[1:stage.target.count], piece[0:piece.count])
                program.push(prepared.count.i64())
                program.extend(prepared)

        def run_graph_maps(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], ends: view[i64], arena: mutable view[u8], map_scratch: mutable view[u8], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], counters: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if counters.len != 3
            calls: darray[GraphCall] = try packed_calls(paths, columns)
            layout: GraphMapLayout = try check_composed(program, calls[0:calls.count])
            outcome: Experts::Outcome = |arena, map_scratch, output, lengths, choices|
                episode: GraphEpisode = GraphEpisode{target: 0, budget: program[1], capacity: program[2], intermediate_capacity: program[3], confidence: confidence, tape_cells: 0}
                try check_observations(episode, layout.given_count, payload, ends, output.len, lengths.len, choices.len)
                if lengths.len > 0 and layout.price.cost >= 0:
                    remaining: i64 =
                        row_bytes: i64 = largest_row(ends, layout.given_count)
                        raise EpisodeError.ResourceLimit if row_bytes > arena.len.i64() or layout.map_occurrences > (arena.len.i64() - row_bytes) / layout.map_capacity
                        arena.len.i64() - row_bytes - layout.map_occurrences * layout.map_capacity
                    raise EpisodeError.ResourceLimit if layout.price.applications - 1 > remaining / episode.intermediate_capacity
                loaded: mutable darray[BoundStep?] = [null for _ in calls]
                catch execute_composed(program, calls[0:calls.count], layout, loaded[0:loaded.count], episode, payload, ends, arena, map_scratch, output, lengths, choices) can Global{Read,Write}:
                    result:
                        raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
                        result
                    error failure:
                        _ = settled() can Global{Read,Write}
                        raise failure
            Outcomes::written(outcome, counters)
