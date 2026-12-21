include "./graph_tape.elisa.inc"

effect ExpertPorts:
    def apply(bytes: u8&, size: usize, first: i64&, last: i64&, count: usize, prior: u8&, prior_length: usize, output: mutable u8&, capacity: usize, confidence: mutable f64&) -> i64

extend Native:
    private:
        struct Span:
            first: i64
            limit: i64

        struct GraphCall:
            library: cstr
            ports: i64
            cost: i64
            abi: i32

        struct GraphScratch:
            values: mutable darray[Span]
            starts: mutable darray[i64]
            stops: mutable darray[i64]

        # Intermediate inputs occupy the initialized prefix of storage.
        # Final inputs borrow a separate arena. The output span never overlaps
        # an input span. Empty tables or byte spans still use valid addresses.
        @inline(always)
        def invoke_ports(expert: BoundStep, local: bool, arena: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], storage: mutable view[u8], offset: i64, capacity: i64) -> Reply can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            # A window outside the storage, or port tables of unequal length, answer as an invalid reply.
            if offset < 0 or capacity <= 0 or capacity > storage.len.i64() - offset or starts.len != stops.len:
                return Reply{length: -1, confidence: 0.0}
            match expert:
                BoundStep.Message(entry):
                    message: view[u8] = storage[starts[0]:stops[0]] if local else arena[starts[0]:stops[0]]
                    if message.len == 0:
                        Reply{length: -1, confidence: 0.0}
                    else:
                        prior: u8& = &previous[0] if previous.len > 0 else &message[0]
                        unary_step(entry, message, prior, previous.len, storage[offset:offset + capacity], 0, capacity.usize())
                BoundStep.Ports(entry):
                    can ExpertPorts with PlainPorts(entry):
                        inputs: view[u8] = storage[:offset] if local else arena
                        return port_step(inputs, starts, stops, previous, storage[offset:offset + capacity])
                BoundStep.Slots(_):
                    # Only a slotted route supplies slot calls.
                    Reply{length: -1, confidence: 0.0}

        @inline(always)
        def port_step(arena: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], storage: mutable view[u8]) -> Reply can[Abort.Panic, ExpertPorts]:
            requires storage.len > 0
            requires starts.len == stops.len
            confidence: mutable f64 = 0.0
            placeholder: i64 = 0
            empty: u8 = 0
            length: i64 = |storage, confidence|
                prior: u8& = &previous[0] if previous.len > 0 else &empty
                bytes: u8& = &arena[0] if arena.len > 0 else &empty
                size: usize = arena.len
                first: i64& = &starts[0] if starts.len > 0 else &placeholder
                last: i64& = &stops[0] if stops.len > 0 else &placeholder
                ExpertPorts.apply(bytes, size, first, last, starts.len, prior, previous.len, &storage[0], storage.len, &confidence)
            Reply{length: length if length >= 0 and length <= storage.len.i64() else -1, confidence: confidence}

        handler static PlainPorts(entry: void&) for ExpertPorts:
            def apply(bytes: u8&, size: usize, first: i64&, last: i64&, count: usize, prior: u8&, prior_length: usize, output: mutable u8&, capacity: usize, confidence: mutable f64&) -> i64:
                entry.call_as[fn(u8&, usize, i64&, usize, i64&, usize, u8&, usize, mutable u8&, usize, mutable f64&) -> i64](bytes, size, first, count, last, count, prior, prior_length, output, capacity, confidence) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def input_span(ends: view[i64], given: i64) -> Span can[Abort.Panic]:
            requires given >= 0 and given.usize() < ends.len
            Span{first: ends[given - 1] if given > 0 else 0, limit: ends[given]}

        def pop_ports(frame: mutable GraphScratch&, inputs: i64) -> void can[Abort.Panic]:
            for index in 0..<inputs |frame|:
                port: i64 = inputs - 1 - index
                value: Span = frame.values.pop()
                frame.starts[port] <- value.first
                frame.stops[port] <- value.limit

        def graph_observation(codes: view[i64], experts: view[GraphCall], loaded: mutable view[BoundStep?], episode: GraphEpisode, payload: view[u8], ends: view[i64], previous: view[u8], scratch: mutable view[u8], frame: mutable GraphScratch&, output: mutable view[u8], offset: i64) -> Traversal can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            only: i64 = codes[0] if codes.len == 1 else 0
            if only < 0:
                given: i64 = -1 - only
                length: i64 = |output|
                    return Traversal{cost: 0, calls: 0, choice: -1, length: 0, failure: Failure.InvalidResponse} if given.usize() >= ends.len
                    data: view[u8] =
                        value: Span = input_span(ends, given)
                        payload[value.first:value.limit]
                    return Traversal{cost: 0, calls: 0, choice: -1, length: 0, failure: Failure.InvalidResponse} if data.len.i64() > episode.capacity
                    for index, byte in data.enumerate() |output| -> data.len.i64():
                        output[offset + index.i64()] <- byte
                return Traversal{cost: 0, calls: 0, choice: -1, length: length, failure: Failure.None}
            for index, byte in payload.enumerate() |scratch|:
                scratch[index] <- byte
            frame.values.clear()
            for position, code in codes.enumerate() |loaded, scratch, frame, output, used: mutable i64 = payload.len.i64(), score: mutable f64 = 1.0, cost: mutable i64 = 0, calls: mutable i64 = 0, choice: mutable i64 = -1, length: mutable i64 = 0, failure: mutable Failure = Failure.None| -> Traversal{cost: cost, calls: calls, choice: choice, length: length, failure: failure}:
                if code < 0:
                    given: i64 = -1 - code
                    if given.usize() >= ends.len:
                        failure <- Failure.InvalidResponse
                        break
                    frame.values.push(input_span(ends, given))
                    continue
                if loaded[code] == null:
                    loaded[code] <- bound_step(experts[code].library, experts[code].abi) can Global{Read,Write}
                if loaded[code] is expert:
                    final: bool = position + 1 == codes.len
                    reply: Reply = |frame, output, scratch|
                        inputs: i64 = experts[code].ports
                        pop_ports(frame, inputs)
                        if final:
                            invoke_ports(expert, false, scratch[0:used], frame.starts[0:inputs], frame.stops[0:inputs], previous, output, offset, episode.capacity)
                        else:
                            invoke_ports(expert, true, previous[0:0], frame.starts[0:inputs], frame.stops[0:inputs], previous[0:0], scratch, used, episode.intermediate_capacity)
                    if reply.length < 0 or not (reply.confidence >= 0.0 and reply.confidence <= 1.0):
                        failure <- Failure.InvalidResponse
                        break
                    cost += experts[code].cost
                    calls += 1
                    choice <- code
                    score *= reply.confidence
                    break if reply.length == 0 or score < episode.confidence
                    if final:
                        length <- reply.length
                    else:
                        frame.values.push(Span{first: used, limit: used + reply.length})
                        used += reply.length
                else:
                    failure <- Failure.Unavailable
                    break

        def largest_row(ends: view[i64], inputs: i64) -> i64 can[Abort.Panic]:
            if inputs == 0:
                return 0
            for stop in ends |position: mutable i64 = 0, start: mutable i64 = 0, largest: mutable i64 = 0| -> largest:
                position += 1
                if position == inputs:
                    largest <- stop - start if stop - start > largest
                    start <- stop
                    position <- 0


        def check_observations(episode: GraphEpisode, given_count: i64, payload: view[u8], ends: view[i64], output_size: usize, count: usize, choices_size: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                episode.capacity <= 0 or episode.intermediate_capacity <= 0
                not (episode.confidence >= 0.0 and episode.confidence <= 1.0)
            raise EpisodeError.InvalidObservation if:
                choices_size != count or count > output_size / episode.capacity.usize()
                (ends.len / count if count > 0 else 0) != given_count.usize() and count > 0
                (ends.len % count if count > 0 else ends.len) != 0
                (ends[ends.len - 1] if ends.len > 0 else 0) != payload.len.i64()
            for stop in ends |first: mutable i64 = 0|:
                raise EpisodeError.InvalidObservation if stop <= first or stop.usize() > payload.len
                first <- stop

        def execute_graph(experts: view[GraphCall], codes: view[i64], cost: i64, applications: i64, ports: i64, given_count: i64, remember: bool, episode: GraphEpisode, payload: view[u8], ends: view[i64], scratch: mutable view[u8], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            loaded: mutable darray[BoundStep?] = [null for _ in experts]
            catch walk_graph(experts, loaded[0:loaded.count], codes, cost, applications, ports, given_count, remember, episode, payload, ends, scratch, output, lengths, choices) can Global{Read,Write}:
                outcome:
                    raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
                    outcome
                error failure:
                    _ = settled() can Global{Read,Write}
                    raise failure

        def execute_graph_stage(experts: view[GraphCall], loaded: mutable view[BoundStep?], codes: view[i64], cost: i64, applications: i64, ports: i64, given_count: i64, remember: bool, episode: GraphEpisode, payload: view[u8], ends: view[i64], scratch: mutable view[u8], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            if loaded.len == 0:
                try execute_graph(experts, codes, cost, applications, ports, given_count, remember, episode, payload, ends, scratch, output, lengths, choices) can Global{Read,Write}
            else:
                try walk_graph(experts, loaded, codes, cost, applications, ports, given_count, remember, episode, payload, ends, scratch, output, lengths, choices) can Global{Read,Write}

        def walk_graph(experts: view[GraphCall], loaded: mutable view[BoundStep?], codes: view[i64], cost: i64, applications: i64, ports: i64, given_count: i64, remember: bool, episode: GraphEpisode, payload: view[u8], ends: view[i64], scratch: mutable view[u8], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Outcome{spent: 0, attempts: 0, accepted: 0} if lengths.len == 0
            if cost >= 0 and applications > 0:
                payload_bytes: i64 = largest_row(ends, given_count)
                raise EpisodeError.ResourceLimit if:
                    payload_bytes > scratch.len.i64()
                    applications - 1 > (scratch.len.i64() - payload_bytes) / episode.intermediate_capacity
            frame: mutable GraphScratch = GraphScratch{values: [], starts: [0 for _ in 0..<ports], stops: [0 for _ in 0..<ports]}
            row_ends: mutable darray[i64] = [0 for _ in 0..<given_count]
            previous: mutable darray[u8] = [0 for _ in 0..<episode.capacity]
            outcome, failure =
                for row in 0..<lengths.len |loaded, frame, row_ends, previous, scratch, output, lengths, choices, previous_length: mutable i64 = 0, spent: mutable i64 = 0, attempts: mutable i64 = 0, accepted: mutable i64 = 0, failure: mutable Failure = Failure.None| -> (Outcome{spent: spent, attempts: attempts, accepted: accepted}, failure):
                    lengths[row] <- 0
                    choices[row] <- -1
                    continue if cost < 0 or cost > episode.budget - spent
                    offset: i64 = row.i64() * episode.capacity
                    # Each observation's offsets are local to its payload.
                    result: Traversal = |loaded, frame, row_ends, scratch, output|
                        start: i64 = ends[row.i64() * given_count - 1] if row > 0 and given_count > 0 else 0
                        stop: i64 = |row_ends|
                            offsets: view[i64] =
                                first: i64 = row.i64() * given_count
                                ends[first:first + given_count]
                            for index, end in offsets.enumerate() |row_ends, stop: mutable i64 = start| -> stop:
                                row_ends[index] <- end - start
                                stop <- end
                        graph_observation(codes, experts, loaded, episode, payload[start:stop], row_ends[0:row_ends.count], previous[0:previous_length], scratch, frame, output, offset) can Global{Read,Write}
                    failure <- result.failure
                    break if failure != Failure.None
                    spent += result.cost
                    attempts += result.calls
                    choices[row] <- result.choice
                    if result.length > 0:
                        accepted += 1
                        lengths[row] <- result.length
                        if remember:
                            previous_length <- result.length
                            for index, byte in output[offset:offset + result.length].enumerate() |previous|:
                                previous[index] <- byte
            raise EpisodeError.Unavailable if failure == Failure.Unavailable
            raise EpisodeError.InvalidResponse if failure == Failure.InvalidResponse
            outcome

        def packed_calls(paths: view[u8], columns: view[i64]) -> darray[GraphCall] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise EpisodeError.InvalidContract if columns.len % 4 != 0
            for row in 0..<(columns.len.i64() / 4) |first: mutable i64 = 0, calls: mutable darray[GraphCall] = []| -> calls:
                first <- |calls|
                    limit: i64 = columns[row * 4]
                    call: GraphCall =
                        ports: i64 = columns[row * 4 + 1]
                        cost: i64 = columns[row * 4 + 2]
                        abi: i64 = columns[row * 4 + 3]
                        raise EpisodeError.InvalidContract if:
                            limit <= first or limit.usize() > paths.len
                            paths[limit - 1] != 0 or paths[first] == 0
                            ports < 0 or cost <= 0 or (abi != 2 and (abi != 1 or ports != 1))
                        library: cstr = (&paths[first]).cast[cstr] can Unsafe.PointerCast
                        GraphCall{library: library, ports: ports, cost: cost, abi: abi.i32()}
                    calls.push(call)
                    limit

        def tape_statistics(codes: view[i64], experts: view[GraphCall], givens: i64, budget: i64) -> (cost: i64, applications: i64, ports: i64) error[EpisodeError] can[Abort.Panic]:
            if codes.len == 0:
                return (-1, 0, 0)
            for index, code in codes.enumerate() |height: mutable i64 = 0, cost: mutable i64 = 0, applications: mutable i64 = 0, ports: mutable i64 = 0| -> (cost, applications, ports):
                if code < 0:
                    raise EpisodeError.InvalidContract if -1 - code >= givens
                    height += 1
                else:
                    raise EpisodeError.InvalidContract if code.usize() >= experts.len
                    expert: GraphCall = experts[code]
                    raise EpisodeError.InvalidContract if expert.ports > height
                    height <- height - expert.ports + 1
                    ports <- expert.ports if expert.ports > ports
                    applications += 1
                    if cost >= 0:
                        cost <- cost + expert.cost if expert.cost <= budget - cost else -1
                raise EpisodeError.InvalidContract if index + 1 == codes.len and height != 1

        def pack_graph(tape: GraphTape::Tape, given_count: i64, episode: GraphEpisode) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for code in tape.codes |program: mutable darray[i64] = [given_count, episode.budget, episode.capacity, episode.intermediate_capacity]| -> program:
                program.push(code)

        def pack_explicit_graph(tape: GraphTape::Tape, given_count: i64, episode: GraphEpisode, steps: i64) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.PriceLimit if tape.cost < 0
            count: i64 = steps if steps > 0 else 1
            raise EpisodeError.ResourceLimit if tape.cost > 9223372036854775807 / count
            pack_graph(tape, given_count, GraphEpisode{..episode, budget: tape.cost * count})

    public:
        # The typed witness is checked against the installed catalog before execution.
        def run_graph(experts: darray[PortExpert], givens: darray[PortType], episode: GraphEpisode, witness: view[i64], payload: view[u8], ends: view[i64], scratch: mutable view[u8], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            try check_observations(episode, givens.count.i64(), payload, ends, output.len, lengths.len, choices.len)
            tape: GraphTape::Tape = try GraphTape::compile(witness, givens, experts, episode)
            calls: darray[GraphCall] = [GraphCall{library: expert.library, ports: expert.inputs.count.i64(), cost: expert.cost, abi: expert.abi} for expert in experts]
            try execute_graph(calls[0:calls.count], tape.codes[0:tape.codes.count], tape.cost, tape.applications, tape.ports, givens.count.i64(), true, episode, payload, ends, scratch, output, lengths, choices) can Global{Read,Write}

        # The caller installs these words once, retaining the same catalog
        # order when it supplies the packed call descriptors to execution.
        def prepare_graph(experts: darray[PortExpert], givens: darray[PortType], episode: GraphEpisode, witness: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            tape: GraphTape::Tape = try GraphTape::compile(witness, givens, experts, episode)
            pack_graph(tape, givens.count.i64(), episode)

        def prepare_typed_graph(contracts: GraphContracts, givens: darray[PortType], episode: GraphEpisode, target: view[i64], witness: view[i64]) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            tape: GraphTape::Tape = try GraphTape::compile_typed(witness, givens, contracts, target, episode)
            pack_graph(tape, givens.count.i64(), episode)

        def prepare_explicit_graph(experts: darray[PortExpert], givens: darray[PortType], episode: GraphEpisode, witness: view[i64], invocations: i64, steps: i64) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if invocations < 0 or steps < 0 or witness.len == 0
            tape: GraphTape::Tape = try GraphTape::compile(witness, givens, experts, episode, invocations)
            try pack_explicit_graph(tape, givens.count.i64(), episode, steps)

        def prepare_explicit_typed_graph(contracts: GraphContracts, givens: darray[PortType], episode: GraphEpisode, target: view[i64], witness: view[i64], invocations: i64, steps: i64) -> darray[i64] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if invocations < 0 or steps < 0 or witness.len == 0
            tape: GraphTape::Tape = try GraphTape::compile_typed(witness, givens, contracts, target, episode, invocations)
            try pack_explicit_graph(tape, givens.count.i64(), episode, steps)

        # This entry checks storage, stack discipline and pricing. The host
        # must keep an installed tape paired with its original typed catalog.
        def run_prepared_graph(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], ends: view[i64], scratch: mutable view[u8], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], counters: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if program.len < 4 or counters.len != 3 or program[0] < 0 or program[1] < 0
            outcome: Outcome = |scratch, output, lengths, choices|
                given_count: i64 = program[0]
                episode: GraphEpisode = GraphEpisode{target: 0, budget: program[1], capacity: program[2], intermediate_capacity: program[3], confidence: confidence, tape_cells: 0}
                try check_observations(episode, given_count, payload, ends, output.len, lengths.len, choices.len)
                codes: view[i64] = program[4:program.len]
                experts: darray[GraphCall] = try packed_calls(paths, columns)
                cost, applications, ports = try tape_statistics(codes, experts[0:experts.count], given_count, episode.budget)
                try execute_graph(experts[0:experts.count], codes, cost, applications, ports, given_count, true, episode, payload, ends, scratch, output, lengths, choices) can Global{Read,Write}
            Outcomes::written(outcome, counters)

include "./sequence_execution.elisa.inc"
