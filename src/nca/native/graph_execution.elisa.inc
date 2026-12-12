include "./graph_tape.elisa.inc"

extend Native:
    private:
        struct Span:
            first: i64
            limit: i64

        struct GraphScratch:
            values: mutable darray[Span]
            starts: mutable darray[i64]
            stops: mutable darray[i64]

        # Intermediate inputs occupy the initialized prefix of storage.
        # Final inputs borrow a separate arena. The output span never overlaps
        # an input span. Empty tables or byte spans still use valid addresses.
        def invoke_ports(expert: Loaded, abi: i32, local: bool, arena: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], storage: mutable view[u8], offset: i64, capacity: i64) -> Reply can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires offset >= 0 and capacity > 0 and capacity <= storage.len.i64() - offset
            confidence: mutable f64 = 0.0
            placeholder: i64 = 0
            length: i64 =
                prior: u8& = &previous[0] if previous.len > 0 else &storage[offset]
                if abi == 1:
                    message: u8& = &storage[starts[0]] if local else &arena[starts[0]]
                    expert.step.call_as[fn(u8&, usize, u8&, usize, mutable u8&, usize, mutable f64&) -> i64](message, (stops[0] - starts[0]).usize(), prior, previous.len, &storage[offset], capacity.usize(), &confidence) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                else:
                    bytes: u8& = &arena[0] if not local and arena.len > 0 else &storage[0]
                    size: usize = offset.usize() if local else arena.len
                    first: i64& = &starts[0] if starts.len > 0 else &placeholder
                    last: i64& = &stops[0] if stops.len > 0 else &placeholder
                    expert.step.call_as[fn(u8&, usize, i64&, usize, i64&, usize, u8&, usize, mutable u8&, usize, mutable f64&) -> i64](bytes, size, first, starts.len, last, stops.len, prior, previous.len, &storage[offset], capacity.usize(), &confidence) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
            Reply{length: length if length >= 0 and length <= capacity else -1, confidence: confidence}

        def input_span(ends: view[i64], given: i64) -> Span can[Abort.Panic]:
            requires given >= 0 and given.usize() < ends.len
            Span{first: ends[given - 1] if given > 0 else 0, limit: ends[given]}

        def graph_observation(tape: GraphTape::Tape&, experts: darray[PortExpert]&, loaded: mutable view[Loaded?], episode: GraphEpisode, payload: view[u8], ends: view[i64], previous: view[u8], scratch: mutable view[u8], frame: mutable GraphScratch&, output: mutable view[u8], offset: i64) -> Traversal can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            if tape.applications == 0:
                length: i64 = |output|
                    data: view[u8] =
                        value: Span = input_span(ends, -1 - tape.codes[0])
                        payload[value.first:value.limit]
                    return Traversal{cost: 0, calls: 0, choice: -1, length: 0, failure: Failure.InvalidResponse} if data.len.i64() > episode.capacity
                    for index, byte in data.enumerate() |output| -> data.len.i64():
                        output[offset + index.i64()] <- byte
                return Traversal{cost: 0, calls: 0, choice: -1, length: length, failure: Failure.None}
            for index, byte in payload.enumerate() |scratch|:
                scratch[index] <- byte
            frame.values.clear()
            for position, code in tape.codes.enumerate() |loaded, scratch, frame, output, used: mutable i64 = payload.len.i64(), score: mutable f64 = 1.0, cost: mutable i64 = 0, calls: mutable i64 = 0, choice: mutable i64 = -1, length: mutable i64 = 0, failure: mutable Failure = Failure.None| -> Traversal{cost: cost, calls: calls, choice: choice, length: length, failure: failure}:
                if code < 0:
                    frame.values.push(input_span(ends, -1 - code))
                    continue
                if loaded[code] == null:
                    loaded[code] <- load(experts[code].library, "nca_step_v1" if experts[code].abi == 1 else "nca_step_v2")
                if loaded[code] is expert:
                    final: bool = position + 1 == tape.codes.count
                    reply: Reply = |frame, output, scratch|
                        inputs: i64 = experts[code].inputs.count.i64()
                        for index in 0..<inputs |frame|:
                            port: i64 = inputs - 1 - index
                            value: Span = frame.values.pop()
                            frame.starts[port] <- value.first
                            frame.stops[port] <- value.limit
                        if final:
                            invoke_ports(expert, experts[code].abi, false, scratch[0:used], frame.starts[0:inputs], frame.stops[0:inputs], previous, output, offset, episode.capacity)
                        else:
                            invoke_ports(expert, experts[code].abi, true, previous[0:0], frame.starts[0:inputs], frame.stops[0:inputs], previous[0:0], scratch, used, episode.intermediate_capacity)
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

    public:
        # No per-expert reward is inferred from graph-level outcomes. Previous
        # accepted values are shared within this batch, only at the root.
        def run_graph(experts: darray[PortExpert], givens: darray[PortType], episode: GraphEpisode, witness: view[i64], payload: view[u8], ends: view[i64], scratch: mutable view[u8], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if episode.capacity <= 0 or episode.intermediate_capacity <= 0
            raise EpisodeError.InvalidContract if not (episode.confidence >= 0.0 and episode.confidence <= 1.0)
            raise EpisodeError.InvalidObservation if choices.len != lengths.len or lengths.len > output.len / episode.capacity.usize()
            raise EpisodeError.InvalidObservation if (ends.len / lengths.len if lengths.len > 0 else 0) != givens.count and lengths.len > 0
            raise EpisodeError.InvalidObservation if (ends.len % lengths.len if lengths.len > 0 else ends.len) != 0
            raise EpisodeError.InvalidObservation if (ends[ends.len - 1] if ends.len > 0 else 0) != payload.len.i64()
            for stop in ends |first: mutable i64 = 0|:
                raise EpisodeError.InvalidObservation if stop <= first or stop.usize() > payload.len
                first <- stop
            tape: GraphTape::Tape = try GraphTape::compile(witness, givens, experts, episode)
            if tape.cost >= 0 and tape.applications > 0:
                payload_bytes: i64 = largest_row(ends, givens.count.i64())
                raise EpisodeError.ResourceLimit if payload_bytes > scratch.len.i64()
                raise EpisodeError.ResourceLimit if tape.applications - 1 > (scratch.len.i64() - payload_bytes) / episode.intermediate_capacity
            outcome, failure, released = |scratch, output, lengths, choices|
                loaded: mutable darray[Loaded?] = [null for _ in experts]
                frame: mutable GraphScratch = GraphScratch{values: [], starts: [0 for _ in 0..<tape.ports], stops: [0 for _ in 0..<tape.ports]}
                row_ends: mutable darray[i64] = [0 for _ in givens]
                previous: mutable darray[u8] = [0 for _ in 0..<episode.capacity]
                outcome, failure =
                    for row in 0..<lengths.len |loaded, frame, row_ends, previous, scratch, output, lengths, choices, previous_length: mutable i64 = 0, spent: mutable i64 = 0, attempts: mutable i64 = 0, accepted: mutable i64 = 0, failure: mutable Failure = Failure.None| -> (Outcome{spent: spent, attempts: attempts, accepted: accepted}, failure):
                        lengths[row] <- 0
                        choices[row] <- -1
                        continue if tape.cost < 0 or tape.cost > episode.budget - spent
                        offset: i64 = row.i64() * episode.capacity
                        # Each observation's offsets are local to its payload.
                        result: Traversal = |loaded, frame, row_ends, scratch, output|
                            start: i64 = ends[row.i64() * givens.count.i64() - 1] if row > 0 and givens.count > 0 else 0
                            stop: i64 = |row_ends|
                                offsets: view[i64] =
                                    first: i64 = row.i64() * givens.count.i64()
                                    ends[first:first + givens.count.i64()]
                                for index, end in offsets.enumerate() |row_ends, stop: mutable i64 = start| -> stop:
                                    row_ends[index] <- end - start
                                    stop <- end
                            graph_observation(tape, experts, loaded[0:loaded.count], episode, payload[start:stop], row_ends[0:row_ends.count], previous[0:previous_length], scratch, frame, output, offset)
                        failure <- result.failure
                        break if failure != Failure.None
                        spent += result.cost
                        attempts += result.calls
                        choices[row] <- result.choice
                        if result.length > 0:
                            accepted += 1
                            lengths[row] <- result.length
                            previous_length <- result.length
                            for index, byte in output[offset:offset + result.length].enumerate() |previous|:
                                previous[index] <- byte
                for entry in loaded |released: mutable bool = true| -> (outcome, failure, released):
                    if entry is expert:
                        released <- false if close_library(expert.handle) != 0
            raise EpisodeError.Unavailable if failure == Failure.Unavailable
            raise EpisodeError.InvalidResponse if failure == Failure.InvalidResponse
            raise EpisodeError.ReleaseFailed if not released
            outcome
