include "../abi/expert_abi.elisa"

"""
Slotted routes (§20.27). A program is a header of five words (given count, budget,
answer capacity, intermediate capacity, body count), then a limit and an arity for each
body, then the bodies' codes laid end to end. A code below nought pushes argument
`-1 - code` of its body; any other code applies that call, and an application of an
expert with slots is followed by one word for each slot, naming the later body that
fills it. Body 0 is the route and reads the observation's givens.
"""
extend Native:
    private:
        const SlottedHeader: i64 = 5
        const SlottedColumns: i64 = 5

        # A call descriptor of a slotted route: its expert and how many slots its contract has.
        struct SlottedCall:
            library: cstr
            ports: i64
            slots: i64
            cost: i64
            abi: i32

        # A body's codes are `codes[first:limit]` and its givens its `arity` arguments.
        struct Body:
            first: i64
            limit: i64
            arity: i64
            applications: i64

        # The expert whose slot calls are being answered, where the bodies filling its slots are
        # named, and the depth of the body it was applied in.
        struct Site:
            call: i64
            fillings: i64
            depth: i64

        struct Answer:
            length: i64
            confidence: f64
            choice: i64

        # A batch's run: its calls, the experts loaded so far and its limits, then the program
        # being run, with its checked bodies, its codes and what it has spent.
        struct SlotState:
            calls: darray[SlottedCall]
            loaded: mutable darray[Loaded?]
            episode: GraphEpisode
            bodies: mutable darray[Body]
            codes: mutable darray[i64]
            ports: i64
            sites: mutable darray[Site]
            spent: mutable i64
            attempts: mutable i64
            failure: mutable Failure
            exhausted: mutable bool

        def slotted_calls(paths: view[u8], columns: view[i64]) -> darray[SlottedCall] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise EpisodeError.InvalidContract if columns.len.i64() % SlottedColumns != 0
            for row in 0..<(columns.len.i64() / SlottedColumns) |first: mutable i64 = 0, calls: mutable darray[SlottedCall] = []| -> calls:
                first <- |calls|
                    fields: view[i64] = columns[row * SlottedColumns:(row + 1) * SlottedColumns]
                    call: SlottedCall =
                        raise EpisodeError.InvalidContract if fields[0] <= first or fields[0].usize() > paths.len
                        raise EpisodeError.InvalidContract if paths[fields[0] - 1] != 0 or paths[first] == 0
                        raise EpisodeError.InvalidContract if fields[1] < 0 or fields[2] < 0 or fields[3] <= 0
                        raise EpisodeError.InvalidContract if not (fields[4] == 3 or (fields[4] == 2 and fields[2] == 0) or (fields[4] == 1 and fields[1] == 1 and fields[2] == 0))
                        library: cstr = (&paths[first]).cast[cstr] can Unsafe.PointerCast
                        SlottedCall{library: library, ports: fields[1], slots: fields[2], cost: fields[3], abi: fields[4].i32()}
                    calls.push(call)
                    fields[0]

        # The applications in body `index` of `count`, after checking its stack discipline, its
        # arguments and that every filling it names is a later body.
        def checked_body(codes: view[i64], index: i64, count: i64, arity: i64, calls: darray[SlottedCall]&) -> i64 error[EpisodeError] can[Abort.Panic]:
            height, applications =
                while cursor < codes.len.i64() |cursor: mutable i64 = 0, height: mutable i64 = 0, applications: mutable i64 = 0| -> (height, applications):
                    code: i64 = codes[cursor]
                    cursor += 1
                    if code < 0:
                        raise EpisodeError.InvalidContract if -1 - code >= arity
                        height += 1
                    else:
                        raise EpisodeError.InvalidContract if code >= calls.count.i64()
                        ports, slots = (calls[code].ports, calls[code].slots)
                        raise EpisodeError.InvalidContract if ports > height or slots > codes.len.i64() - cursor
                        for filling in codes[cursor:cursor + slots]:
                            raise EpisodeError.InvalidContract if filling <= index or filling >= count
                        cursor += slots
                        height <- height - ports + 1
                        applications += 1
            raise EpisodeError.InvalidContract if height != 1
            applications

        def slotted_bodies(program: view[i64], calls: darray[SlottedCall]&) -> darray[Body] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if program[4] <= 0 or program[4] > (program.len.i64() - SlottedHeader) / 2
            bodies, size =
                codes: view[i64] = program[(SlottedHeader + 2 * program[4]).usize():program.len]
                read: darray[Body] =
                    for index in 0..<program[4] |first: mutable i64 = 0, bodies: mutable darray[Body] = []| -> bodies:
                        limit, arity = (program[SlottedHeader + 2 * index], program[SlottedHeader + 2 * index + 1])
                        raise EpisodeError.InvalidContract if limit <= first or limit > codes.len.i64() or arity < 0
                        bodies.push(Body{first: first, limit: limit, arity: arity, applications: try checked_body(codes[first.usize():limit.usize()], index, program[4], arity, calls)})
                        first <- limit
                (read, codes.len.i64())
            raise EpisodeError.InvalidContract if bodies[bodies.count - 1].limit != size or bodies[0].arity != program[0]
            bodies

        # ABI 3 is ABI 2 with the expert's slot calls; the spans follow `invoke_ports`.
        def invoke_with_slots(expert: Loaded, local: bool, arena: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], storage: mutable view[u8], offset: i64, capacity: i64, table: SlotCalls&) -> Reply can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires offset >= 0 and capacity > 0 and capacity <= storage.len.i64() - offset
            confidence: mutable f64 = 0.0
            placeholder: i64 = 0
            length: i64 =
                prior: u8& = &previous[0] if previous.len > 0 else &storage[offset]
                bytes: u8& = &arena[0] if not local and arena.len > 0 else &storage[0]
                size: usize = offset.usize() if local else arena.len
                first: i64& = &starts[0] if starts.len > 0 else &placeholder
                last: i64& = &stops[0] if stops.len > 0 else &placeholder
                expert.step.call_as[fn(u8&, usize, i64&, usize, i64&, usize, u8&, usize, mutable u8&, usize, mutable f64&, SlotCalls&) -> i64](bytes, size, first, starts.len, last, stops.len, prior, previous.len, &storage[offset], capacity.usize(), &confidence, table) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
            Reply{length: length if length >= 0 and length <= capacity else -1, confidence: confidence}

        def entry_point(abi: i32) -> cstr:
            "nca_step_v1" if abi == 1 else ("nca_step_v2" if abi == 2 else "nca_step_v3")

        # Runs body `index` at `depth` on its arguments, the spans [starts[i], stops[i]) of
        # `storage`. Its last application writes its answer into `output`; `previous` goes to
        # that application only. A given alone is copied.
        def run_body(state: mutable SlotState&, index: i64, depth: i64, storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8]) -> Answer can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            body: Body = state.bodies[index]
            if body.limit - body.first == 1 and state.codes[body.first] < 0:
                first, limit = (starts[-1 - state.codes[body.first]], stops[-1 - state.codes[body.first]])
                if limit - first > output.len.i64():
                    state.failure <- Failure.InvalidResponse
                    return Answer{length: 0, confidence: 0.0, choice: -1}
                for position, byte in storage[first.usize():limit.usize()].enumerate() |output|:
                    output[position] <- byte
                return Answer{length: limit - first, confidence: 1.0, choice: -1}
            intermediate: i64 = state.episode.intermediate_capacity
            arena: mutable darray[u8] = [0 for _ in 0..<(storage.len.i64() + (body.applications - 1) * intermediate + 1)]
            for position, byte in storage.enumerate() |arena|:
                arena[position] <- byte
            frame: mutable GraphScratch = GraphScratch{values: [], starts: [0 for _ in 0..<state.ports], stops: [0 for _ in 0..<state.ports]}
            while cursor < body.limit - body.first |state, arena, frame, output, cursor: mutable i64 = 0, used: mutable i64 = storage.len.i64(), score: mutable f64 = 1.0, length: mutable i64 = 0, choice: mutable i64 = -1| -> Answer{length: length, confidence: score if length > 0 else 0.0, choice: choice}:
                code: i64 = state.codes[body.first + cursor]
                cursor += 1
                if code < 0:
                    frame.values.push(Span{first: starts[-1 - code], limit: stops[-1 - code]})
                    continue
                call: SlottedCall = state.calls[code]
                fillings: i64 = body.first + cursor
                cursor += call.slots
                final: bool = cursor == body.limit - body.first
                if call.cost > state.episode.budget - state.spent:
                    state.exhausted <- true
                    break
                state.spent += call.cost
                state.attempts += 1
                choice <- code
                if state.loaded[code] == null:
                    state.loaded[code] <- load(call.library, entry_point(call.abi)) can Global{Read,Write}
                if state.loaded[code] is expert:
                    pop_ports(&frame, call.ports)
                    starting: view[i64] = frame.starts[0:call.ports]
                    stopping: view[i64] = frame.stops[0:call.ports]
                    reply: Reply =
                        if call.abi != 3:
                            if final:
                                invoke_ports(expert, call.abi, false, arena[0:used], starting, stopping, previous, output, 0, output.len.i64())
                            else:
                                invoke_ports(expert, call.abi, true, previous[0:0], starting, stopping, previous[0:0], arena[0:arena.count], used, intermediate)
                        else:
                            state.sites.push(Site{call: code, fillings: fillings, depth: depth})
                            table: SlotCalls =
                                context: mutable void&? = state.cast[mutable void&?] can Unsafe.PointerCast
                                SlotCalls{context: context, slots: call.slots, call: slot_call}
                            reply: Reply =
                                if final:
                                    invoke_with_slots(expert, false, arena[0:used], starting, stopping, previous, output, 0, output.len.i64(), &table)
                                else:
                                    invoke_with_slots(expert, true, previous[0:0], starting, stopping, previous[0:0], arena[0:arena.count], used, intermediate, &table)
                            _ = state.sites.pop()
                            reply
                    break if state.failure != Failure.None or state.exhausted
                    if reply.length < 0 or not (reply.confidence >= 0.0 and reply.confidence <= 1.0):
                        state.failure <- Failure.InvalidResponse
                        break
                    score *= reply.confidence
                    break if reply.length == 0 or score < state.episode.confidence
                    if final:
                        length <- reply.length
                    else:
                        frame.values.push(Span{first: used, limit: used + reply.length})
                        used += reply.length
                else:
                    state.failure <- Failure.Unavailable
                    break

        # Answers slot `slot` of the expert being run, or stops the episode for a call it refuses.
        def answer_slot(state: mutable SlotState&, slot: i64, storage: view[u8], starts: view[i64], stops: view[i64], output: mutable view[u8]) -> Answer can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Answer{length: -1, confidence: 0.0, choice: -1} if state.failure != Failure.None or state.exhausted or state.sites.count == 0
            depth, index =
                site: Site = state.sites[state.sites.count - 1]
                (site.depth, state.codes[site.fillings + slot] if slot >= 0 and slot < state.calls[site.call].slots else -1)
            if not (index > 0 and starts.len == stops.len and starts.len.i64() == state.bodies[index].arity and output.len > 0 and (all position in 0..<starts.len where starts[position] >= 0 and starts[position] < stops[position] and stops[position] <= storage.len.i64())):
                state.failure <- Failure.InvalidResponse
            answer: Answer = run_body(state, index, depth + 1, storage, starts, stops, storage[0:0], output) can Global{Read,Write} if state.failure == Failure.None else Answer{length: -1, confidence: 0.0, choice: -1}
            Answer{length: -1, confidence: 0.0, choice: -1} if state.failure != Failure.None or state.exhausted else answer

        def slot_call(context: mutable void&?, slot: i64, storage: view[u8], starts: view[i64], stops: view[i64], output: mutable view[u8], confidence: mutable f64&) -> i64 can[Abort.Panic, Memory.Allocate]:
            confidence <- 0.0
            if context is place:
                answer: Answer =
                    state: mutable SlotState& = place.cast[mutable SlotState&] can Unsafe.PointerCast
                    answer_slot(state, slot, storage, starts, stops, output) can[Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]
                confidence <- answer.confidence
                return answer.length
            -1

        def walk_slotted(state: mutable SlotState&, given_count: i64, payload: view[u8], ends: view[i64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> i64 can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            capacity: i64 = state.episode.capacity
            previous: mutable darray[u8] = [0 for _ in 0..<capacity]
            starts: mutable darray[i64] = [0 for _ in 0..<given_count]
            stops: mutable darray[i64] = [0 for _ in 0..<given_count]
            for row in 0..<lengths.len |state, previous, starts, stops, output, lengths, choices, previous_length: mutable i64 = 0, accepted: mutable i64 = 0| -> accepted:
                lengths[row] <- 0
                choices[row] <- -1
                continue if state.exhausted or state.failure != Failure.None
                offset: i64 = row.i64() * capacity
                answer: Answer = |state, starts, stops, output|
                    observation: view[u8] =
                        first: i64 = ends[row.i64() * given_count - 1] if row > 0 and given_count > 0 else 0
                        for given in 0..<given_count |starts, stops|:
                            starts[given] <- (ends[row.i64() * given_count + given - 1] if given > 0 else first) - first
                            stops[given] <- ends[row.i64() * given_count + given] - first
                        payload[first.usize():(ends[(row.i64() + 1) * given_count - 1] if given_count > 0 else 0).usize()]
                    run_body(state, 0, 0, observation, starts[0:starts.count], stops[0:stops.count], previous[0:previous_length], output[offset.usize():(offset + capacity).usize()]) can Global{Read,Write}
                continue if state.failure != Failure.None
                choices[row] <- answer.choice
                if answer.length > 0:
                    accepted += 1
                    lengths[row] <- answer.length
                    previous_length <- answer.length
                    for position, byte in output[offset.usize():(offset + answer.length).usize()].enumerate() |previous|:
                        previous[position] <- byte

        # A batch's state before its first program: its calls, nothing loaded, its limits.
        def batch_state(calls: darray[SlottedCall], episode: GraphEpisode) -> SlotState can[Memory.Allocate, Abort.Panic]:
            ports: i64 = (largest if call.ports < largest else call.ports for call in calls with largest: i64 = 0)
            loaded: darray[Loaded?] = [null for _ in calls]
            SlotState{calls: calls, loaded: loaded, episode: episode, bodies: [], codes: [], ports: ports, sites: [], spent: 0, attempts: 0, failure: Failure.None, exhausted: false}

        # Runs `program`, checked into `bodies`, on its observations, from a fresh budget, and
        # gives its outcome; a failure that stops it stays in the state. The experts it loads
        # stay loaded for the batch's later programs.
        def run_checked(state: mutable SlotState&, program: view[i64], bodies: darray[Body], payload: view[u8], ends: view[i64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            codes: darray[i64] = [code for code in program[(SlottedHeader + 2 * bodies.count.i64()).usize():program.len]]
            state.codes <- codes
            state.bodies <- bodies
            state.spent <- 0
            state.attempts <- 0
            state.exhausted <- false
            accepted: i64 = walk_slotted(state, program[0], payload, ends, output, lengths, choices) can Global{Read,Write}
            Outcome{spent: state.spent, attempts: state.attempts, accepted: accepted}

        # Where entry `index` of a batch's `ends` begins and ends, checked against `size`.
        def batch_span(ends: view[i64], index: i64, size: i64) -> (first: i64, stop: i64) error[EpisodeError] can[Abort.Panic]:
            first: i64 = ends[index - 1] if index > 0 else 0
            raise EpisodeError.InvalidContract if first < 0 or ends[index] < first or ends[index] > size
            (first: first, stop: ends[index])

        # Raises the error a batch's failure stands for, once its experts are released.
        def settled_after(failure: Failure) -> void error[EpisodeError] can[Abort.Panic, Unsafe.PointerCast]:
            raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
            raise EpisodeError.Unavailable if failure == Failure.Unavailable
            raise EpisodeError.InvalidResponse if failure != Failure.None

    public:
        # Runs a slotted route on each observation, one span for each given, the answers at
        # multiples of the capacity in `output`. The budget covers the whole batch; once an
        # application cannot be paid, the batch stops.
        def run_slotted_graph(program: view[i64], paths: view[u8], columns: view[i64], confidence: f64, payload: view[u8], ends: view[i64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], counters: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if program.len.i64() < SlottedHeader or counters.len != 3 or program[0] < 0 or program[1] < 0
            outcome, failure =
                state: mutable SlotState =
                    episode: GraphEpisode = GraphEpisode{target: 0, budget: program[1], capacity: program[2], intermediate_capacity: program[3], confidence: confidence, tape_cells: 0}
                    try check_observations(episode, program[0], payload, ends, output.len, lengths.len, choices.len)
                    calls: darray[SlottedCall] = try slotted_calls(paths, columns)
                    batch_state(calls, episode)
                bodies: darray[Body] = try slotted_bodies(program, state.calls)
                ((run_checked(&state, program, bodies, payload, ends, output, lengths, choices) can Global{Read,Write}), state.failure)
            try settled_after(failure) can Global{Read,Write}
            Outcomes::written(outcome, counters)

        # Runs each program of a batch as run_slotted_graph does, with one budget, answer
        # capacity and intermediate capacity (`limits`) for each and the experts loaded once.
        # Program p's words end at `program_ends[p]`; its observations are its own payload,
        # ending at `payload_ends[p]`, and its spans, ending at `observation_ends[p]` and counted
        # from that payload's first byte; its rows end at `row_ends[p]`; and its spent, attempts
        # and accepted are `counters[3p:3p + 3]`. A program without words stands for a request
        # without a plan: its rows answer nothing. Every program and its observations are
        # checked before any expert runs; a failure stops the batch.
        def run_slotted_programs(programs: view[i64], program_ends: view[i64], paths: view[u8], columns: view[i64], limits: view[i64], confidence: f64, payload: view[u8], payload_ends: view[i64], ends: view[i64], observation_ends: view[i64], row_ends: view[i64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], counters: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            checked, state =
                count: i64 = program_ends.len.i64()
                raise EpisodeError.InvalidContract if limits.len != 3 or limits[0] < 0 or limits[1] <= 0 or limits[2] <= 0 or payload_ends.len.i64() != count or observation_ends.len.i64() != count or row_ends.len.i64() != count or counters.len.i64() != 3 * count
                raise EpisodeError.InvalidObservation if lengths.len != choices.len or lengths.len > output.len / limits[1].usize() or (row_ends[count - 1] if count > 0 else 0) != lengths.len.i64()
                state: mutable SlotState =
                    calls: darray[SlottedCall] = try slotted_calls(paths, columns)
                    batch_state(calls, GraphEpisode{target: 0, budget: limits[0], capacity: limits[1], intermediate_capacity: limits[2], confidence: confidence, tape_cells: 0})
                # Every program and its observations, checked before any expert runs.
                for index in 0..<count |state, checked: mutable darray[darray[Body]] = []| -> (checked, state):
                    words, observed, spans, rows = (try batch_span(program_ends, index, programs.len.i64()), try batch_span(payload_ends, index, payload.len.i64()), try batch_span(observation_ends, index, ends.len.i64()), try batch_span(row_ends, index, lengths.len.i64()))
                    program: view[i64] = programs[words.first.usize():words.stop.usize()]
                    if program.len == 0:
                        checked.push([])
                        continue
                    raise EpisodeError.InvalidContract if program.len.i64() < SlottedHeader or program[0] < 0
                    try check_observations(state.episode, program[0], payload[observed.first.usize():observed.stop.usize()], ends[spans.first.usize():spans.stop.usize()], (rows.stop - rows.first).usize() * limits[1].usize(), (rows.stop - rows.first).usize(), (rows.stop - rows.first).usize())
                    checked.push(try slotted_bodies(program, state.calls))
            for index, bodies in checked.enumerate() |state, output, lengths, choices, counters|:
                continue if state.failure != Failure.None
                outcome: Outcome = |state, output, lengths, choices|
                    capacity: usize = state.episode.capacity.usize()
                    words, observed, spans, rows = (try batch_span(program_ends, index.i64(), programs.len.i64()), try batch_span(payload_ends, index.i64(), payload.len.i64()), try batch_span(observation_ends, index.i64(), ends.len.i64()), try batch_span(row_ends, index.i64(), lengths.len.i64()))
                    if bodies.count == 0:
                        for row in rows.first..<rows.stop |lengths, choices|:
                            lengths[row] <- 0
                            choices[row] <- -1
                        Outcome{spent: 0, attempts: 0, accepted: 0}
                    else:
                        run_checked(&state, programs[words.first.usize():words.stop.usize()], bodies, payload[observed.first.usize():observed.stop.usize()], ends[spans.first.usize():spans.stop.usize()], output[rows.first.usize() * capacity:rows.stop.usize() * capacity], lengths[rows.first.usize():rows.stop.usize()], choices[rows.first.usize():rows.stop.usize()]) can Global{Read,Write}
                Outcomes::written(outcome, counters[(3 * index).usize():(3 * index + 3).usize()])
            try settled_after(state.failure) can Global{Read,Write}
