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
            direct: bool
            peak: usize

        # The expert whose slot calls are being answered, where the bodies filling its slots are
        # named. A synchronous nested call restores its caller before returning.
        struct Site:
            call: i64
            fillings: i64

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
            mutable site: Site?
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
        def checked_body(codes: view[i64], index: i64, count: i64, arity: i64, calls: darray[SlottedCall]&) -> (applications: i64, peak: usize) error[EpisodeError] can[Abort.Panic]:
            height, applications, peak =
                while cursor < codes.len.i64() |cursor: mutable i64 = 0, height: mutable i64 = 0, applications: mutable i64 = 0, peak: mutable i64 = 0| -> (height, applications, peak):
                    _ = |cursor, height, applications|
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
                    peak <- height if height > peak
            raise EpisodeError.InvalidContract if height != 1
            (applications, peak.usize())

        def slotted_bodies(program: view[i64], calls: darray[SlottedCall]&) -> darray[Body] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if program[4] <= 0 or program[4] > (program.len.i64() - SlottedHeader) / 2
            count = program[4]
            codes: view[i64] = program[(SlottedHeader + 2 * count).usize():program.len]
            raise EpisodeError.InvalidContract if program[SlottedHeader + 2 * (count - 1)] != codes.len.i64() or program[SlottedHeader + 1] != program[0]
            for index in 0..<count |first: mutable i64 = 0, bodies: mutable darray[Body] = []| -> bodies:
                limit, arity = (program[SlottedHeader + 2 * index], program[SlottedHeader + 2 * index + 1])
                raise EpisodeError.InvalidContract if limit <= first or limit > codes.len.i64() or arity < 0
                bodies <-
                    applications, peak = try checked_body(codes[first.usize():limit.usize()], index, count, arity, calls)
                    direct = applications == 1 and arity < limit - first and (all port in 0..<arity where codes[first + port] == -1 - port) and codes[first + arity] >= 0
                    bodies.push(Body{first: first, limit: limit, arity: arity, applications: applications, direct: direct, peak: peak})
                first <- limit

        # ABI 3 is ABI 2 with the expert's slot calls; the spans follow `invoke_ports`.
        @inline(always)
        def invoke_with_slots(expert: Loaded, local: bool, arena: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], storage: mutable view[u8], offset: i64, capacity: i64, table: SlotCalls&) -> Reply can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires offset >= 0 and capacity > 0 and capacity <= storage.len.i64() - offset
            can ExpertPorts with SlottedPorts(expert.step, table):
                inputs: view[u8] = storage[:offset] if local else arena
                port_step(inputs, starts, stops, previous, storage[offset:offset + capacity])

        handler static SlottedPorts(entry: void&, table: SlotCalls&) for ExpertPorts:
            def apply(bytes: u8&, size: usize, first: i64&, last: i64&, count: usize, prior: u8&, prior_length: usize, output: mutable u8&, capacity: usize, confidence: mutable f64&) -> i64:
                entry.call_as[fn(u8&, usize, i64&, usize, i64&, usize, u8&, usize, mutable u8&, usize, mutable f64&, SlotCalls&) -> i64](bytes, size, first, count, last, count, prior, prior_length, output, capacity, confidence, table) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]

        def entry_point(abi: i32) -> cstr:
            "nca_step_v1" if abi == 1 else ("nca_step_v2" if abi == 2 else "nca_step_v3")

        # Charge before loading, including attempts whose implementation is unavailable.
        def admitted_call(state: mutable SlotState&, code: i64) -> Loaded? can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic, Memory.Allocate]:
            call = state.calls[code]
            if call.cost > state.episode.budget - state.spent:
                state.exhausted <- true
                return null
            state.spent += call.cost
            state.attempts += 1
            if state.loaded[code] == null:
                state.loaded[code] <- load(call.library, entry_point(call.abi)) can Global{Read,Write}
            state.failure <- Failure.Unavailable if state.loaded[code] == null
            state.loaded[code]

        # The active site is scoped to this synchronous invocation. Restore it
        # before checking the reply, including after a failed or exhausted filling.
        @inline(always)
        def invoke_site(state: mutable SlotState&, site: Site, expert: Loaded, local: bool, arena: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], storage: mutable view[u8], offset: i64, capacity: i64) -> Reply can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires offset >= 0 and capacity > 0 and capacity <= storage.len.i64() - offset
            call = state.calls[site.call]
            reply: Reply = |state, storage|
                if call.abi != 3:
                    invoke_ports(expert, call.abi, local, arena, starts, stops, previous, storage, offset, capacity)
                else:
                    parent = state.site
                    state.site <- site
                    table: SlotCalls =
                        context: mutable void&? = state.cast[mutable void&?] can Unsafe.PointerCast
                        SlotCalls{context: context, slots: call.slots, call: slot_call}
                    answer = invoke_with_slots(expert, local, arena, starts, stops, previous, storage, offset, capacity, &table)
                    state.site <- parent
                    answer
            if state.failure == Failure.None and not state.exhausted:
                state.failure <- Failure.InvalidResponse if reply.length < 0 or not (reply.confidence >= 0.0 and reply.confidence <= 1.0)
            reply

        # Runs body `index` on its arguments, the spans [starts[i], stops[i]) of
        # `storage`. Its last application writes its answer into `output`; `previous` goes to
        # that application only. A given alone is copied.
        def run_body(state: mutable SlotState&, index: i64, storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8]) -> Answer can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            body: Body = state.bodies[index]
            if body.limit - body.first == 1 and state.codes[body.first] < 0:
                first, limit = (starts[-1 - state.codes[body.first]], stops[-1 - state.codes[body.first]])
                if limit - first > output.len.i64():
                    state.failure <- Failure.InvalidResponse
                    return Answer{length: 0, confidence: 0.0, choice: -1}
                for position, byte in storage[first.usize():limit.usize()].enumerate() |output|:
                    output[position] <- byte
                return Answer{length: limit - first, confidence: 1.0, choice: -1}
            if body.direct:
                # The checked program consumes each input once in its original
                # position. There are no intermediate values or port permutations.
                code, reply = |state, output|
                    at = body.first + body.arity
                    selected = state.codes[at]
                    expert = get (admitted_call(state, selected) can Global{Read,Write}) else return Answer{length: 0, confidence: 0.0, choice: -1}
                    (selected, invoke_site(state, Site{call: selected, fillings: at + 1}, expert, false, storage, starts, stops, previous, output, 0, output.len.i64()))
                if state.failure != Failure.None or state.exhausted or reply.length == 0 or reply.confidence < state.episode.confidence:
                    return Answer{length: 0, confidence: 0.0, choice: code}
                return Answer{length: reply.length, confidence: reply.confidence, choice: code}
            composed_body(state, body, storage, starts, stops, previous, output) can Global{Read,Write}

        def composed_body(state: mutable SlotState&, body: Body, storage: view[u8], starts: view[i64], stops: view[i64], previous: view[u8], output: mutable view[u8]) -> Answer can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            intermediate: i64 = state.episode.intermediate_capacity
            arena: mutable darray[u8] = [0 for _ in 0..<(storage.len.i64() + (body.applications - 1) * intermediate + 1)]
            for position, byte in storage.enumerate() |arena|:
                arena[position] <- byte
            # Keep the operand stack in the ABI's two span columns. The checked
            # high-water mark covers every push, including zero-port calls.
            firsts: mutable darray[i64] = [0 for _ in 0..<body.peak]
            limits: mutable darray[i64] = [0 for _ in 0..<body.peak]
            while cursor < body.limit |state, arena, firsts, limits, output, height: mutable i64 = 0, cursor: mutable i64 = body.first, used: mutable i64 = storage.len.i64(), score: mutable f64 = 1.0, length: mutable i64 = 0, choice: mutable i64 = -1| -> Answer{length: length, confidence: score if length > 0 else 0.0, choice: choice}:
                cursor += 1
                if state.codes[cursor - 1] < 0:
                    _ = |firsts, limits|
                        given = -1 - state.codes[cursor - 1]
                        firsts[height] <- starts[given]
                        limits[height] <- stops[given]
                    height += 1
                    continue
                expert = get (admitted_call(state, state.codes[cursor - 1]) can Global{Read,Write}) else break
                choice <- state.codes[cursor - 1]
                reply: Reply = |state, arena, output, height, cursor|
                    site = Site{call: choice, fillings: cursor}
                    cursor += state.calls[choice].slots
                    starting, stopping = |height|
                        top = height
                        height -= state.calls[choice].ports
                        (firsts[height:top], limits[height:top])
                    if cursor == body.limit:
                        invoke_site(state, site, expert, false, arena[0:used], starting, stopping, previous, output, 0, output.len.i64())
                    else:
                        invoke_site(state, site, expert, true, previous[0:0], starting, stopping, previous[0:0], arena[0:arena.count], used, intermediate)
                break if state.failure != Failure.None or state.exhausted
                score *= reply.confidence
                break if reply.length == 0 or score < state.episode.confidence
                if cursor == body.limit:
                    length <- reply.length
                else:
                    firsts[height] <- used
                    limits[height] <- used + reply.length
                    height += 1
                    used += reply.length

        # Answers slot `slot` of the expert being run, or stops the episode for a call it refuses.
        def answer_slot(state: mutable SlotState&, slot: i64, storage: view[u8], starts: view[i64], stops: view[i64], output: mutable view[u8]) -> Answer can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Answer{length: -1, confidence: 0.0, choice: -1} if state.failure != Failure.None or state.exhausted
            answer: Answer = |state, output|
                index: i64 =
                    site = get state.site else return Answer{length: -1, confidence: 0.0, choice: -1}
                    state.codes[site.fillings + slot] if slot >= 0 and slot < state.calls[site.call].slots else -1
                if not (index > 0 and starts.len == stops.len and starts.len.i64() == state.bodies[index].arity and output.len > 0 and (all position in 0..<starts.len where starts[position] >= 0 and starts[position] < stops[position] and stops[position] <= storage.len.i64())):
                    state.failure <- Failure.InvalidResponse
                run_body(state, index, storage, starts, stops, storage[0:0], output) can Global{Read,Write} if state.failure == Failure.None else Answer{length: -1, confidence: 0.0, choice: -1}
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
                    run_body(state, 0, observation, starts[0:starts.count], stops[0:stops.count], previous[0:previous_length], output[offset.usize():(offset + capacity).usize()]) can Global{Read,Write}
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
            loaded: darray[Loaded?] = [null for _ in calls]
            SlotState{calls: calls, loaded: loaded, episode: episode, bodies: [], codes: [], site: null, spent: 0, attempts: 0, failure: Failure.None, exhausted: false}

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
