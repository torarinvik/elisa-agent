# Version 1 borrows the three byte spans for a single synchronous call.
# Handles stay in the resident table between calls and never cross the host boundary.
@link_name("dlopen")
extern open_library(path: cstr, mode: i32) -> void&?
@link_name("dlsym")
extern lookup_symbol(library: void&, name: cstr) -> void&?
@link_name("dlclose")
extern close_library(library: void&) -> i32

include "./libraries/resident.elisa.inc"
include "./libraries/manifests.elisa.inc"
include "./libraries/registry.elisa.inc"

error EpisodeError:
    InvalidContract
    InvalidObservation
    Unavailable
    InvalidResponse
    ReleaseFailed
    UnsupportedWitness
    ResourceLimit
    InvocationLimit
    PriceLimit

# Keep at most `limit` expert libraries open between calls and report how many remain.
def keep_libraries(limit: i64) -> i64 error[EpisodeError] can[Abort.Panic, Memory.Allocate]:
    raise EpisodeError.InvalidContract if limit < 0
    raise EpisodeError.ReleaseFailed if not (ResidentLibraries::kept(limit) can Global{Read,Write})
    ResidentLibraries::resident() can Global.Read

# Types are handles the caller gives: equal handles name the same type, and a handle is
# never negative.
struct Expert:
    library: cstr
    input_type: i64
    output_type: i64
    cost: i64

struct Episode:
    input_type: i64
    output_type: i64
    budget: i64
    confidence: f64
    capacity: i64

struct Outcome:
    spent: i64
    attempts: i64
    accepted: i64

module Outcomes:
    public:
        const Counters: usize = 3

        # A batch leaves its counters in Outcome's order for a caller that reuses one buffer.
        def written(outcome: Outcome, counters: mutable view[i64]) -> void can[Abort.Panic]:
            requires counters.len == Counters
            counters[0] <- outcome.spent
            counters[1] <- outcome.attempts
            counters[2] <- outcome.accepted

include "./routes.elisa.inc"

module PackedExperts:
    public:
        const Columns: usize = 4

        # Libraries are NUL-terminated paths laid end to end. Each expert has four columns: the
        # end of its path, its input and output types and its cost. The experts borrow their
        # paths from `paths`.
        def unpacked(paths: view[u8], columns: view[i64]) -> darray[Expert] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise EpisodeError.InvalidContract if columns.len % Columns != 0
            for row in 0..<(columns.len / Columns) |first: mutable i64 = 0, experts: mutable darray[Expert] = []| -> experts:
                first <- |experts|
                    row_columns: view[i64] = columns[Columns * row:Columns * (row + 1)]
                    limit: i64 = row_columns[0]
                    raise EpisodeError.InvalidContract if limit <= first or limit.usize() > paths.len or paths[limit - 1] != 0 or paths[first] == 0
                    expert: Expert =
                        library: cstr = (&paths[first]).cast[cstr] can Unsafe.PointerCast
                        Expert{library: library, input_type: row_columns[1], output_type: row_columns[2], cost: row_columns[3]}
                    experts.push(expert)
                    limit

module Native:
    private:
        enum Failure:
            None
            Unavailable
            InvalidResponse
            InvalidObservation
            ResourceLimit

        # Symbols remain valid until ResidentLibraries::settled ends the call.
        struct Loaded:
            handle: void&
            step: void&

        def load(path: cstr, symbol: cstr) -> Loaded? can[Abort.Panic, Memory.Allocate]:
            if (ResidentLibraries::opened(path) can Global{Read,Write}) is handle:
                if lookup_symbol(handle, symbol) is step:
                    return Loaded{handle: handle, step: step}
            null

        # A step as its library exports it, bound when the library loads: one message
        # (`nca_step_v1`), ordered ports (`nca_step_v2`) or ports with slot calls (`nca_step_v3`).
        enum BoundStep:
            Message(entry: void&)
            Ports(entry: void&)
            Slots(entry: void&)

        # The step a route's table names by its contract version, or none where the
        # library does not export it.
        def bound_step(path: cstr, version: i32) -> BoundStep? can[Abort.Panic, Memory.Allocate]:
            if version == 1:
                if (load(path, "nca_step_v1") can Global{Read,Write}) is message:
                    return BoundStep.Message(message.step)
            elif version == 2:
                if (load(path, "nca_step_v2") can Global{Read,Write}) is ported:
                    return BoundStep.Ports(ported.step)
            elif version == 3:
                if (load(path, "nca_step_v3") can Global{Read,Write}) is slotted:
                    return BoundStep.Slots(slotted.step)
            null

        # Only the fitted ABI accepts a parameter span. Even an empty span
        # selects that ABI and borrows its backing for this call.
        enum ExpertStep:
            Plain(entry: void&)
            Fitted(entry: void&, parameters: view[u8])

        def load_step(path: cstr, parameters: view[u8]? = null) -> ExpertStep? can[Abort.Panic, Memory.Allocate]:
            if parameters is fitted:
                if (load(path, "nca_fitted_step_v1") can Global{Read,Write}) is implementation:
                    return ExpertStep.Fitted(implementation.step, fitted)
            elif (load(path, "nca_step_v1") can Global{Read,Write}) is implementation:
                return ExpertStep.Plain(implementation.step)
            null

        # End a call that loaded libraries, closing those past the resident limit.
        def settled() -> bool can[Abort.Panic, Memory.Allocate]:
            ResidentLibraries::settled() can Global{Read,Write}

        # Counts stay where a double still holds every integer, so sums of rewards count exactly.
        const LargestExactCount: i64 = 9007199254740991

        # Rewards are -1 where none was observed, else between nought and one; each expert's
        # evidence has room for one more confirmation per observation.
        def check_evidence(confirmed: view[i64], paid: view[f64], experts: usize, feedback: view[f64]) -> void error[EpisodeError] can[Abort.Panic]:
            for reward in feedback:
                raise EpisodeError.InvalidObservation if not (reward == -1.0 or (reward >= 0.0 and reward <= 1.0))
            raise EpisodeError.InvalidContract if confirmed.len != experts or paid.len != experts
            for index, count in confirmed.enumerate():
                raise EpisodeError.InvalidContract if:
                    count < 0 or count > LargestExactCount - feedback.len.i64()
                    not (paid[index] >= 0.0 and paid[index] <= count.f64())

        # Packed values end where `ends` says, each after the one before and none empty.
        def check_packed(payload: view[u8], ends: view[i64]) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidObservation if (ends[ends.len - 1] if ends.len > 0 else 0) != payload.len.i64()
            for stop in ends |start: mutable i64 = 0|:
                raise EpisodeError.InvalidObservation if stop <= start or stop.usize() > payload.len
                start <- stop

        def reliability(confirmed: i64, paid: f64) -> f64:
            (paid + 1.0) / (confirmed.f64() + 1.0)

        def applicable(expert: Expert, episode: Episode) -> bool:
            expert.input_type == episode.input_type and expert.output_type == episode.output_type

        def select_expert(experts: darray[Expert]&, confirmed: view[i64], paid: view[f64], episode: Episode, remaining: i64) -> i64 can[Abort.Panic]:
            requires remaining >= 0
            for expert in experts |position: mutable i64 = 0, selected: mutable i64 = -1, best: mutable f64 = -1.0| -> selected:
                if applicable(expert, episode) and expert.cost <= remaining:
                    score: f64 = reliability(confirmed[position], paid[position]) / expert.cost.f64()
                    if score > best:
                        selected <- position
                        best <- score
                position <- position + 1

        struct Reply:
            length: i64
            confidence: f64

        # ABI 1 borrows the caller's existing spans for one step. Addresses
        # must remain valid even for empty spans. Only the output span may change.
        @inline(always)
        def unary_step(entry: void&, message: view[u8], previous: u8&, prior_length: usize, output: mutable view[u8], offset: usize, capacity: usize) -> Reply can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires capacity > 0 and message.len > 0
            requires offset <= output.len and capacity <= output.len - offset
            confidence: mutable f64 = 0.0
            written: i64 = entry.call_as[fn(u8&, usize, u8&, usize, mutable u8&, usize, mutable f64&) -> i64](&message[0], message.len, previous, prior_length, &output[offset], capacity, &confidence) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
            Reply{length: written if written >= 0 and written.usize() <= capacity else -1, confidence: confidence}

        @inline(always)
        def invoke(expert: ExpertStep, carry: view[u8], message: view[u8], storage: mutable view[u8], offset: usize, capacity: usize, prior: usize, prior_length: usize) -> Reply can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires message.len > 0
            requires capacity > 0
            requires offset <= storage.len and capacity <= storage.len - offset
            requires prior <= offset and prior_length <= offset - prior
            previous: u8& =
                if prior_length > 0:
                    &storage[prior]
                elif carry.len > 0:
                    &carry[0]
                else:
                    &message[0]
            size: usize = prior_length if prior_length > 0 else carry.len
            match expert:
                ExpertStep.Plain(entry):
                    unary_step(entry, message, previous, size, storage, offset, capacity)
                ExpertStep.Fitted(entry, fitted):
                    chance: mutable f64 = 0.0
                    length: i64 = |storage, chance|
                        # A fitted step takes its parameters first; empty ones point at the message.
                        parameter_bytes: u8& = &fitted[0] if fitted.len > 0 else &message[0]
                        entry.call_as[fn(u8&, usize, u8&, usize, u8&, usize, mutable u8&, usize, mutable f64&) -> i64](parameter_bytes, fitted.len, &message[0], message.len, previous, size, &storage[offset], capacity, &chance) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                    Reply{length: length if length >= 0 and length.usize() <= capacity else -1, confidence: chance}

        struct Traversal:
            cost: i64
            calls: i64
            choice: i64
            length: i64
            failure: Failure

        # An empty path here denotes one dynamically selected expert. Unreachable
        # plans are rejected by the caller before any library is opened.
        def traverse(carry: view[u8], experts: darray[Expert]&, loaded: mutable view[ExpertStep?], counts: view[i64], rewards: view[f64], path: view[i64], first: i64, threshold: f64, observation: view[u8], prior: usize, prior_length: usize, offset: usize, capacity: usize, output: mutable view[u8], scratch: mutable view[u8], alternate: mutable view[u8]) -> Traversal can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires first >= 0
            requires capacity > 0
            # An empty observation, a window or prior value outside the output, or missing
            # intermediate storage is reported instead of trusted.
            rejected: Traversal = Traversal{cost: 0, calls: 0, choice: -1, length: 0, failure: Failure.InvalidObservation}
            return rejected if observation.len == 0 or prior > offset or prior_length > offset - prior or offset > output.len or capacity > output.len - offset
            return rejected if (path.len >= 2 and scratch.len == 0) or (path.len >= 3 and alternate.len != scratch.len)
            hops: usize = path.len if path.len > 0 else 1
            for hop in 0..<hops |loaded, output, scratch, alternate, size: mutable usize = 0, score: mutable f64 = 1.0, cost: mutable i64 = 0, calls: mutable i64 = 0, choice: mutable i64 = -1, length: mutable i64 = 0, failure: mutable Failure = Failure.None| -> Traversal{cost: cost, calls: calls, choice: choice, length: length, failure: failure}:
                index: usize = first.usize() if hop == 0 else path[hop].usize()
                if loaded[index] == null:
                    loaded[index] <- load_step(experts[index].library) can Global{Read,Write}
                if loaded[index] is expert:
                    final: bool = hop + 1 == hops
                    # Two reusable spans suffice at arbitrary depth. Only the
                    # final expert sees previous goal values and writes an answer.
                    reply: Reply =
                        message: view[u8] =
                            if hop == 0:
                                observation
                            elif hop % 2 == 1:
                                scratch[0:size]
                            else:
                                alternate[0:size]
                        if message.len == 0:
                            Reply{length: -1, confidence: 0.0}
                        elif final:
                            invoke(expert, carry, message, output, offset, capacity, prior, prior_length)
                        elif hop % 2 == 0:
                            invoke(expert, message[0:0], message, scratch, 0, scratch.len, 0, 0)
                        else:
                            invoke(expert, message[0:0], message, alternate, 0, alternate.len, 0, 0)
                    if reply.length < 0 or not (reply.confidence >= 0.0 and reply.confidence <= 1.0):
                        failure <- Failure.InvalidResponse
                        break
                    cost += experts[index].cost
                    calls += 1
                    choice <- index.i64()
                    score <- score * (reliability(counts[index], rewards[index]) * reply.confidence)
                    break if reply.length == 0 or score < threshold
                    size <- reply.length.usize()
                    length <- reply.length if final
                else:
                    failure <- Failure.Unavailable
                    break

    public:
        def run(experts: darray[Expert], confirmed: mutable view[i64], paid: mutable view[f64], episode: Episode, observations: darray[darray[u8]], payload: view[u8], ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            execute(false, episode.capacity, experts, confirmed, paid, episode, observations, payload, ends, feedback, output, lengths, choices) can Global{Read,Write}

        def execute(minimum_cost: bool, intermediate_capacity: i64, experts: darray[Expert], confirmed: mutable view[i64], paid: mutable view[f64], episode: Episode, observations: darray[darray[u8]], payload: view[u8], ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            state: mutable i64[1] = []
            carry: mutable u8[1] = []
            advance(state[0:0], carry[0:0], minimum_cost, intermediate_capacity, experts, confirmed, paid, episode, observations, payload, ends, feedback, output, lengths, choices) can Global{Read,Write}

        def advance(state: mutable view[i64], carry: mutable view[u8], minimum_cost: bool, intermediate_capacity: i64, experts: darray[Expert], confirmed: mutable view[i64], paid: mutable view[f64], episode: Episode, observations: darray[darray[u8]], payload: view[u8], ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            advance_selected(state, carry, minimum_cost, false, ends[0:0], ends[0:0], intermediate_capacity, experts, confirmed, paid, episode, observations, payload, ends, feedback, output, lengths, choices) can Global{Read,Write}

        def advance_witness(state: mutable view[i64], carry: mutable view[u8], given: view[i64], witness: view[i64], intermediate_capacity: i64, experts: darray[Expert], confirmed: mutable view[i64], paid: mutable view[f64], episode: Episode, observations: darray[darray[u8]], payload: view[u8], ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            advance_selected(state, carry, false, true, given, witness, intermediate_capacity, experts, confirmed, paid, episode, observations, payload, ends, feedback, output, lengths, choices) can Global{Read,Write}

        # Validate all global boundaries before opening an expert or writing
        # evidence. Each batch borrows its original offsets without rebasing.
        def advance_batches(given: view[i64], witness: view[i64], intermediate_capacity: i64, experts: darray[Expert], confirmed: mutable view[i64], paid: mutable view[f64], episode: Episode, payload: view[u8], ends: view[i64], batch_ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64], counters: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if counters.len % 3 != 0 or counters.len / 3 != batch_ends.len or episode.capacity <= 0
            try check_packed(payload, ends)
            raise EpisodeError.InvalidObservation if (batch_ends[batch_ends.len - 1] if batch_ends.len > 0 else 0) != ends.len.i64()
            for stop in batch_ends |previous: mutable i64 = 0|:
                raise EpisodeError.InvalidObservation if stop <= previous or stop.usize() > ends.len
                previous <- stop
            capacity: usize = episode.capacity.usize()
            raise EpisodeError.InvalidObservation if feedback.len != ends.len or lengths.len != ends.len or choices.len != ends.len or ends.len > output.len / capacity or output.len != ends.len * capacity
            for batch, stop in batch_ends.enumerate() |confirmed, paid, output, lengths, choices, counters, first: mutable usize = 0|:
                region batch_scratch:
                    last: usize = stop.usize()
                    state: mutable i64[1] = []
                    carry: mutable u8[1] = []
                    can ObservationSource with PackedObservations(payload, ends, first):
                        outcome: Outcome = try advance_borrowed(state[0:0], carry[0:0], false, true, given, witness, intermediate_capacity, experts, confirmed, paid, episode, feedback[first:last], output[first * capacity:last * capacity], lengths[first:last], choices[first:last]) can Global{Read,Write}
                        Outcomes::written(outcome, counters[3 * batch:3 * batch + 3])
                    first <- last

    private:
        effect ObservationSource:
            def observation(position: usize) -> view[u8]

        handler static PackedObservations(payload: view[u8], ends: view[i64], first: usize) for ObservationSource:
            def observation(position: usize) -> view[u8]:
                index: usize = first + position
                start: usize = ends[index - 1].usize() if index > 0 else 0
                payload[start:ends[index].usize()]

        handler static SeparateObservations(messages: view[darray[u8]]) for ObservationSource:
            def observation(position: usize) -> view[u8]:
                messages[position][:]

        def advance_selected(state: mutable view[i64], carry: mutable view[u8], minimum_cost: bool, from_witness: bool, given: view[i64], witness: view[i64], intermediate_capacity: i64, experts: darray[Expert], confirmed: mutable view[i64], paid: mutable view[f64], episode: Episode, observations: darray[darray[u8]], payload: view[u8], ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidObservation if observations.count != 0 and ends.len != 0
            try check_packed(payload, ends)
            raise EpisodeError.InvalidObservation if feedback.len != observations.count + ends.len
            if ends.len > 0:
                can ObservationSource with PackedObservations(payload, ends, 0):
                    return try advance_borrowed(state, carry, minimum_cost, from_witness, given, witness, intermediate_capacity, experts, confirmed, paid, episode, feedback, output, lengths, choices) can Global{Read,Write}
            for observation in observations:
                raise EpisodeError.InvalidObservation if observation.count == 0
            can ObservationSource with SeparateObservations(observations[:]):
                return try advance_borrowed(state, carry, minimum_cost, from_witness, given, witness, intermediate_capacity, experts, confirmed, paid, episode, feedback, output, lengths, choices) can Global{Read,Write}

        # Empty buffers denote an independent batch. A stream keeps its cumulative
        # spend and the length of the last accepted value in the two state cells.
        def advance_borrowed(state: mutable view[i64], carry: mutable view[u8], minimum_cost: bool, from_witness: bool, given: view[i64], witness: view[i64], intermediate_capacity: i64, experts: darray[Expert], confirmed: mutable view[i64], paid: mutable view[f64], episode: Episode, feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[ObservationSource, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if state.len != 0 and state.len != 2
            if state.len == 2:
                raise EpisodeError.InvalidContract if:
                    carry.len.i64() != episode.capacity
                    state[0] < 0 or state[0] > episode.budget
                    state[1] < 0 or state[1].usize() > carry.len
            raise EpisodeError.InvalidContract if:
                episode.capacity <= 0 or intermediate_capacity <= 0
                not (episode.confidence >= 0.0 and episode.confidence <= 1.0)
            raise EpisodeError.InvalidObservation if feedback.len > output.len / episode.capacity.usize() or choices.len != feedback.len or lengths.len != feedback.len
            try check_evidence(confirmed, paid, experts.count, feedback)
            route: Route =
                if from_witness:
                    try Routes::from_witness(experts, episode.input_type, episode.output_type, episode.budget, given, witness)
                elif minimum_cost:
                    try Routes::minimum(experts, episode.input_type, episode.output_type, episode.budget)
                else:
                    try Routes::validate(experts, episode.input_type, episode.output_type, episode.budget)
                    Route{cost: 0, indices: []}
            # Endpoint feedback does not identify the responsible intermediate expert.
            if route.indices.count > 1 or (from_witness and route.cost == 0 and route.indices.count == 0):
                for reward in feedback:
                    raise EpisodeError.InvalidObservation if reward >= 0.0
            # Publish evidence only after the whole episode succeeds. Output buffers
            # are scratch until then. Keep integer counts exact in the f64 posterior.
            counts: mutable darray[i64] = [count for count in confirmed]
            rewards: mutable darray[f64] = [reward for reward in paid]
            outcome, last, size =
                spent, attempts, accepted, last, size, failed, released =
                    scratch: mutable darray[u8] = [0 for _ in 0..<(intermediate_capacity if route.indices.count > 1 else 0)]
                    alternate: mutable darray[u8] = [0 for _ in 0..<(intermediate_capacity if route.indices.count > 2 else 0)]
                    loaded: mutable darray[ExpertStep?] = [null for _ in 0..<experts.count]
                    spent, attempts, accepted, last, size, failed =
                        retained: usize = state[1].usize() if state.len == 2 else 0
                        remaining: i64 = episode.budget - state[0] if state.len == 2 else episode.budget
                        for position in 0..<feedback.len |counts, rewards, loaded, lengths, choices, output, scratch, alternate, previous: mutable usize = 0, previous_length: mutable usize = 0, spent: mutable i64 = 0, attempts: mutable i64 = 0, accepted: mutable i64 = 0, failed: mutable Failure = Failure.None| -> (spent, attempts, accepted, previous, previous_length, failed):
                            lengths[position] <- 0
                            choices[position] <- -1
                            continue if route.cost < 0 or route.cost > remaining - spent
                            offset: usize = position * episode.capacity.usize()
                            observation: view[u8] = ObservationSource.observation(position)
                            if from_witness and route.indices.count == 0:
                                if observation.len > episode.capacity.usize():
                                    failed <- Failure.InvalidResponse
                                    break
                                for index, byte in observation.enumerate() |output|:
                                    output[offset + index] <- byte
                                lengths[position] <- observation.len.i64()
                                previous <- offset
                                previous_length <- observation.len
                                accepted += 1
                                continue
                            selected: Traversal? = |loaded, output, scratch, alternate|
                                first: i64 =
                                    if minimum_cost or from_witness:
                                        route.indices[0]
                                    else:
                                        select_expert(experts, counts[0:counts.count], rewards[0:rewards.count], episode, remaining - spent)
                                if first >= 0:
                                    traverse(carry[0:retained], experts, loaded[0:loaded.count], counts[0:counts.count], rewards[0:rewards.count], route.indices[0:route.indices.count], first, episode.confidence, observation, previous, previous_length, offset, episode.capacity.usize(), output, scratch[0:scratch.count], alternate[0:alternate.count]) can Global{Read,Write}
                                else:
                                    null
                            if selected is result:
                                failed <- result.failure
                                break if failed != Failure.None
                                spent += result.cost
                                attempts += result.calls
                                choices[position] <- result.choice
                                if result.length > 0:
                                    lengths[position] <- result.length
                                    previous <- offset
                                    previous_length <- result.length.usize()
                                    accepted += 1
                                    if feedback[position] >= 0.0:
                                        counts[result.choice] <- counts[result.choice] + 1
                                        rewards[result.choice] <- rewards[result.choice] + feedback[position]
                    (spent, attempts, accepted, last, size, failed, settled() can Global{Read,Write})
                raise EpisodeError.Unavailable if failed == Failure.Unavailable
                raise EpisodeError.InvalidResponse if failed == Failure.InvalidResponse
                raise EpisodeError.InvalidObservation if failed == Failure.InvalidObservation
                raise EpisodeError.ReleaseFailed if not released
                (Outcome{spent: spent, attempts: attempts, accepted: accepted}, last, size)
            if state.len == 2:
                state[0] <- state[0] + outcome.spent
                if size > 0:
                    state[1] <- size.i64()
                    for byte in output[last:last + size] |carry, cursor: mutable usize = 0|:
                        carry[cursor] <- byte
                        cursor += 1
            for index in 0..<experts.count |confirmed, paid|:
                confirmed[index] <- counts[index]
                paid[index] <- rewards[index]
            outcome

include "./graph_execution.elisa.inc"
