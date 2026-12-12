extern exp(x: f64) -> f64
extern sqrt(x: f64) -> f64

@intrinsic("elisa.f64_from_bits")
extern f64_from_bits(bits: u64) -> f64

# Each observation asks its experts in the order their keys give (§83.1):
# the likeliest for its cost first, until one is believed enough.
struct Routing:
    input_type: i64
    output_type: i64
    budget: i64
    # A cap on what one observation may spend, or -1 for none.
    step_budget: i64
    confidence: f64
    capacity: i64
    sharpness: f64
    width: i64
    # The most experts asked for one observation, or -1 for all.
    offered: i64

extend Native:
    private:
        struct RoutedExpert:
            library: cstr
            input_type: i64
            output_type: i64
            cost: i64

        # Libraries are NUL-terminated paths laid end to end; each expert has
        # four columns: the end of its path, its input and output types, its cost.
        def routed_experts(paths: view[u8], columns: view[i64]) -> darray[RoutedExpert] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise EpisodeError.InvalidContract if columns.len % 4 != 0
            for row in 0..<(columns.len / 4) |first: mutable i64 = 0, experts: mutable darray[RoutedExpert] = []| -> experts:
                first <- |experts|
                    limit: i64 = columns[4 * row]
                    raise EpisodeError.InvalidContract if limit <= first or limit.usize() > paths.len or paths[limit - 1] != 0 or paths[first] == 0
                    raise EpisodeError.InvalidContract if columns[4 * row + 3] <= 0
                    expert: RoutedExpert =
                        library: cstr = (&paths[first]).cast[cstr] can Unsafe.PointerCast
                        RoutedExpert{library: library, input_type: columns[4 * row + 1], output_type: columns[4 * row + 2], cost: columns[4 * row + 3]}
                    experts.push(expert)
                    limit

        struct Urgent:
            urgency: f64
            index: i64

        # Ties keep registration order, as a stable sort by urgency would.
        def ahead(left: Urgent, right: Urgent) -> bool:
            left.urgency > right.urgency or (left.urgency == right.urgency and left.index < right.index)

        # Restore the queue order below `start` among the first `size` entries.
        def sift(queue: mutable view[Urgent], start: usize, size: usize) -> void can[Abort.Panic]:
            requires start < size and size <= queue.len
            _ =
                while child < size |queue, place: mutable usize = start, child: mutable usize = 2 * start + 1| -> place:
                    larger: usize = child + 1 if child + 1 < size and ahead(queue[child + 1], queue[child]) else child
                    break if not ahead(queue[larger], queue[place])
                    moved: Urgent = queue[place]
                    queue[place] <- queue[larger]
                    queue[larger] <- moved
                    place <- larger
                    child <- 2 * larger + 1

        def heapify(queue: mutable view[Urgent], size: usize) -> void can[Abort.Panic]:
            requires size <= queue.len
            for step in 0..<(size / 2) |queue|:
                sift(queue, size / 2 - 1 - step, size)

        def little_endian(bytes: view[u8]) -> f64 can[Abort.Panic]:
            requires bytes.len == 8
            bits: u64 =
                for byte, value in bytes.enumerate() |bits: mutable u64 = 0| -> bits:
                    bits <- bits | (value.u64() << (8 * byte).u64())
            f64_from_bits(bits)

        def length_of(vector: view[f64]) -> f64:
            squares: f64 =
                for value in vector |squares: mutable f64 = 0.0| -> squares:
                    squares += value * value
            sqrt(squares)

        def finite(value: f64) -> bool:
            value - value == 0.0

        # Every expert's weight for a description: exp(sharpness (cos − 1)) summed
        # over its keys, exp(−2 sharpness) for an expert without one. Dividing by
        # the total and by the cost keeps the order, so the weights order directly.
        def weigh(keys: view[f64], owners: view[i64], norms: view[f64], keyed: view[bool], applicable: view[bool], description: view[f64], sharpness: f64, weights: mutable view[f64]) -> void can[Abort.Panic]:
            requires keys.len == owners.len * description.len
            requires norms.len == owners.len and keyed.len == applicable.len and weights.len == applicable.len
            length: f64 = length_of(description)
            for index, fits in applicable.enumerate() |weights|:
                weights[index] <- exp(-2.0 * sharpness) if fits and not keyed[index] else 0.0
            for row, owner in owners.enumerate() |weights|:
                if applicable[owner]:
                    cosine: f64 =
                        dot: f64 =
                            first: usize = row * description.len
                            for place, value in keys[first:first + description.len].enumerate() |dot: mutable f64 = 0.0| -> dot:
                                dot += value * description[place]
                        dot / (norms[row] * length) if norms[row] > 0.0 and length > 0.0 else 0.0
                    weights[owner] += exp(sharpness * (cosine - 1.0))

        def check_routing(experts: darray[RoutedExpert]&, keys: view[f64], owners: view[i64], confirmed: view[i64], paid: view[f64], routing: Routing, payload: view[u8], ends: view[i64], feedback: view[f64], output: usize, lengths: usize, choices: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if routing.capacity <= 0 or routing.budget < 0 or routing.step_budget < -1
            raise EpisodeError.InvalidContract if not (routing.confidence >= 0.0 and routing.confidence <= 1.0)
            raise EpisodeError.InvalidContract if not (routing.sharpness > 0.0 and finite(routing.sharpness))
            # A description of `width` doubles takes 8 bytes for each.
            raise EpisodeError.InvalidContract if routing.width <= 0 or routing.width > 9223372036854775807 / 8 or (routing.offered < 1 and routing.offered != -1)
            raise EpisodeError.InvalidContract if keys.len % routing.width.usize() != 0 or keys.len / routing.width.usize() != owners.len
            for owner in owners:
                raise EpisodeError.InvalidContract if owner < 0 or owner.usize() >= experts.count
            for value in keys:
                raise EpisodeError.InvalidContract if not finite(value)
            try check_evidence(confirmed, paid, experts.count, feedback)
            raise EpisodeError.InvalidObservation if ends.len == 0 and payload.len != 0
            raise EpisodeError.InvalidObservation if ends.len > 0 and ends[ends.len - 1] != payload.len.i64()
            for stop in ends |start: mutable i64 = 0|:
                raise EpisodeError.InvalidObservation if stop <= start or stop.usize() > payload.len
                start <- stop
            raise EpisodeError.InvalidObservation if feedback.len != ends.len or lengths != ends.len or choices != ends.len
            raise EpisodeError.InvalidObservation if ends.len > output / routing.capacity.usize()

        # Ask the waiting experts, likeliest for their cost first, until one is
        # believed enough, the offer runs out or the next would pass a budget.
        def ask_in_turn(experts: darray[RoutedExpert]&, loaded: mutable view[Loaded?], counts: view[i64], rewards: view[f64], queue: mutable view[Urgent], waiting: usize, routing: Routing, remaining: i64, observation: view[u8], previous: usize, previous_length: usize, offset: usize, output: mutable view[u8]) -> Traversal can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires waiting <= queue.len
            limit: usize = waiting if routing.offered < 0 else routing.offered.usize()
            while asked < limit and size > 0 |loaded, queue, output, asked: mutable usize = 0, size: mutable usize = waiting, cost: mutable i64 = 0, calls: mutable i64 = 0, choice: mutable i64 = -1, length: mutable i64 = 0, failure: mutable Failure = Failure.None| -> Traversal{cost: cost, calls: calls, choice: choice, length: length, failure: failure}:
                index: usize = queue[0].index.usize()
                size -= 1
                queue[0] <- queue[size]
                if size > 0:
                    sift(queue, 0, size)
                price: i64 = experts[index].cost
                break if price > remaining - cost or (routing.step_budget >= 0 and price > routing.step_budget - cost)
                if loaded[index] == null:
                    loaded[index] <- load(experts[index].library)
                if loaded[index] is expert:
                    given, believed =
                        reply: Reply = invoke(expert, observation[0:0], observation, output, offset, routing.capacity.usize(), previous, previous_length)
                        valid: bool = reply.length >= 0 and reply.confidence >= 0.0 and reply.confidence <= 1.0
                        (reply.length if valid else -1, reliability(counts[index], rewards[index]) * reply.confidence if valid else 0.0)
                    if given < 0:
                        failure <- Failure.InvalidResponse
                        break
                    cost += price
                    calls += 1
                    asked += 1
                    choice <- index.i64()
                    if given > 0 and believed >= routing.confidence:
                        length <- given
                        break
                else:
                    failure <- Failure.Unavailable
                    break

    public:
        def run_routed(paths: view[u8], columns: view[i64], describer: view[u8], keys: view[f64], owners: view[i64], confirmed: mutable view[i64], paid: mutable view[f64], routing: Routing, payload: view[u8], ends: view[i64], feedback: view[f64], output: mutable view[u8], lengths: mutable view[i64], choices: mutable view[i64]) -> Outcome error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if describer.len < 2 or describer[describer.len - 1] != 0 or describer[0] == 0
            experts: darray[RoutedExpert] = try routed_experts(paths, columns)
            try check_routing(experts, keys, owners, confirmed, paid, routing, payload, ends, feedback, output.len, lengths.len, choices.len)
            norms: darray[f64] = [length_of(keys[row * routing.width.usize():(row + 1) * routing.width.usize()]) for row in 0..<owners.len]
            keyed: darray[bool] =
                for owner in owners |keyed: mutable darray[bool] = [false for _ in experts]| -> keyed:
                    keyed[owner] <- true
            applicable: darray[bool] = [expert.input_type == routing.input_type and expert.output_type == routing.output_type for expert in experts]
            # Publish evidence only after the whole batch succeeds.
            counts: mutable darray[i64] = [count for count in confirmed]
            rewards: mutable darray[f64] = [reward for reward in paid]
            outcome: Outcome = |counts, rewards, output, lengths, choices|
                describing: Loaded =
                    library: cstr = (&describer[0]).cast[cstr] can Unsafe.PointerCast
                    if load(library) is describing:
                        describing
                    else:
                        raise EpisodeError.Unavailable
                loaded: mutable darray[Loaded?] = [null for _ in experts]
                spent, attempts, accepted, failed =
                    description: mutable darray[u8] = [0 for _ in 0..<(8 * routing.width)]
                    values: mutable darray[f64] = [0.0 for _ in 0..<routing.width]
                    weights: mutable darray[f64] = [0.0 for _ in experts]
                    queue: mutable darray[Urgent] = [Urgent{urgency: 0.0, index: 0} for _ in experts]
                    for position in 0..<feedback.len |counts, rewards, loaded, output, lengths, choices, description, values, weights, queue, previous: mutable usize = 0, previous_length: mutable usize = 0, spent: mutable i64 = 0, attempts: mutable i64 = 0, accepted: mutable i64 = 0, failed: mutable Failure = Failure.None| -> (spent, attempts, accepted, failed):
                        lengths[position] <- 0
                        choices[position] <- -1
                        observation: view[u8] =
                            start: usize = ends[position - 1].usize() if position > 0 else 0
                            payload[start:ends[position].usize()]
                        # A description must fill its width with finite numbers.
                        failed <- |description, values|
                            described: bool =
                                filled: bool = invoke(describing, observation[0:0], observation, description[0:description.count], 0, description.count, 0, 0).length == description.count.i64()
                                for place in 0..<values.count |values, described: mutable bool = filled| -> described:
                                    values[place] <- little_endian(description[8 * place:8 * place + 8])
                                    described <- described and finite(values[place])
                            Failure.None if described else Failure.InvalidResponse
                        break if failed != Failure.None
                        weigh(keys, owners, norms[0:norms.count], keyed[0:keyed.count], applicable[0:applicable.count], values[0:values.count], routing.sharpness, weights[0:weights.count])
                        result: Traversal = |queue, loaded, output|
                            waiting: usize =
                                for index, fits in applicable.enumerate() |queue, waiting: mutable usize = 0| -> waiting:
                                    if fits:
                                        queue[waiting] <- Urgent{urgency: weights[index] / experts[index].cost.f64(), index: index.i64()}
                                        waiting += 1
                            heapify(queue[0:queue.count], waiting)
                            ask_in_turn(experts, loaded[0:loaded.count], counts[0:counts.count], rewards[0:rewards.count], queue[0:queue.count], waiting, routing, routing.budget - spent, observation, previous, previous_length, position * routing.capacity.usize(), output)
                        failed <- result.failure
                        break if failed != Failure.None
                        spent += result.cost
                        attempts += result.calls
                        choices[position] <- result.choice
                        if result.length > 0:
                            lengths[position] <- result.length
                            previous <- position * routing.capacity.usize()
                            previous_length <- result.length.usize()
                            accepted += 1
                            if feedback[position] >= 0.0:
                                counts[result.choice] <- counts[result.choice] + 1
                                rewards[result.choice] <- rewards[result.choice] + feedback[position]
                released: bool =
                    for entry in loaded |released: mutable bool = close_library(describing.handle) == 0| -> released:
                        if entry is expert:
                            released <- false if close_library(expert.handle) != 0
                raise EpisodeError.Unavailable if failed == Failure.Unavailable
                raise EpisodeError.InvalidResponse if failed == Failure.InvalidResponse
                if released:
                    Outcome{spent: spent, attempts: attempts, accepted: accepted}
                else:
                    raise EpisodeError.ReleaseFailed
            for index in 0..<experts.count |confirmed, paid|:
                confirmed[index] <- counts[index]
                paid[index] <- rewards[index]
            outcome
