# Each registration is a vertex. An edge to the next expert exists exactly
# when its input identifier matches this vertex's output. Prices are positive.
struct Route:
    cost: i64
    indices: darray[i64]

module Routes:
    private:
        def nearest(distance: view[i64], settled: view[bool]) -> i64 can[Abort.Panic]:
            requires distance.len == settled.len
            ensure result < distance.len.i64()
            for index, cost in distance.enumerate() |best: mutable i64 = -1| -> best:
                invariant best < distance.len.i64()
                if cost >= 0 and not settled[index] and (best < 0 or cost < distance[best]):
                    best <- index.i64()

        def reconstruct(previous: view[i64], last: i64, cost: i64) -> Route can[Memory.Allocate, Abort.Panic]:
            requires last >= 0 and last.usize() < previous.len
            indices: darray[i64] =
                reverse: darray[i64] =
                    while cursor >= 0 |cursor: mutable i64 = last, path: mutable darray[i64] = []| -> path:
                        path.push(cursor)
                        cursor <- previous[cursor]
                [reverse[reverse.count - 1 - index] for index in 0..<reverse.count]
            Route{cost: cost, indices: indices}

    public:
        def validate(experts: darray[Experts::Expert]&, source: i64, target: i64, budget: i64) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if source < 0 or target < 0 or budget < 0
            for expert in experts:
                raise EpisodeError.InvalidContract if expert.cost <= 0 or expert.input_type < 0 or expert.output_type < 0

        # ABI v1 consumes a single typed value. Its projection of a
        # packed witness is one given followed by unary applications.
        def from_witness(experts: darray[Experts::Expert]&, source: i64, target: i64, budget: i64, given: view[i64], witness: view[i64]) -> Route error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try validate(experts, source, target, budget)
            if witness.len == 0:
                return Route{cost: -1, indices: []}
            raise EpisodeError.InvalidContract if given.len == 0 or witness.len < 3 or witness[0] != -1
            raise EpisodeError.UnsupportedWitness if witness[1] != 0
            raise EpisodeError.InvalidContract if witness[2] != given.len.i64() or given.len > witness.len - 3
            for token, code in given.enumerate():
                raise EpisodeError.InvalidContract if code < 0 or witness[3 + token] != code
            raise EpisodeError.InvalidContract if witness.len - given.len == 3 and source != target
            while cursor < witness.len |cursor: mutable usize = given.len + 3, current: mutable i64 = source, cost: mutable i64 = 0, path: mutable darray[i64] = []| -> Route{cost: cost, indices: path}:
                expert: Experts::Expert = |path|
                    raise EpisodeError.InvalidContract if witness.len - cursor < 2
                    origin: i64 = witness[cursor]
                    raise EpisodeError.UnsupportedWitness if origin < 0 or witness[cursor + 1] != 1
                    raise EpisodeError.InvalidContract if:
                        witness.len - cursor < 3 or origin.usize() >= experts.count
                        witness[cursor + 2] != path.count.i64()
                    path.push(origin)
                    experts[origin]
                raise EpisodeError.InvalidContract if expert.input_type != current
                cost <-
                    if cost < 0 or expert.cost > budget - cost:
                        -1
                    else:
                        cost + expert.cost
                cursor += 3
                current <- expert.output_type
                raise EpisodeError.InvalidContract if cursor == witness.len and expert.output_type != target

        # Positive integer prices make settlement final. For equal costs take
        # the earliest final registration, then the earliest predecessor.
        def minimum(experts: darray[Experts::Expert]&, source: i64, target: i64, budget: i64) -> Route error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            try validate(experts, source, target, budget)
            for _ in experts |distance: mutable darray[i64] = [expert.cost if expert.input_type == source and expert.cost <= budget else -1 for expert in experts], settled: mutable darray[bool] = [false for _ in experts], previous: mutable darray[i64] = [-1 for _ in experts]| -> Route{cost: -1, indices: []}:
                current: i64 = nearest(distance[0:distance.count], settled[0:settled.count])
                break if current < 0
                if experts[current].output_type == target:
                    return reconstruct(previous[0:previous.count], current, distance[current])
                settled[current] <- true
                for next in 0..<experts.count |distance, previous|:
                    continue if settled[next] or experts[next].input_type != experts[current].output_type
                    continue if experts[next].cost > budget - distance[current]
                    candidate: i64 = distance[current] + experts[next].cost
                    if distance[next] < 0 or candidate < distance[next] or (candidate == distance[next] and current < previous[next]):
                        distance[next] <- candidate
                        previous[next] <- current
