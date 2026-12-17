# Prefix terms use constructor identifiers with fixed arities. Negative
# tokens -1, -2, ... name variables in first occurrence order per rule.
struct Specialization:
    terms: i64
    records: i64

struct MapLayer:
    depth: i64
    source: i64
    unique: bool
    given: bool

# A zero reached depth certifies absence. The single-source graph
# suffices only through single_depth, even on a positive query.
struct Reachability:
    reached: i64
    single_depth: i64

# On a hit the root pool prefix and completed body cache still
# describe the immediately preceding layer.
struct ReachTrace:
    result: Reachability
    previous: i64
    cached: i64

# Each active scope has a relative term pool in the suffix at base.
struct ReachFrame:
    base: i64
    used: mutable i64
    fuel: i64
    depth: mutable i64
    boundary: mutable i64
    cursor: mutable i64
    stable: mutable bool

struct InstalledGraph:
    vertices: i64
    rules: i64
    ports: i64
    terms: i64
    records: i64
    map_depth: i64
    # Nonnegative counts index the prefix of origins for shallow probes.
    priority_outputs: i64 = -1
    # Offset in inputs of a sole viable final source, if certified.
    final_source: i64 = -1
    source: i64

module Specialize:
    private:
        def equal(left: view[i64], right: view[i64]) -> bool can[Abort.Panic]:
            WordTables::equal(left, right)

        # Each constructor extends the minimum term length by its arity.
        # Checking the remaining capacity before addition also bounds the cursor.
        def end_of(tokens: view[i64], arities: view[i64], start: i64) -> i64 error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidGraph if start < 0 or start.usize() >= tokens.len
            while position < stop |position: mutable usize = start.usize(), stop: mutable usize = start.usize() + 1| -> stop.i64():
                token: i64 = tokens[position]
                position += 1
                if token >= 0:
                    raise PlanningError.InvalidGraph if token.usize() >= arities.len
                    children: i64 = arities[token]
                    raise PlanningError.InvalidGraph if children < 0 or children.usize() > tokens.len - stop
                    stop += children.usize()

        def width_after(pattern: view[i64], bound: i64) -> i64 error[PlanningError] can[Abort.Panic]:
            for token in pattern |count: mutable i64 = bound| -> count:
                if token < 0:
                    raise PlanningError.InvalidGraph if -1 - token > count
                    count += 1 if -1 - token == count

        # The first occurrence binds a whole ground subtree. Later occurrences
        # must match it exactly, including the constructor arities.
        def matches(pattern: view[i64], pool: view[i64], offset: i64, bound: i64, arities: view[i64], bindings: mutable view[i64]) -> bool error[PlanningError] can[Abort.Panic]:
            for token in pattern |position: mutable i64 = offset + 1, count: mutable i64 = bound, bindings| -> position == pool[offset]:
                return false if position >= pool[offset]
                if token >= 0:
                    return false if token != pool[position]
                    position += 1
                else:
                    stop: i64 = try end_of(pool, arities, position)
                    count <- |bindings|
                        index: i64 = 2 * (-1 - token)
                        if index == count:
                            bindings[index] <- position
                            bindings[index + 1] <- stop
                            count + 2
                        else:
                            return false if not equal(pool[bindings[index]:bindings[index + 1]], pool[position:stop])
                            count
                    position <- stop

        # Build in the unused suffix, then either reuse an earlier term or
        # append the new one. Offsets double as breadth-first queue positions.
        def intern(pattern: view[i64], bindings: view[i64], pool: mutable view[i64], used: i64) -> i64 error[PlanningError] can[Abort.Panic]:
            raise PlanningError.ResourceLimit if used.usize() >= pool.len
            stop: i64 =
                for token in pattern |pool, position: mutable i64 = used + 1| -> position:
                    if token >= 0:
                        raise PlanningError.ResourceLimit if position.usize() >= pool.len
                        pool[position] <- token
                        position += 1
                    else:
                        index: i64 = 2 * (-1 - token)
                        for source in bindings[index]..<bindings[index + 1] |pool, position|:
                            raise PlanningError.ResourceLimit if position.usize() >= pool.len
                            pool[position] <- pool[source]
                            position += 1
            pool[used] <- stop
            while offset < used |offset: mutable i64 = 0| -> offset:
                break if equal(pool[offset + 1:pool[offset]], pool[used + 1:stop])
                offset <- pool[offset]

        def seed(goals: view[i64], arities: view[i64], pool: mutable view[i64]) -> i64 error[PlanningError] can[Abort.Panic]:
            for token in goals:
                raise PlanningError.InvalidGraph if token < 0
            while cursor.usize() < goals.len |pool, cursor: mutable i64 = 0, used: mutable i64 = 0| -> used:
                stop: i64 = try end_of(goals, arities, cursor)
                used <- |pool|
                    offset: i64 = try intern(goals[cursor:stop], goals[0:0], pool, used)
                    pool[offset] if offset == used else used
                cursor <- stop

        def ground_output(program: view[i64], arities: view[i64], start: i64, stop: i64, pool: mutable view[i64], used: i64) -> i64 error[PlanningError] can[Abort.Panic]:
            output: i64 = try end_of(program, arities, start)
            raise PlanningError.InvalidGraph if output > stop
            for token in program[start:output]:
                raise PlanningError.InvalidGraph if token < 0
            intern(program[start:output], program[0:0], pool, used)

        # An argument becomes a test as soon as its highest-numbered
        # variable is bound. Stable buckets keep each introducing pattern
        # before its tests and preserve the order of all branching patterns.
        def readiness(pattern: view[i64]) -> i64 can[Abort.Panic]:
            for token in pattern |last: mutable i64 = 0| -> last:
                last <- -token if token < -last

    public:
        # Each rule is an output pattern followed by its dependencies.
        # Records contain rule, target, two offsets per binding, then one
        # term offset per dependency. All buffers must be disjoint.
        def expand(arities: view[i64], program: view[i64], ends: view[i64], goals: view[i64], fuel: i64, pool: mutable view[i64], records: mutable view[i64]) -> Specialization error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if fuel < 0 or (ends[ends.len - 1] if ends.len > 0 else 0) != program.len.i64()
            outputs, widths =
                for stop in ends |start: mutable i64 = 0, outputs: mutable darray[i64] = [], widths: mutable darray[i64] = []| -> (outputs, widths):
                    raise PlanningError.InvalidGraph if stop <= start or stop.usize() > program.len
                    _ = |widths, outputs|
                        output: i64 = try end_of(program, arities, start)
                        raise PlanningError.InvalidGraph if output > stop
                        _ = |widths|
                            width: i64 = try width_after(program[start:output], 0)
                            for token in program[output:stop]:
                                raise PlanningError.InvalidGraph if token < 0 and -1 - token >= width
                            while cursor < stop |cursor: mutable i64 = output|:
                                cursor <- try end_of(program, arities, cursor)
                                raise PlanningError.InvalidGraph if cursor > stop
                            widths.push(2 * width)
                        outputs.push(output)
                    start <- stop
            initial: i64 = try seed(goals, arities, pool)
            bindings: mutable darray[i64] = [0 for _ in 0..<(2 * program.len)]
            for _ in 0..<fuel |pool, records, bindings, head: mutable i64 = 0, used: mutable i64 = initial, written: mutable i64 = 0| -> Specialization{terms: used, records: written}:
                break if head == used
                boundary: i64 = used
                while head < boundary |head, used, pool, records, bindings, written|:
                    for rule in 0..<ends.len |used, pool, records, bindings, written|:
                        continue if not (try matches(program[(ends[rule - 1] if rule > 0 else 0):outputs[rule]], pool, head, 0, arities, bindings[0:bindings.count]))
                        raise PlanningError.ResourceLimit if records.len.i64() - written < 2 + widths[rule]
                        records[written] <- rule.i64()
                        records[written + 1] <- head
                        written += 2
                        for value in bindings[0:widths[rule]] |records, written|:
                            records[written] <- value
                            written += 1
                        while cursor < ends[rule] |cursor: mutable i64 = outputs[rule], used, pool, records, written|:
                            raise PlanningError.ResourceLimit if written.usize() >= records.len
                            stop: i64 = try end_of(program, arities, cursor)
                            records[written] <- |pool, used|
                                offset: i64 = try intern(program[cursor:stop], bindings[0:widths[rule]], pool, used)
                                used <- pool[offset] if offset == used
                                offset
                            written += 1
                            cursor <- stop
                    head <- pool[head]

        # Single scope with ground outputs. Every input must be a given
        # or a registered output. Search their ordered union in binding order.
        # Earlier bindings occupy a prefix, so resuming a frame implicitly
        # discards just the bindings introduced below that frame.
        def join(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], pool: mutable view[i64], records: mutable view[i64]) -> Specialization error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if (ends[ends.len - 1] if ends.len > 0 else 0) != program.len.i64()
            used, targets =
                for stop in ends |start: mutable i64 = 0, used: mutable i64 = try seed(available, arities, pool), pool, targets: mutable darray[i64] = []| -> (used, targets):
                    raise PlanningError.InvalidGraph if stop <= start or stop.usize() > program.len
                    used <- |pool, targets|
                        offset: i64 = try ground_output(program, arities, start, stop, pool, used)
                        targets.push(offset)
                        pool[offset] if offset == used else used
                    start <- stop
            assert(targets.count == ends.len)
            assert(used >= 0 and used.usize() <= pool.len)
            enumerate_inputs(arities, program, ends, targets[0:targets.count], used, used, pool, records)

    private:
        # Only dependencies in the preceding layer can supply a binding.
        # The first layer admits nullary producers alongside the givens.
        def scan(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], fuel: i64, pool: mutable view[i64], records: mutable view[i64], source_head: i64) -> (space: Specialization, first: MapLayer) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if fuel < 0 or (ends[ends.len - 1] if ends.len > 0 else 0) != program.len.i64()
            raise PlanningError.InvalidGraph if source_head < -1 or source_head >= arities.len.i64()
            initial: i64 = try seed(available, arities, pool)
            for layer in 0..<fuel |state: mutable Specialization = Specialization{terms: initial, records: 0}, pool, records| -> (state, MapLayer{depth: 0, source: -1, unique: false, given: false}):
                boundary: i64 = 0 if layer == 0 else state.terms
                assert(state.terms >= 0 and state.terms.usize() <= pool.len and boundary >= 0 and boundary <= state.terms)
                state <- try enumerate_inputs(arities, program, ends, ends[0:0], boundary, state.terms, pool, records)
                # A map needs its source one layer earlier. Inspect only
                # new top-level terms, including givens on layer zero.
                if source_head >= 0 and layer + 1 < fuel:
                    source, unique =
                        while offset < state.terms |offset: mutable i64 = boundary, found: mutable i64 = -1, single: mutable bool = true| -> (found, single):
                            if pool[offset + 1] == source_head:
                                single <- false if found >= 0
                                found <- offset
                            offset <- pool[offset]
                    return (state, MapLayer{depth: layer + 2, source: source, unique: unique, given: source < initial}) if source >= 0
                break if state.terms == boundary

    public:
        def derive(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], fuel: i64, pool: mutable view[i64], records: mutable view[i64], source_head: i64 = -1) -> Specialization error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            state, layer = try scan(arities, program, ends, available, fuel, pool, records, source_head)
            raise PlanningError.RequiresScope if layer.source >= 0
            state

    private:
        # Variables are numbered by first occurrence across the inputs.
        # A fixed catalog supplies targets directly. For forward closure,
        # substitute the complete binding into the output at each leaf.
        def enumerate_inputs(arities: view[i64], program: view[i64], ends: view[i64], targets: view[i64], boundary: i64, initial: i64, pool: mutable view[i64], records: mutable view[i64]) -> Specialization error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            requires boundary >= 0 and boundary <= initial and initial.usize() <= pool.len
            requires targets.len == 0 or targets.len == ends.len
            bindings: mutable darray[i64] = [0 for _ in 0..<(2 * program.len)]
            for rule in 0..<ends.len |used: mutable i64 = initial, pool, records, bindings, written: mutable i64 = 0| -> Specialization{terms: used, records: written}:
                start: i64 = ends[rule - 1] if rule > 0 else 0
                raise PlanningError.InvalidGraph if ends[rule] <= start or ends[rule].usize() > program.len
                output: i64 = try end_of(program, arities, start)
                raise PlanningError.InvalidGraph if output > ends[rule]
                stops, widths =
                    while true |cursor: mutable i64 = output, count: mutable i64 = 0, stops: mutable darray[i64] = [], widths: mutable darray[i64] = []| -> (stops, widths):
                        stops.push(cursor)
                        widths.push(2 * count)
                        break if cursor == ends[rule]
                        cursor <- |count|
                            stop: i64 = try end_of(program, arities, cursor)
                            raise PlanningError.InvalidGraph if stop > ends[rule]
                            count <- try width_after(program[cursor:stop], count)
                            stop
                size: i64 = stops.count.i64() - 1
                for token in program[start:output]:
                    raise PlanningError.InvalidGraph if token < 0 and -1 - token >= widths[size] / 2
                order: darray[i64] =
                    keys: darray[i64] = [readiness(program[stops[i]:stops[i + 1]]) for i in 0..<size]
                    try StableBuckets::order(keys[0:keys.count], widths[size] / 2) else raise PlanningError.InvalidGraph
                choices: mutable darray[i64] = [0 for _ in 0..<size]
                while depth >= 0 |depth: mutable i64 = 0, choices, records, written, bindings, pool, used|:
                    if depth == size:
                        raise PlanningError.ResourceLimit if records.len.i64() - written < 2 + widths[size] + size
                        records[written] <- rule.i64()
                        records[written + 1] <- |pool, used|
                            if targets.len > 0:
                                targets[rule]
                            else:
                                offset: i64 = try intern(program[start:output], bindings[0:widths[size]], pool, used)
                                used <- pool[offset] if offset == used
                                offset
                        written += 2
                        for value in bindings[0:widths[size]] |records, written|:
                            records[written] <- value
                            written += 1
                        for value in choices |records, written|:
                            records[written] <- value
                            written += 1
                        depth <- depth - 1
                    elif choices[order[depth]] == boundary:
                        choices[order[depth]] <- 0
                        depth <- depth - 1
                    elif (try matches(program[stops[order[depth]]:stops[order[depth] + 1]], pool, choices[order[depth]], widths[order[depth]], arities, bindings[0:bindings.count])):
                        depth += 1
                        continue
                    if depth >= 0:
                        choices[order[depth]] <- pool[choices[order[depth]]]

        def intersects(goals: view[i64], arities: view[i64], terms: view[i64]) -> bool error[PlanningError] can[Abort.Panic]:
            while start.usize() < goals.len |start: mutable i64 = 0| -> false:
                stop: i64 = try end_of(goals, arities, start)
                while offset.usize() < terms.len |offset: mutable i64 = 0|:
                    return true if equal(goals[start:stop], terms[offset + 1:terms[offset]])
                    offset <- terms[offset]
                start <- stop

        # Cache each completed body as (end, depth, stable, lifted terms).
        # Its first term is always the lifted singleton given, so it
        # also serves as the source key in the enclosing scope.
        def remember(terms: view[i64], depth: i64, stable: bool, head: i64, cache: mutable view[i64], start: i64) -> i64 error[PlanningError] can[Abort.Panic]:
            requires start >= 0 and depth > 0
            raise PlanningError.ResourceLimit if cache.len.i64() - start < 3
            cache[start + 1] <- depth
            cache[start + 2] <- 1 if stable else 0
            stop: i64 =
                while offset.usize() < terms.len |offset: mutable i64 = 0, used: mutable i64 = start + 3, cache| -> used:
                    end: i64 = terms[offset]
                    raise PlanningError.ResourceLimit if cache.len.i64() - used <= end - offset
                    cache[used] <- used + 1 + (end - offset)
                    cache[used + 1] <- head
                    used <-
                        for token in terms[offset + 1:end] |position: mutable i64 = used + 2, cache| -> position:
                            cache[position] <- token
                            position += 1
                    offset <- end
            cache[start] <- stop
            stop

        def lookup(source: view[i64], depth: i64, cache: view[i64]) -> i64 can[Abort.Panic]:
            while row.usize() < cache.len |row: mutable i64 = 0| -> -1:
                row <-
                    reusable: bool = cache[row + 1] == depth or (cache[row + 2] == 1 and cache[row + 1] < depth)
                    if reusable and equal(source, cache[row + 4:cache[row + 3]]):
                        return row
                    else:
                        cache[row]

        def trace(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], goals: view[i64], fuel: i64, head: i64, pool: mutable view[i64], records: mutable view[i64], cache: mutable view[i64]) -> ReachTrace error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if fuel < 0 or head < 0 or head.usize() >= arities.len or arities[head] != 1
            raise PlanningError.InvalidGraph if (ends[ends.len - 1] if ends.len > 0 else 0) != program.len.i64()
            for token in goals:
                raise PlanningError.InvalidGraph if token < 0
            while cursor.usize() < goals.len |cursor: mutable i64 = 0|:
                cursor <- try end_of(goals, arities, cursor)
            root: ReachFrame = ReachFrame{base: 0, used: try seed(available, arities, pool), fuel: fuel, depth: 0, boundary: 0, cursor: -1, stable: false}
            while true |frame: mutable ReachFrame = root, parents: mutable darray[ReachFrame] = [], saved: mutable i64 = 0, first: mutable i64 = -1, single: mutable i64 = fuel, pool, records, cache| -> ReachTrace{result: Reachability{reached: 0, single_depth: 0}, previous: 0, cached: 0}:
                if frame.depth == frame.fuel or (frame.cursor < 0 and frame.stable):
                    break if parents.count == 0
                    assert(saved >= 0 and frame.depth > 0)
                    saved <- try remember(pool[frame.base:frame.base + frame.used], frame.depth, frame.stable, head, cache, saved)
                    frame <- parents.pop()
                    continue
                if frame.cursor < 0:
                    frame.boundary <- 0 if frame.depth == 0 else frame.used
                    frame.used <- |pool, records|
                        assert(frame.boundary >= 0 and frame.boundary <= frame.used and frame.used.usize() <= pool[frame.base:pool.len].len)
                        step: Specialization = try enumerate_inputs(arities, program, ends, ends[0:0], frame.boundary, frame.used, pool[frame.base:pool.len], records)
                        step.terms
                    # A stationary root is conclusive only if every
                    # reachable body has also reached a fixed point.
                    frame.stable <- frame.used == frame.boundary
                    frame.cursor <- 0
                if frame.cursor == frame.boundary:
                    # A new map result can enable ordinary rules on the next layer.
                    frame.stable <- frame.stable and frame.used == frame.boundary
                    if parents.count == 0 and (try intersects(goals, arities, pool[0:frame.used])):
                        depth: i64 = frame.depth + 1
                        return ReachTrace{result: Reachability{reached: depth, single_depth: single if single < depth else depth}, previous: frame.boundary, cached: saved}
                    frame.depth += 1
                    frame.cursor <- -1
                    continue
                source: i64 = frame.base + frame.cursor
                stop: i64 = pool[source]
                if pool[source + 1] != head:
                    frame.cursor <- stop
                    continue
                # A new source at depth d can change a root map at
                # d + 1. A nested map can affect the suspended root
                # step, whose preceding depth is in the oldest frame.
                if parents.count > 0:
                    single <- parents[0].depth if parents[0].depth < single
                elif first < 0:
                    first <- source
                elif source != first and frame.depth < single:
                    single <- frame.depth
                row: i64 = lookup(pool[source + 1:frame.base + stop], frame.depth, cache[0:saved])
                if row < 0:
                    # Suspend the parent until the singleton scope reaches
                    # the preceding depth. Its storage is reused on return.
                    base: i64 = frame.base + frame.used
                    size: i64 = stop - frame.cursor - 1
                    raise PlanningError.ResourceLimit if pool.len.i64() - base < size
                    pool[base] <- size
                    for index in 1..<size |pool|:
                        pool[base + index] <- pool[source + 1 + index]
                    parents.push(frame)
                    frame <- ReachFrame{base: base, used: size, fuel: frame.depth, depth: 0, boundary: 0, cursor: -1, stable: false}
                else:
                    frame.stable <- false if cache[row + 2] == 0
                    frame.used <-
                        while item < cache[row] |item: mutable i64 = row + 3, used: mutable i64 = frame.used, pool| -> used:
                            used <- |pool|
                                offset: i64 = try intern(cache[item + 1:cache[item]], ends[0:0], pool[frame.base:pool.len], used)
                                pool[frame.base + offset] if offset == used else used
                            item <- cache[item]
                    frame.cursor <- stop

    public:
        # Membership is an upper bound. Ignore positions, prices and
        # source ordering here. Only absence can settle a planning query.
        def coverage(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], goals: view[i64], fuel: i64, head: i64, pool: mutable view[i64], records: mutable view[i64], cache: mutable view[i64]) -> Reachability error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            search: ReachTrace = try trace(arities, program, ends, available, goals, fuel, head, pool, records, cache)
            search.result

        # Request triples are exclusive input and goal ends, then fuel.
        # Result pairs follow request order. All workspaces are reusable
        # across requests. Consume the result only on a successful return.
        def coverage_batch(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], goals: view[i64], requests: view[i64], head: i64, pool: mutable view[i64], records: mutable view[i64], cache: mutable view[i64], result: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidWorkspace if requests.len % 3 != 0 or result.len != 2 * (requests.len / 3)
            count: i64 = requests.len.i64() / 3
            raise PlanningError.InvalidWorkspace if (requests[requests.len - 3] if count > 0 else 0) != available.len.i64()
            raise PlanningError.InvalidWorkspace if (requests[requests.len - 2] if count > 0 else 0) != goals.len.i64()
            for index in 0..<count |start: mutable i64 = 0, first: mutable i64 = 0, pool, records, cache, result| -> count:
                stop: i64 = requests[index * 3]
                last: i64 = requests[index * 3 + 1]
                raise PlanningError.InvalidWorkspace if stop < start or stop.usize() > available.len or last <= first or last.usize() > goals.len
                result[index * 2 + 1] <- |pool, records, cache, result|
                    bounds: Reachability = try coverage(arities, program, ends, available[start:stop], goals[first:last], requests[index * 3 + 2], head, pool, records, cache)
                    result[index * 2] <- bounds.reached
                    bounds.single_depth
                start, first <- stop, last

    private:
        # Append any missing targets only after expansion. They are
        # queryable vertices but never seed derivations.
        def locate(goals: view[i64], arities: view[i64], pool: mutable view[i64], used: i64, identifiers: mutable view[i64]) -> i64 error[PlanningError] can[Abort.Panic]:
            for token in goals:
                raise PlanningError.InvalidGraph if token < 0
            for index in 0..<identifiers.len |cursor: mutable i64 = 0, size: mutable i64 = used, pool, identifiers| -> size:
                cursor <- |identifiers, pool, size|
                    stop: i64 = try end_of(goals, arities, cursor)
                    identifiers[index] <- |pool, size|
                        offset: i64 = try intern(goals[cursor:stop], goals[0:0], pool, size)
                        size <- pool[offset] if offset == size
                        offset
                    stop
                raise PlanningError.InvalidWorkspace if index + 1 == identifiers.len and cursor.usize() != goals.len

        # Only root sources in the preceding layer can contribute.
        # Cache keys are lifted singleton givens. The remaining lifted
        # terms include every possible destination of this body.
        def sole_source(search: ReachTrace, head: i64, goals: view[i64], terms: view[i64], cache: view[i64]) -> i64 can[Abort.Panic]:
            while offset < search.previous |offset: mutable i64 = 0, found: mutable i64 = -1| -> found:
                if terms[offset + 1] == head:
                    row: i64 = lookup(terms[offset + 1:terms[offset]], search.result.single_depth, cache[0:search.cached])
                    return -1 if row < 0
                    while item < cache[row] |item: mutable i64 = row + 3, found|:
                        if equal(goals, cache[item + 1:cache[item]]):
                            return -1 if found >= 0
                            found <- offset
                            break
                        item <- cache[item]
                offset <- terms[offset]

        # A map-only derivation need not be enumerable by the open
        # source pattern. Require an ordinary derivation. At the last
        # body layer ordinary rules precede maps, so a successful body
        # needs complete children. A miss still requires full search.
        def final_source(search: ReachTrace, arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], goals: view[i64], head: i64, terms: view[i64], records: mutable view[i64], cache: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            return -1 if search.result.single_depth < 1 or search.result.single_depth != search.result.reached - 1
            candidate: i64 = sole_source(search, head, goals, terms, cache)
            return -1 if candidate < 0
            _, nested = |cache, records|
                source: view[i64] = terms[candidate + 1:terms[candidate]]
                depth: i64 = search.result.single_depth
                ordinary: bool = |cache, records|
                    space, _ = try scan(arities, program, ends, available, depth, cache, records, -1)
                    try intersects(source, arities, cache[0:space.terms])
                if ordinary:
                    try scan(arities, program, ends, source[1:source.len], depth - 1, cache, records, head)
                else:
                    return -1
            candidate if nested.source < 0 else -1

        # Ground sequence outputs follow givens in declaration order.
        # Stop at an incomplete body rather than skipping a possible
        # earlier winner. Polymorphic outputs come after this prefix.
        def declared_sources(arities: view[i64], program: view[i64], ends: view[i64], depth: i64, head: i64, pool: mutable view[i64], records: mutable view[i64], origins: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            for stop in ends |start: mutable i64 = 0, rule: mutable i64 = 0, count: mutable i64 = 0, pool, records, origins| -> count:
                break if count == origins.len.i64()
                if program[start] == head and (all token in program[start:stop] where token >= 0):
                    _, nested = |pool, records|
                        limit: i64 = try end_of(program, arities, start)
                        try scan(arities, program, ends, program[start + 1:limit], depth, pool, records, head)
                    if nested.source < 0:
                        origins[count] <- rule
                        count += 1
                    else:
                        break
                start <- stop
                rule += 1

        def discover(fuel: i64, goals: view[i64], arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], pool: mutable view[i64], records: mutable view[i64], origins: mutable view[i64], inputs: mutable view[i64], source_head: i64, probe: bool) -> InstalledGraph error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            reached, layer = try scan(arities, program, ends, available, fuel, pool, records, source_head)
            if layer.source >= 0:
                raise PlanningError.RequiresScope if not probe
                raise PlanningError.InvalidGraph if arities[source_head] != 1
                simple: bool = |inputs, records|
                    if layer.unique:
                        term: SplitView[i64] = pool.split_at(pool[layer.source].usize())
                        _, nested = try scan(arities, program, ends, term.left[layer.source + 2:term.left.len], layer.depth - 1, inputs, records, source_head)
                        nested.source < 0
                    else:
                        false
                # The root pool stays intact for a positive probe.
                # Only a conclusive miss may drop every producer.
                search: ReachTrace = |inputs, records, origins|
                    if simple and (layer.depth == fuel or (try intersects(goals, arities, pool[0:reached.terms]))):
                        ReachTrace{result: Reachability{reached: layer.depth, single_depth: layer.depth}, previous: 0, cached: 0}
                    else:
                        try trace(arities, program, ends, available, goals, fuel, source_head, inputs, records, origins)
                result: Reachability = search.result
                if result.reached > 0:
                    if simple or layer.depth == result.reached:
                        candidate: i64 = try final_source(search, arities, program, ends, available, goals, source_head, inputs, records, origins)
                        if candidate >= 0:
                            return InstalledGraph{vertices: 0, rules: 0, ports: 0, terms: reached.terms, records: 0, map_depth: result.single_depth, source: layer.source, final_source: candidate}
                    raise PlanningError.RequiresScope if not simple
                    bound: i64 = result.single_depth if result.single_depth > layer.depth else layer.depth
                    # At the next depth ordinary rules still have
                    # complete children. Retain a prefix of sources
                    # whose bodies need no nested maps.
                    priority: i64 = |inputs, records, origins|
                        if bound < result.reached:
                            term: SplitView[i64] = pool.split_at(pool[layer.source].usize())
                            _, nested = try scan(arities, program, ends, term.left[layer.source + 2:term.left.len], bound, inputs, records, source_head)
                            if nested.source < 0:
                                count: i64 = try declared_sources(arities, program, ends, bound, source_head, inputs, records, origins)
                                # Without a supplied source, the first
                                # declared output also heads the order.
                                if layer.given:
                                    count
                                elif count > 0:
                                    start: i64 = ends[origins[0] - 1] if origins[0] > 0 else 0
                                    count if equal(program[start:try end_of(program, arities, start)], term.left[layer.source + 1:term.left.len]) else -1
                                else:
                                    -1
                            else:
                                -1
                        else:
                            -1
                    return InstalledGraph{vertices: 0, rules: 0, ports: 0, terms: reached.terms, records: 0, map_depth: bound, source: layer.source, priority_outputs: priority}
                else:
                    InstalledGraph{vertices: 0, rules: 0, ports: 0, terms: try seed(available, arities, pool), records: 0, source: -1, map_depth: 0}
            else:
                InstalledGraph{vertices: 0, rules: 0, ports: 0, terms: reached.terms, records: reached.records, source: -1, map_depth: 0}

        # Compact pool offsets to dense vertex numbers in first-seen order.
        # Binding spans stay in the original records for lazy inspection.
        def build(fuel: i64, goals: view[i64], identifiers: mutable view[i64], arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], charges: view[f64], pool: mutable view[i64], records: mutable view[i64], origins: mutable view[i64], outputs: mutable view[i64], limits: mutable view[i64], inputs: mutable view[i64], prices: mutable view[f64], source_head: i64 = -1, probe: bool = false) -> InstalledGraph error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if charges.len != ends.len
            for cost in charges:
                raise PlanningError.InvalidCost if not (cost >= 0.0 and cost - cost == 0.0)
            space: Specialization =
                if fuel < 0:
                    try join(arities, program, ends, available, pool, records)
                else:
                    search: InstalledGraph = try discover(fuel, goals, arities, program, ends, available, pool, records, origins, inputs, source_head, probe)
                    return search if search.source >= 0
                    Specialization{terms: search.terms, records: search.records}
            raise PlanningError.InvalidWorkspace if identifiers.len == 0 and goals.len > 0
            terms: i64 = try locate(goals, arities, pool, space.terms, identifiers)
            vertices: mutable darray[i64] = [0 for _ in 0..<terms]
            count: i64 =
                while position < terms |position: mutable i64 = 0, count: mutable i64 = 0, vertices| -> count:
                    vertices[position] <- count
                    count += 1
                    position <- pool[position]
            for index in 0..<identifiers.len |identifiers|:
                identifiers[index] <- vertices[identifiers[index]]
            for rule in 0..<ends.len |start: mutable i64 = 0, cursor: mutable i64 = 0, nodes: mutable i64 = 0, ports: mutable i64 = 0, origins, outputs, limits, inputs, prices| -> InstalledGraph{vertices: count, rules: nodes, ports: ports, terms: terms, records: space.records, map_depth: 0, source: -1}:
                if cursor < space.records and records[cursor] == rule.i64():
                    width: i64 = 2 * readiness(program[start:ends[rule]])
                    size: i64 =
                        while offset < ends[rule] |offset: mutable i64 = try end_of(program, arities, start), size: mutable i64 = 0| -> size:
                            offset <- try end_of(program, arities, offset)
                            size += 1
                    while cursor < space.records and records[cursor] == rule.i64() |cursor, nodes, ports, origins, outputs, limits, inputs, prices|:
                        raise PlanningError.ResourceLimit if nodes.usize() >= origins.len or nodes.usize() >= outputs.len or nodes.usize() >= limits.len or nodes.usize() >= prices.len
                        raise PlanningError.ResourceLimit if inputs.len.i64() - ports < size
                        origins[nodes] <- cursor
                        outputs[nodes] <- vertices[records[cursor + 1]]
                        prices[nodes] <- charges[rule]
                        cursor += 2 + width
                        for source in records[cursor:cursor + size] |ports, inputs|:
                            inputs[ports] <- vertices[source]
                            ports += 1
                        cursor += size
                        limits[nodes] <- ports
                        nodes += 1
                start <- ends[rule]

    public:
        def install(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], charges: view[f64], pool: mutable view[i64], records: mutable view[i64], origins: mutable view[i64], outputs: mutable view[i64], limits: mutable view[i64], inputs: mutable view[i64], prices: mutable view[f64]) -> InstalledGraph error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            identifiers: mutable darray[i64] = []
            build(-1, ends[0:0], identifiers[0:0], arities, program, ends, available, charges, pool, records, origins, outputs, limits, inputs, prices)

        def forward(fuel: i64, goals: view[i64], identifiers: mutable view[i64], arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], charges: view[f64], pool: mutable view[i64], records: mutable view[i64], origins: mutable view[i64], outputs: mutable view[i64], limits: mutable view[i64], inputs: mutable view[i64], prices: mutable view[f64], source_head: i64 = -1, probe: bool = false) -> InstalledGraph error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if fuel < 0
            build(fuel, goals, identifiers, arities, program, ends, available, charges, pool, records, origins, outputs, limits, inputs, prices, source_head, probe)
