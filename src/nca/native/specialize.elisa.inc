# Prefix terms use constructor identifiers with fixed arities. Negative
# tokens -1, -2, ... name variables in first occurrence order per rule.
struct Specialization:
    terms: i64
    records: i64

struct MapLayer:
    depth: i64
    source: i64

struct InstalledGraph:
    vertices: i64
    rules: i64
    ports: i64
    terms: i64
    records: i64
    map_depth: i64
    source: i64

module Specialize:
    private:
        def equal(left: view[i64], right: view[i64]) -> bool can[Abort.Panic]:
            left.len == right.len and (all index in 0..<left.len where left[index] == right[index])

        # A single open slot is replaced by the children of each constructor.
        def end_of(tokens: view[i64], arities: view[i64], start: i64) -> i64 error[PlanningError] can[Abort.Panic]:
            requires start >= 0
            while pending > 0 |position: mutable i64 = start, pending: mutable i64 = 1| -> position:
                raise PlanningError.InvalidGraph if position.usize() >= tokens.len
                token: i64 = tokens[position]
                position += 1
                pending <- pending - 1
                if token >= 0:
                    raise PlanningError.InvalidGraph if token.usize() >= arities.len
                    raise PlanningError.InvalidGraph if arities[token] < 0 or arities[token] > tokens.len.i64() - position
                    pending += arities[token]
                    raise PlanningError.InvalidGraph if pending > tokens.len.i64() - position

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
            enumerate_inputs(arities, program, ends, targets[0:targets.count], used, used, pool, records)

    private:
        # Only dependencies in the preceding layer can supply a binding.
        # The first layer admits nullary producers alongside the givens.
        def scan(arities: view[i64], program: view[i64], ends: view[i64], available: view[i64], fuel: i64, pool: mutable view[i64], records: mutable view[i64], source_head: i64) -> (space: Specialization, first: MapLayer) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if fuel < 0 or (ends[ends.len - 1] if ends.len > 0 else 0) != program.len.i64()
            raise PlanningError.InvalidGraph if source_head < -1 or source_head >= arities.len.i64()
            initial: i64 = try seed(available, arities, pool)
            for layer in 0..<fuel |state: mutable Specialization = Specialization{terms: initial, records: 0}, pool, records| -> (state, MapLayer{depth: 0, source: -1}):
                boundary: i64 = 0 if layer == 0 else state.terms
                state <- try enumerate_inputs(arities, program, ends, ends[0:0], boundary, state.terms, pool, records)
                # A map needs its source one layer earlier. Inspect only
                # new top-level terms, including givens on layer zero.
                if source_head >= 0 and layer + 1 < fuel:
                    source: i64 =
                        while offset < state.terms |offset: mutable i64 = boundary, found: mutable i64 = -1| -> found:
                            if pool[offset + 1] == source_head:
                                raise PlanningError.RequiresScope if found >= 0
                                found <- offset
                            offset <- pool[offset]
                    return (state, MapLayer{depth: layer + 2, source: source}) if source >= 0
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
                    StableBuckets::order(keys[0:keys.count], widths[size] / 2)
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
                    reached, layer = try scan(arities, program, ends, available, fuel, pool, records, source_head)
                    if layer.source >= 0:
                        raise PlanningError.RequiresScope if not probe
                        raise PlanningError.InvalidGraph if arities[source_head] != 1
                        # The body sees only the source element. Borrow the
                        # unused input column for its independent term pool.
                        term: SplitView[i64] = pool.split_at(pool[layer.source].usize())
                        _ = try derive(arities, program, ends, term.left[layer.source + 2:term.left.len], layer.depth - 1, inputs, records, source_head)
                        return InstalledGraph{vertices: 0, rules: 0, ports: 0, terms: reached.terms, records: 0, map_depth: layer.depth, source: layer.source}
                    reached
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
