# Prefix terms use constructor identifiers with fixed arities. Negative
# tokens -1, -2, ... name variables in first occurrence order per rule.
struct Specialization:
    terms: i64
    records: i64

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

        # The first occurrence binds a whole ground subtree. Later occurrences
        # must match it exactly, including the constructor arities.
        def matches(pattern: view[i64], pool: view[i64], offset: i64, arities: view[i64], bindings: mutable view[i64]) -> bool error[PlanningError] can[Abort.Panic]:
            for token in pattern |position: mutable i64 = offset + 1, count: mutable i64 = 0, bindings| -> position == pool[offset]:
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
                            width: i64 =
                                for token in program[start:output] |count: mutable i64 = 0| -> count:
                                    if token < 0:
                                        raise PlanningError.InvalidGraph if -1 - token > count
                                        count += 1 if -1 - token == count
                            for token in program[output:stop]:
                                raise PlanningError.InvalidGraph if token < 0 and -1 - token >= width
                            while cursor < stop |cursor: mutable i64 = output|:
                                cursor <- try end_of(program, arities, cursor)
                                raise PlanningError.InvalidGraph if cursor > stop
                            widths.push(2 * width)
                        outputs.push(output)
                    start <- stop
            for token in goals:
                raise PlanningError.InvalidGraph if token < 0
            initial: i64 =
                while cursor.usize() < goals.len |pool, cursor: mutable i64 = 0, used: mutable i64 = 0| -> used:
                    stop: i64 = try end_of(goals, arities, cursor)
                    used <- |pool|
                        offset: i64 = try intern(goals[cursor:stop], goals[0:0], pool, used)
                        pool[offset] if offset == used else used
                    cursor <- stop
            bindings: mutable darray[i64] = [0 for _ in 0..<(2 * program.len)]
            for _ in 0..<fuel |pool, records, bindings, head: mutable i64 = 0, used: mutable i64 = initial, written: mutable i64 = 0| -> Specialization{terms: used, records: written}:
                break if head == used
                boundary: i64 = used
                while head < boundary |head, used, pool, records, bindings, written|:
                    for rule in 0..<ends.len |used, pool, records, bindings, written|:
                        continue if not (try matches(program[(ends[rule - 1] if rule > 0 else 0):outputs[rule]], pool, head, arities, bindings[0:bindings.count]))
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
