# Zero denotes an unreachable vertex. Rules consume strictly earlier
# depths, so a whole layer can share one table of first arrivals.
module Shallow:
    private:
        def validate(given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64) -> void error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidGraph if fuel < 0 or goal < 0 or goal.usize() >= given.len or outputs.len != ends.len
            for vertex in inputs:
                raise PlanningError.InvalidGraph if vertex < 0 or vertex.usize() >= given.len
            consumed: i64 =
                for rule, target in outputs.enumerate() |start: mutable i64 = 0| -> start:
                    raise PlanningError.InvalidGraph if target < 0 or target.usize() >= given.len or ends[rule] < start
                    start <- ends[rule]
            raise PlanningError.InvalidGraph if consumed.usize() != inputs.len

        @inline(always)
        def ready(ports: view[i64], arrivals: view[i64], depth: i64) -> bool can[Abort.Panic]:
            all vertex in ports where arrivals[vertex] > 0 and arrivals[vertex] < depth

        def search(given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, arrivals: mutable view[i64]) -> i64 can[Abort.Panic]:
            requires arrivals.len == given.len and fuel >= 0
            return 0 if fuel == 0
            for vertex, present in given.enumerate() |arrivals|:
                arrivals[vertex] <- 1 if present != 0 else 0
            return 1 if arrivals[goal] == 1
            for layer in 0..<fuel |arrivals|:
                changed: bool = |arrivals|
                    for rule, target in outputs.enumerate() |start: mutable i64 = 0, changed: mutable bool = false, arrivals| -> changed:
                        if arrivals[target] == 0 and ready(inputs[start:ends[rule]], arrivals, layer + 1):
                            arrivals[target] <- layer + 1
                            changed <- true
                        start <- ends[rule]
                return layer + 1 if arrivals[goal] != 0
                break if layer > 0 and not changed
            0

    public:
        # Reconsider earlier rules at every remaining depth. A sibling
        # may give this child more depth than its earliest arrival.
        def plan(schedule: view[i64], given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, cells: i64) -> darray[i64] error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            try validate(given, outputs, ends, inputs, goal, fuel)
            try Precedence::validate(schedule, outputs.len)
            raise PlanningError.InvalidWorkspace if cells < 0
            arrivals: mutable darray[i64] = [0 for _ in given]
            depth: i64 = search(given, outputs, ends, inputs, goal, fuel, arrivals[0:arrivals.count])
            if depth == 0:
                empty: darray[i64] = []
                return empty
            raise PlanningError.ResourceLimit if depth > cells / given.len.i64()
            choices: darray[i64] =
                for layer in 0..<depth |choices: mutable darray[i64] = []| -> choices:
                    for _ in given |choices|:
                        choices.push(-1)
                    base: usize = Precedence::row_start(schedule, outputs.len, layer.usize())
                    for position, output in outputs.enumerate() |choices|:
                        rule: i64 = position if schedule.len == 0 else schedule[base + position.usize()]
                        vertex: i64 = output if schedule.len == 0 else outputs[rule]
                        index: i64 = layer * given.len.i64() + vertex
                        if given[vertex] == 0 and choices[index] < 0:
                            start: i64 = ends[rule - 1] if rule > 0 else 0
                            if ready(inputs[start:ends[rule]], arrivals[0:arrivals.count], layer + 1):
                                choices[index] <- rule
            Witness::extract(given, outputs, ends, inputs, choices[0:choices.count], inputs[0:0], inputs[0:0], inputs[0:0], 0, (depth - 1) * given.len.i64() + goal, goal)

        def depths(base: view[u8], optional: view[i64], masks: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], goal: i64, fuel: i64, result: mutable view[i64]) -> i64 error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            try validate(base, outputs, ends, inputs, goal, fuel)
            raise PlanningError.InvalidWorkspace if optional.len == 0 or masks.len % optional.len != 0 or masks.len / optional.len != result.len
            given: mutable darray[u8] = [value for value in base]
            for vertex in optional |given|:
                raise PlanningError.InvalidGraph if vertex < 0 or vertex.usize() >= base.len or given[vertex] == 0
                given[vertex] <- 0
            for row in 0..<result.len |given, result, arrivals: mutable darray[i64] = [0 for _ in base]|:
                for column, vertex in optional.enumerate() |given|:
                    value: u8 = masks[row * optional.len + column.usize()]
                    raise PlanningError.InvalidGraph if value > 1
                    given[vertex] <- value
                result[row] <- search(given[0:given.count], outputs, ends, inputs, goal, fuel, arrivals[0:arrivals.count])
            result.len.i64()
