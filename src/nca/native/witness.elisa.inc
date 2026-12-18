include "std:collections.elisa"

# A layered decision names its vertex by position. A frontier decision
# names it by its producing rule, or by -(vertex + 1) for a given.
module Witness:
    private:
        def decision(node: i64, vertex: i64, layered: bool, given: view[u8], outputs: view[i64], rules: view[i64]) -> i64 error[PlanningError] can[Abort.Panic]:
            raise PlanningError.InvalidGraph if:
                node < 0 or node.usize() >= rules.len or vertex < 0 or vertex.usize() >= given.len
                layered and node % given.len.i64() != vertex
            rule: i64 = rules[node]
            if rule < 0:
                raise PlanningError.InvalidGraph if given[vertex] == 0 or rule != (-1 if layered else -1 - vertex)
                -1 - vertex
            else:
                raise PlanningError.InvalidGraph if rule.usize() >= outputs.len or outputs[rule] != vertex
                rule

        def child(node: i64, port: usize, vertex: i64, width: i64, floor: i64, starts: view[i64], children: view[i64]) -> i64 error[PlanningError] can[Abort.Panic]:
            requires node >= 0 and width > 0
            if floor >= 0:
                base: i64 = node - node % width
                raise PlanningError.InvalidGraph if base - floor < width or vertex < 0 or vertex >= width
                base - width + vertex
            else:
                index: i64 =
                    start: i64 = starts[node]
                    raise PlanningError.InvalidGraph if start < 0 or port >= children.len or start.usize() >= children.len - port
                    children[start.usize() + port]
                raise PlanningError.InvalidGraph if index < 0 or index >= node
                index

        # A rule fixes its arity. Compare its ordered child ordinals exactly
        # before sharing an immutable term across decision layers.
        def repeated(records: view[i64], prior: usize, start: usize) -> bool can[Abort.Panic]:
            all offset in 2..<(records.len - start) where records[prior + offset] == records[start + offset]

    public:
        # One target at one length. The caller owns the scratch columns,
        # including one choice per vertex and positive depth.
        def minimum(schedule: view[i64], given: view[u8], outputs: view[i64], splits: view[i64], ends: view[i64], inputs: view[i64], prices: view[f64], fixed: view[f64], rates: view[f64], target: i64, length: i64, fuel: i64, compensated: bool, costs: mutable view[f64], choices: mutable view[i64]) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if target < 0 or target.usize() >= given.len
            raise PlanningError.InvalidWorkspace if fuel > 0 and choices.len == 0
            _ = |costs, choices|
                lengths: i64[1] = [length]
                _ =
                    if schedule.len == 0:
                        try Planning::solve(given, outputs, splits, ends, inputs, prices, fixed, rates, lengths[:], fuel, compensated, costs, choices)
                    else:
                        try Planning::ordered(schedule, given, outputs, splits, ends, inputs, prices, fixed, rates, lengths[:], fuel, compensated, costs, choices)
            return [] if fuel == 0 or costs[target] < 0.0
            root = choices.len.i64() - given.len.i64() + target
            try extract(given, outputs, ends, inputs, choices, outputs[0:0], outputs[0:0], outputs[0:0], 0, root, target)

        # A node record contains rule, arity and earlier child ordinals.
        # A root record contains source index, -1 and its node ordinal.
        # A nonnegative floor is the first cell of a minimum-cost query.
        # Frontier mode uses floor -1 and traverses all linked roots.
        def extract(given: view[u8], outputs: view[i64], ends: view[i64], inputs: view[i64], rules: view[i64], starts: view[i64], children: view[i64], links: view[i64], floor: i64, first: i64, target: i64) -> darray[i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            width: i64 = given.len.i64()
            raise PlanningError.InvalidGraph if:
                width <= 0 or outputs.len != ends.len or floor < -1 or first < -1
                target < 0 or target.usize() >= given.len
            if floor >= 0:
                raise PlanningError.InvalidGraph if first < floor or floor % width != 0 or rules.len % given.len != 0
            else:
                raise PlanningError.InvalidGraph if starts.len != rules.len or links.len != rules.len
            while root >= 0 |root: mutable i64 = first, built: mutable dict[i64, i64] = {}, latest: mutable dict[i64, i64] = {}, offsets: mutable darray[usize] = [], records: mutable darray[i64] = []| -> records:
                raise PlanningError.InvalidGraph if built.contains(root)
                _ = try decision(root, target, floor >= 0, given, outputs, rules)
                _ = |built, latest, offsets, records|
                    pending: mutable darray[i64] = [root]
                    # A single path has no siblings to share. The first fork
                    # precedes the first completed node in a layered search.
                    while pending.count > 0 |pending, built, latest, offsets, records, branched: mutable bool = false|:
                        item: i64 = pending.pop()
                        node: i64 = item if item >= 0 else -1 - item
                        continue if built.contains(node)
                        rule: i64 = -1 - node % width if floor >= 0 and rules[node] < 0 else rules[node]
                        start: i64 = ends[rule - 1] if rule > 0 else 0
                        stop: i64 = ends[rule] if rule >= 0 else 0
                        raise PlanningError.InvalidGraph if start < 0 or stop < start or stop.usize() > inputs.len
                        if item >= 0 and start < stop:
                            branched <- true if stop - start > 1
                            pending.push(-1 - node)
                            for port, vertex in inputs[start:stop].enumerate() |pending|:
                                index: i64 = try child(node, port, vertex, width, floor, starts, children)
                                _ = try decision(index, vertex, floor >= 0, given, outputs, rules)
                                pending.push(index)
                        else:
                            selected: i64 = |latest, offsets, records|
                                begin = records.count
                                records.push(rule)
                                records.push(stop - start)
                                for port, vertex in inputs[start:stop].enumerate() |records|:
                                    ordinal: i64 =
                                        index: i64 = try child(node, port, vertex, width, floor, starts, children)
                                        get built[index] else -1
                                    raise PlanningError.InvalidGraph if ordinal < 0
                                    records.push(ordinal)
                                # Frontier roots retain their distinct source identities.
                                if floor < 0 or not branched:
                                    built.count.i64()
                                else:
                                    previous: i64 = get latest[rule] else -1
                                    if previous >= 0 and repeated(records[:], offsets[previous], begin):
                                        records <- records.resize(begin)
                                        previous
                                    else:
                                        ordinal = offsets.count.i64()
                                        latest <- latest.put(rule, ordinal)
                                        offsets.push(begin)
                                        ordinal
                            built <- built.put(node, selected)
                _ =
                    result: i64 = get built[root] else -1
                    raise PlanningError.InvalidGraph if result < 0
                    records.push(root)
                    records.push(-1)
                    records.push(result)
                break if floor >= 0
                root <- links[root]
                raise PlanningError.InvalidGraph if root < -1
