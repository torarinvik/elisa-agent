# A pattern may remain open while a later argument determines its variables.
# Preorder choices own consecutive, freshly renamed copies of their rules.
extend Specialize:
    private:
        struct PatternGoal:
            pattern: i64
            depth: i64
            parent: i64
            first: i64
            candidate: i64

        struct Selection:
            goal: PatternGoal
            mark: i64
            stop: i64
            arguments: i64

        struct Producer:
            first: i64
            split: i64
            stop: i64
            arguments: i64

        # Givens precede installed declarations and each consists of one
        # ground term. Validate even declarations the search never visits.
        def producers(arities: view[i64], program: view[i64], ends: view[i64], givens: i64) -> darray[Producer] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if givens < 0 or givens.usize() > ends.len
            raise PlanningError.InvalidGraph if (ends[ends.len - 1] if ends.len > 0 else 0) != program.len.i64()
            for index, stop in ends.enumerate() |rules: mutable darray[Producer] = []| -> rules:
                first: i64 = 0 if index == 0 else ends[index - 1]
                raise PlanningError.InvalidGraph if stop <= first or stop.usize() > program.len
                split: i64 = try end_of(program[0:stop], arities, first)
                _ = try width_after(program[first:stop], 0)
                raise PlanningError.InvalidGraph if index < givens and (split != stop or (any token in program[first:stop] where token < 0))
                count: i64 =
                    while cursor < stop |cursor: mutable i64 = split, size: mutable i64 = 0| -> size:
                        cursor <- try end_of(program[0:stop], arities, cursor)
                        size += 1
                rules.push(Producer{first: first, split: split, stop: stop, arguments: count})

        # An output-only variable cannot determine a ground source for an
        # open sequence. Other potential sources require scoped map search.
        def possible_source(program: view[i64], rules: view[Producer], sequence: i64) -> bool can[Abort.Panic]:
            for rule in rules |possible: mutable bool = false| -> possible:
                return true if program[rule.first] < 0
                if program[rule.first] == sequence:
                    inputs: view[i64] = program[rule.split:rule.stop]
                    possible <- true if all token in program[rule.first:rule.split] where token >= 0 or (any part in inputs where part == token)

        def next_goal(steps: view[Selection], terms: view[i64], arities: view[i64], split: i64) -> PatternGoal error[PlanningError] can[Abort.Panic]:
            latest: Selection = steps[steps.len - 1]
            if latest.arguments > 0:
                return PatternGoal{pattern: split, depth: latest.goal.depth - 1, parent: steps.len.i64() - 1, first: latest.stop, candidate: 0}
            while node.parent >= 0 |node: mutable PatternGoal = latest.goal| -> PatternGoal{pattern: -1, depth: 0, parent: -1, first: latest.stop, candidate: 0}:
                node <-
                    following: i64 = try end_of(terms, arities, node.pattern)
                    if following < steps[node.parent].stop:
                        return PatternGoal{pattern: following, depth: node.depth, parent: node.parent, first: latest.stop, candidate: 0}
                    else:
                        steps[node.parent].goal

        def restore_links(links: mutable view[i64], trail: mutable view[i64], mark: i64) -> void can[Abort.Panic]:
            while trail[0] > mark |links, trail|:
                trail[0] -= 1
                root: i64 = trail[trail[0] + 1]
                links[root] <- root

        # Emit a bound term in prefix order. Sharing in the substitution
        # graph must not let the expanded result overrun the caller's buffer.
        def write_binding(terms: view[i64], arities: view[i64], links: view[i64], variable: i64, result: mutable view[i64], first: i64) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.ResourceLimit if first.usize() >= result.len
            stop: i64 =
                while pending.count > 0 |pending: mutable darray[i64] = [variable], cursor: mutable i64 = first + 1, result| -> cursor:
                    root: i64 = representative(links, pending.pop())
                    raise PlanningError.ResourceLimit if cursor.usize() >= result.len
                    result[cursor] <- terms[root]
                    cursor += 1
                    count: i64 = arities[terms[root]]
                    for offset in 0..<count |pending|:
                        pending.push(0)
                    for offset in 0..<count |child: mutable i64 = root + 1, pending|:
                        pending[pending.count.i64() - 1 - offset] <- child
                        child <- try end_of(terms, arities, child)
            result[first] <- stop - first - 1
            stop

        # Reverse preorder is child-first. The top of the children holds the
        # first argument, so argument indices retain declaration order.
        def write_selection(steps: view[Selection], givens: i64, terms: view[i64], arities: view[i64], links: view[i64], result: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            for index in 0..<steps.len |children: mutable darray[i64] = [], cursor: mutable i64 = 1, result| -> cursor:
                step: Selection = steps[steps.len - 1 - index]
                raise PlanningError.ResourceLimit if result.len.i64() - cursor < 2
                result[cursor] <- -1 if step.goal.candidate < givens else step.goal.candidate - givens
                result[cursor + 1] <- step.arguments
                cursor += 2
                if step.goal.candidate < givens:
                    assert(cursor >= 0)
                    cursor <- try write_term(terms[step.goal.first:step.stop], result, cursor)
                else:
                    for position in step.goal.first..<step.stop |variable: mutable i64 = -1, cursor, result|:
                        if terms[position] == variable:
                            cursor <- try write_binding(terms, arities, links, position, result, cursor)
                            variable -= 1
                raise PlanningError.ResourceLimit if result.len.i64() - cursor < step.arguments
                for _ in 0..<step.arguments |result, children, cursor|:
                    result[cursor] <- children.pop()
                    cursor += 1
                children.push(index.i64())

    public:
        # Search at increasing depth, then in declaration order. The caller
        # provides disjoint buffers and an explicit candidate visit budget.
        def pattern_plan(arities: view[i64], program: view[i64], ends: view[i64], givens: i64, target: view[i64], sequence: i64, fuel: i64, cells: i64, terms: mutable view[i64], links: mutable view[i64], trail: mutable view[i64], result: mutable view[i64]) -> i64 error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if fuel <= 0 or cells < 0 or sequence < 0 or sequence.usize() >= arities.len or arities[sequence] != 1
            raise PlanningError.InvalidGraph if (try end_of(target, arities, 0)) != target.len.i64() or (any token in target where token < 0)
            raise PlanningError.InvalidWorkspace if links.len != terms.len or trail.len <= terms.len
            raise PlanningError.ResourceLimit if target.len > terms.len or result.len == 0
            rules: darray[Producer] = try producers(arities, program, ends, givens)
            maps: bool = possible_source(program, rules[0:rules.count], sequence)
            result[0] <- 1
            return 1 if rules.count == 0
            for index, token in target.enumerate() |terms, links|:
                terms[index] <- token
                links[index] <- index
            trail[0] <- 0
            for layer in 0..<fuel |remaining: mutable i64 = cells, terms, links, trail, result| -> 1:
                while true |steps: mutable darray[Selection] = [], task: mutable PatternGoal = PatternGoal{pattern: 0, depth: layer + 1, parent: -1, first: target.len.i64(), candidate: 0}, remaining, terms, links, trail, result|:
                    if task.pattern < 0:
                        if (all index in 0..<task.first where terms[representative(links, index)] >= 0) and (try finite_terms(terms[0:task.first], arities, links[0:task.first])):
                            written: i64 = try write_selection(steps[0:steps.count], givens, terms[0:task.first], arities, links[0:task.first], result)
                            result[0] <- written
                            return written
                    elif task.candidate < rules.count.i64():
                        raise PlanningError.DecisionLimit if remaining <= 0
                        remaining -= 1
                        rule: Producer = rules[task.candidate]
                        if task.depth > 1 or rule.arguments == 0:
                            raise PlanningError.ResourceLimit if rule.stop - rule.first > terms.len.i64() - task.first
                            mark: i64 = trail[0]
                            stop: i64 = task.first + (rule.stop - rule.first)
                            for position in task.first..<stop |terms, links|:
                                token: i64 = program[rule.first + (position - task.first)]
                                terms[position] <- token
                                links[position] <-
                                    if token >= 0:
                                        position
                                    else:
                                        for prior in task.first..<position |found: mutable i64 = position| -> found:
                                            if terms[prior] == token:
                                                found <- prior
                                                break
                            if try equate(terms[0:stop], arities, task.pattern, task.first, links, trail):
                                steps.push(Selection{goal: task, mark: mark, stop: stop, arguments: rule.arguments})
                                task <- try next_goal(steps[0:steps.count], terms[0:stop], arities, task.first + (rule.split - rule.first))
                                continue
                            else:
                                restore_links(links, trail, mark)
                        task <- PatternGoal{pattern: task.pattern, depth: task.depth, parent: task.parent, first: task.first, candidate: task.candidate + 1}
                        continue
                    elif maps and task.depth > 1 and terms[representative(links, task.pattern)] == sequence:
                        raise PlanningError.RequiresScope
                    break if steps.count == 0
                    task <- |steps, links, trail|
                        prior: Selection = steps.pop()
                        restore_links(links, trail, prior.mark)
                        PatternGoal{pattern: prior.goal.pattern, depth: prior.goal.depth, parent: prior.goal.parent, first: prior.goal.first, candidate: prior.goal.candidate + 1}
