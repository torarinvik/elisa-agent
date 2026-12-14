"""
Query witnesses in the witness search (§20, `nca.learning.witness.QuerySession`). An expert with
one slot may export `nca_query_witness_v1`, a decomposition in two calls: the first names the
inputs whose answers on the task its slot's examples need, the second makes those examples from
the answers it is given. Questions are put only about the task's own goal and only when the
caller gave an oracle, a library exporting

    export fn nca_oracle_v1(storage: view[u8], starts: view[i64], stops: view[i64], output: mutable view[u8]) -> i64

which answers one input, its scope values as ports, with the length of the answer at the start
of `output`, -1 to refuse, or -2 minus the bytes it needs. Each new answer costs one label and
no more are asked for once `query_limit` are spent or the oracle refuses; answers are
remembered for the rest of the task's search and asked again for nothing. Elsewhere the
witness works from the goal's own examples alone.
"""
extend Native:
    private:
        # One answer the oracle gave: the input it answers, its scope values as a packed
        # sequence, and the answer.
        struct Answered:
            inputs: darray[u8]
            answer: darray[u8]

        # What a search has asked: the task goals questions may be put about, the labels spent
        # and the answers given.
        struct Questions:
            tasks: darray[Goal]
            labels: mutable i64
            answered: mutable darray[Answered]

        const QueryNeeds: i64 = 0
        const QuerySteps: i64 = 1

        # The slot examples a query witness gives for the goal and hint, each `width` parts,
        # asking the oracle what it needs where the goal is a task's; the state then holds the
        # answers given.
        def queried_examples(context: SearchContext&, entering: Solved, witness: Loaded, rule: SearchRule&, goal: Goal&, hint: darray[darray[darray[u8]]]&, width: usize) -> (solved: Solved, examples: darray[darray[darray[u8]]]?) can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            if context.oracle == null or not (any task in entering.state.shared.questions.tasks where same_goal(task, goal)):
                examples: darray[darray[darray[u8]]]? =
                    unanswered: darray[Answered] = []
                    query_steps(witness, query_ports(goal, hint), unanswered, goal.scope.count.i64(), tree_positions(goal, rule), width)
                return (entering, examples)
            solved: Solved = asked(context, entering, witness, query_ports(goal, hint), goal.scope.count.i64(), tree_positions(goal, rule))
            (solved, query_steps(witness, query_ports(goal, hint), solved.state.shared.questions.answered, goal.scope.count.i64(), tree_positions(goal, rule), width))

        # Each example's answer, scope inputs and hint, as the witness reads them.
        def query_ports(goal: Goal&, hint: darray[darray[darray[u8]]]&) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
            for example in 0..<goal.answers.count |ports: mutable darray[darray[u8]] = []| -> ports:
                ports.push(goal.answers[example])
                ports.extend(goal.inputs[example])
                ports.extend(hint[example])

        # The scope positions of the type of the rule's first input.
        def tree_positions(goal: Goal&, rule: SearchRule&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [position.i64() for position in 0..<goal.scope.count if goal.scope[position] == rule.inputs[0]]

        # The step examples the witness makes from the answers, each `width` parts; none where
        # it gives no decomposition or writes another shape.
        def query_steps(witness: Loaded, ports: darray[darray[u8]], answered: darray[Answered]&, scope: i64, positions: darray[i64], width: usize) -> darray[darray[darray[u8]]]? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            written: (count: i64, goals: darray[u8], ends: darray[i64]) = query_call(witness, with_answers(ports, answered), scope, positions, answered.count.i64(), QuerySteps)
            return null if written.count < 0
            for example in 0..<written.count.usize() |found: mutable darray[darray[darray[u8]]] = []| -> found:
                parts: darray[darray[u8]] = sequence_parts(written.goals, (written.ends[example - 1] if example > 0 else 0), written.ends[example])
                return null if parts.count != width
                found.push(parts)

        # Asks the oracle, in order, for the inputs the witness needs that are not yet answered,
        # until the labels run out or it refuses.
        def asked(context: SearchContext&, entering: Solved, witness: Loaded, ports: darray[darray[u8]], scope: i64, positions: darray[i64]) -> Solved can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            oracle: Loaded = get context.oracle else return entering
            needs: (count: i64, goals: darray[u8], ends: darray[i64]) = query_call(witness, with_answers(ports, entering.state.shared.questions.answered), scope, positions, entering.state.shared.questions.answered.count.i64(), QueryNeeds)
            for need in 0..<(needs.count if needs.count > 0 else 0).usize() |solved: mutable Solved = entering| -> solved:
                break if solved.state.shared.questions.labels >= context.query_limit
                inputs: darray[u8] = [byte for byte in needs.goals[(needs.ends[need - 1] if need > 0 else 0).usize()..<needs.ends[need].usize()]]
                answer: darray[u8]? = oracle_answer(oracle, sequence_parts(inputs, 0, inputs.count.i64()))
                break if answer == null
                solved.state.shared.questions.labels <- solved.state.shared.questions.labels + 1
                solved.state.shared.questions.answered.push(Answered{inputs: inputs, answer: get answer else []})

        # The ports followed by each answer's inputs and answer.
        def with_answers(ports: darray[darray[u8]]&, answered: darray[Answered]&) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
            for known in answered |extended: mutable darray[darray[u8]] = [[byte for byte in port] for port in ports]| -> extended:
                extended.push(known.inputs)
                extended.push(known.answer)

        # The witness's items in `mode`, each a packed sequence, retried with room it asks for.
        def query_call(witness: Loaded, ports: darray[darray[u8]]&, scope: i64, positions: darray[i64]&, answered: i64, mode: i64) -> (count: i64, goals: darray[u8], ends: darray[i64]) can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            storage: darray[u8] = joined(ports)
            starts: darray[i64] = bounds(ports, true)
            stops: darray[i64] = bounds(ports, false)
            spots: darray[i64] = [position for position in positions] if positions.count > 0 else [0]
            while true |room: mutable i64 = 2 * storage.count.i64() + 64, goals: mutable darray[u8] = [], ends: mutable darray[i64] = [], status: mutable i64 = -1| -> (status, goals, ends):
                goals <- [0.u8() for _ in 0..<room]
                ends <- [0 for _ in 0..<(room / 8 + 1)]
                status <- witness.step.call_as[fn(u8&, usize, i64&, usize, i64&, usize, i64, i64&, usize, i64, i64, mutable u8&, usize, mutable i64&, usize) -> i64](&storage[0], storage.count, &starts[0], ports.count, &stops[0], ports.count, scope, &spots[0], positions.count, answered, mode, &goals[0], room.usize(), &ends[0], ends.count) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                break if status >= -1
                room <- (-2 - status if -2 - status > room else 2 * room)

        # The oracle's answer on one input given as its scope values, or none where it refuses.
        def oracle_answer(oracle: Loaded, values: darray[darray[u8]]&) -> darray[u8]? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            length, answer =
                storage: darray[u8] = joined(values)
                starts: darray[i64] = bounds(values, true)
                stops: darray[i64] = bounds(values, false)
                while true |room: mutable i64 = 256, answer: mutable darray[u8] = [], status: mutable i64 = -1| -> (status, answer):
                    answer <- [0.u8() for _ in 0..<room]
                    status <- oracle.step.call_as[fn(u8&, usize, i64&, usize, i64&, usize, mutable u8&, usize) -> i64](&storage[0], storage.count, &starts[0], values.count, &stops[0], values.count, &answer[0], room.usize()) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                    break if status >= -1
                    room <- (-2 - status if -2 - status > room else 2 * room)
            return null if length < 0 or length > answer.count.i64()
            [byte for byte in answer[0..<length.usize()]]
