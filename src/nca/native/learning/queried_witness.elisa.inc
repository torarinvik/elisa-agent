include "../requests/foreign_requests.elisa.inc"

"""
Query witnesses in the witness search (§20, `nca.learning.witness.QuerySession`). An expert
with one slot may decompose a goal by asking for the goal's answers on other inputs while it
works: its library then exports `nca_query_witness_v2`, the beginning of an invocation that
asks (`abi/expert_requests.elisa`), with the other two entries of such a library. The ports
are the number of scope inputs, a word; the scope positions of the type of the rule's first
input, a word each; and each example's answer, scope inputs and hint. Request 0 is the goal's
answer on the inputs its ports give. The answer is a sequence of slot examples.

Questions are put only about the task's own goal and only when the caller gave an oracle, a
library exporting

    export fn nca_oracle_v1(storage: view[u8], starts: view[i64], stops: view[i64], output: mutable view[u8]) -> i64

which answers one input, its scope values as ports, with the length of the answer at the start
of `output`, -1 to refuse, or -2 minus the bytes it needs. Each new answer costs one label and
no more are asked for once `query_limit` are spent or the oracle refuses; answers are
remembered for the rest of the task's search and asked again for nothing. Elsewhere every
question is refused, and the witness works from the goal's own examples alone.
"""

extend Native:
    private:
        # One answer the oracle gave, and the scope values it answers.
        struct Answered:
            inputs: darray[darray[u8]]
            answer: darray[u8]

        # What a search has asked: the task goals questions may be put about, the labels spent and
        # the answers given.
        struct Questions:
            tasks: darray[Goal]
            labels: mutable i64
            answered: mutable darray[Answered]

        def labelled(oracle: Loaded, limit: i64, questions: mutable Questions&, closed: mutable bool&, inputs: darray[darray[u8]]) -> RequestReply can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for known in questions.answered:
                return told(known.answer) if same_parts(known.inputs, inputs)
            return ForeignRequests::refused() if closed or questions.labels >= limit
            if oracle_answer(oracle, inputs) is label:
                questions.labels <- questions.labels + 1
                # The cache outlives the foreign turn. Retain only inputs we paid to label.
                questions.answered.push(Answered{inputs: [part.clone() for part in inputs], answer: label})
                return told(label)
            closed <- true
            ForeignRequests::refused()

        # Refuses every question.
        handler static Unanswered() for Outside:
            def ask(output: i64, ports: darray[darray[u8]]) -> RequestReply:
                ForeignRequests::refused()

        # Answers from what ORACLE said before, or asks it while no more than LIMIT labels are spent.
        # CLOSED is set where it refuses, and it is then asked no more.
        handler static Labelled(oracle: Loaded, limit: i64, questions: mutable Questions&, closed: mutable bool&) for Outside:
            def ask(output: i64, ports: darray[darray[u8]]) -> RequestReply:
                labelled(oracle, limit, questions, closed, ports)

        def told(answer: darray[u8]) -> RequestReply:
            RequestReply{answered: true, value: answer, confidence: 1.0}

        def same_parts(left: darray[darray[u8]]&, right: darray[darray[u8]]&) -> bool can[Abort.Panic]:
            left.count == right.count and all part in 0..<left.count where same_bytes(left[part], right[part])

        # The slot examples a query witness gives for the goal and hint, each `width` parts,
        # where it gives a decomposition of that shape. The state then holds the answers given.
        def queried_examples(context: SearchContext&, entering: mutable Solved, witness: RequestLibrary, rule: SearchRule&, goal: Goal&, hint: darray[darray[darray[u8]]]&, width: usize) -> (solved: Solved, examples: darray[darray[darray[u8]]]?) can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            solved: mutable Solved = entering
            reply: RequestReply = |solved|
                ports: darray[darray[u8]] = query_ports(goal, hint, rule)
                if context.oracle is oracle:
                    if any task in solved.state.shared.questions.tasks where same_goal(task, goal):
                        labelled_reply(witness, ports, oracle, context.query_limit, &solved.state.shared.questions)
                    else:
                        unlabelled_reply(witness, ports)
                else:
                    unlabelled_reply(witness, ports)
            (solved, step_examples(reply, width))

        def unlabelled_reply(witness: RequestLibrary, ports: darray[darray[u8]]) -> RequestReply can[Memory.Allocate, Abort.Panic]:
            can Outside with Unanswered():
                return ForeignRequests::conversed(witness, ports)

        def labelled_reply(witness: RequestLibrary, ports: darray[darray[u8]], oracle: Loaded, limit: i64, questions: mutable Questions&) -> RequestReply can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            closed: mutable bool = false
            can Outside with Labelled(oracle, limit, questions, &closed):
                return ForeignRequests::conversed(witness, ports)

        # The scope's size, the scope positions of the type of the rule's first input, then each
        # example's answer, scope inputs and hint, as the witness reads them.
        def query_ports(goal: Goal&, hint: darray[darray[darray[u8]]]&, rule: SearchRule&) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
            head: mutable darray[darray[u8]] =
                scope_size: darray[i64] = [goal.scope.count.i64()]
                positions: darray[i64] = [position.i64() for position in 0..<goal.scope.count if goal.scope[position] == rule.inputs[0]]
                [word_bytes(scope_size), word_bytes(positions)]
            for example in 0..<goal.answers.count |ports: mutable darray[darray[u8]] = head| -> ports:
                ports.push(goal.answers[example])
                ports.extend(goal.inputs[example])
                ports.extend(hint[example])

        def word_bytes(words: darray[i64]&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            [((words[place / 8] >> (8 * (place % 8).i64())) & 255).u8() for place in 0..<(8 * words.count)]

        # The slot examples of a witness's answer; none where it gave none or wrote another shape.
        def step_examples(reply: RequestReply, width: usize) -> darray[darray[darray[u8]]]? can[Memory.Allocate, Abort.Panic]:
            return null if not reply.answered
            examples: darray[darray[darray[u8]]] = [sequence_parts(item, 0, item.count.i64()) for item in sequence_parts(reply.value, 0, reply.value.count.i64())]
            return null if examples.count == 0 or any example in examples where example.count != width
            examples

        # The oracle's answer on one input given as its scope values, or none where it refuses.
        def oracle_answer(oracle: Loaded, values: darray[darray[u8]]&) -> darray[u8]? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            length, answer =
                storage: darray[u8] = joined(values)
                edges: darray[i64] = port_edges(values)
                while true |room: mutable i64 = 256, answer: mutable darray[u8] = [], status: mutable i64 = -1| -> (status, answer):
                    answer <- [0.u8() for _ in 0..<room]
                    status <- oracle.step.call_as[fn(u8&, usize, i64&, usize, i64&, usize, mutable u8&, usize) -> i64](&storage[0], storage.count, &edges[0], values.count, &edges[1], values.count, &answer[0], room.usize()) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                    break if status >= -1
                    room <- (-2 - status if -2 - status > room else 2 * room)
            return null if length < 0 or length > answer.count.i64()
            [byte for byte in answer[0..<length.usize()]]
