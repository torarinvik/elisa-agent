"""
Experts with slots in the witness search (witness_search.elisa.inc), as `nca.learning.witness.propose`
tries them with argument hints. A hint gives each of an expert's inputs a value on every
example: a scope input of its type, or a constant rule's value. A decomposition of an expert
with one slot comes from its `nca_slot_witness_v1` on the goal's answers and a hint: the hint's
values become the goals of its inputs, and the slot's examples the goal of its slot, whose scope
is the slot's inputs. A route with slots is checked by running it: an expert's `nca_step_v3`
calls its slots through a frame that runs each slot's route on the arguments it is given.
"""
extend Native:
    private:
        # A slot's input types and output type, universe indices under the rule's binding.
        struct SlotSignature:
            inputs: darray[i64]
            output: i64

        # What a slot call runs: the experts, a route, where each slot's route starts in it and
        # the most bytes an answer may take.
        struct SlotFrame:
            experts: darray[SearchExpert]
            route: darray[i64]
            slots: darray[i64]
            room: i64

        # The route's value on one example's inputs, or none where a step declines, an answer
        # takes more than `room` bytes or the route names an input the example lacks.
        def evaluated(experts: darray[SearchExpert]&, route: darray[i64]&, at: i64, inputs: darray[darray[u8]]&, room: i64) -> darray[u8]? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            if route[at] < 0:
                return null if -1 - route[at] >= inputs.count.i64()
                return [byte for byte in inputs[-1 - route[at]]]
            expert: SearchExpert = experts[route[at]]
            children: darray[i64] = child_starts(experts, route, at)
            arguments, failed =
                for child in children[0:expert.inputs.usize()] |values: mutable darray[darray[u8]] = [], failed: mutable bool = false| -> (values, failed):
                    if evaluated(experts, route, child, inputs, room) is value:
                        values.push(value)
                    else:
                        failed <- true
                        break
            return null if failed
            return stepped(expert, arguments, room.usize()) if not expert.slotted
            frame: mutable SlotFrame = SlotFrame{experts: [each for each in experts], route: [step for step in route], slots: [child for child in children[expert.inputs.usize():children.count]], room: room}
            slot_stepped(expert, arguments, &frame)

        # Where the route starting at `at` ends.
        def route_end(experts: darray[SearchExpert]&, route: darray[i64]&, at: i64) -> i64 can[Abort.Panic]:
            return at + 1 if route[at] < 0
            expert: SearchExpert = experts[route[at]]
            (route_end(experts, route, end) for _ in 0..<(expert.inputs + expert.slots) with end: i64 = at + 1 + expert.variables)

        # Where each input's and then each slot's route starts, for the application at `at`.
        def child_starts(experts: darray[SearchExpert]&, route: darray[i64]&, at: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            expert: SearchExpert = experts[route[at]]
            for _ in 0..<(expert.inputs + expert.slots) |starts: mutable darray[i64] = [], cursor: mutable i64 = at + 1 + expert.variables| -> starts:
                starts.push(cursor)
                cursor <- route_end(experts, route, cursor)

        # A version 3 step's answer on `arguments`, its slots answered through the frame.
        def slot_stepped(expert: SearchExpert&, arguments: darray[darray[u8]]&, frame: mutable SlotFrame&) -> darray[u8]? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            output: mutable darray[u8] = [0.u8() for _ in 0..<frame.room]
            written: i64 =
                storage: darray[u8] = joined(arguments)
                stops: darray[i64] = bounds(arguments, false)
                starts: darray[i64] = bounds(arguments, true)
                chance: mutable f64 = 0.0
                table: SlotCalls =
                    context: mutable void&? = frame.cast[mutable void&?] can Unsafe.PointerCast
                    SlotCalls{context: context, slots: expert.slots, call: frame_call}
                expert.step.step.call_as[fn(u8&, usize, i64&, usize, i64&, usize, u8&, usize, mutable u8&, usize, mutable f64&, SlotCalls&) -> i64](&storage[0], storage.count, &starts[0], arguments.count, &stops[0], arguments.count, &storage[0], 0.usize(), &output[0], frame.room.usize(), &chance, &table) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
            [output[index] for index in 0..<written] if written > 0 and written <= frame.room else null

        # A slot call from an expert: the frame's route for the slot on the given arguments.
        def frame_call(context: mutable void&?, slot: i64, storage: view[u8], starts: view[i64], stops: view[i64], output: mutable view[u8], confidence: mutable f64&) -> i64 can[Abort.Panic, Memory.Allocate]:
            confidence <- 0.0
            if context is place:
                answer: darray[u8]? =
                    frame: mutable SlotFrame& = place.cast[mutable SlotFrame&] can Unsafe.PointerCast
                    slot_answer(frame, slot, storage, starts, stops) can[Unsafe.PointerCast, Unsafe.PointerArithmetic, Global{Read,Write}]
                if answer is value:
                    return -1 if value.count > output.len
                    _ =
                        for position, byte in value.enumerate() |output|:
                            output[position] <- byte
                    confidence <- 1.0
                    return value.count.i64()
            -1

        def slot_answer(frame: SlotFrame&, slot: i64, storage: view[u8], starts: view[i64], stops: view[i64]) -> darray[u8]? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return null if slot < 0 or slot >= frame.slots.count.i64() or starts.len != stops.len or any position in 0..<starts.len where starts[position] < 0 or starts[position] > stops[position] or stops[position] > storage.len.i64()
            inputs: darray[darray[u8]] = [[byte for byte in storage[starts[position].usize():stops[position].usize()]] for position in 0..<starts.len]
            evaluated(frame.experts, frame.route, frame.slots[slot], inputs, frame.room)

        # Whether the route answers every example as the goal does.
        def route_reproduces(context: SearchContext&, route: darray[i64]&, goal: Goal&) -> bool can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            all example in 0..<goal.answers.count where answers_with(evaluated(context.experts, route, 0, goal.inputs[example], context.fallback.value_room), goal.answers[example])

        def answers_with(value: darray[u8]?, answer: darray[u8]&) -> bool can[Abort.Panic]:
            if value is found:
                return same_bytes(found, answer)
            false

        # Every hint of the rule's inputs after the one without, each an expansion, in the order
        # Python's `product` gives them (the last input fastest), until one gives a route.
        def hinted(context: SearchContext&, entering: Solved, index: i64, rule: SearchRule&, goal: Goal&, fuel: i64) -> Solved can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            charged: Charged = charged_hints(context, entering, goal, rule.inputs)
            candidates: darray[darray[darray[darray[u8]]]] = charged.candidates
            choices: i64 = (product * options.count.i64() for options in candidates with product: i64 = 1) if charged.complete else 0
            numbered: darray[darray[i64]] = [[option.i64() for option in 0..<options.count] for options in candidates]
            for choice in 0..<choices |solved: mutable Solved = charged.solved| -> solved:
                solved <- spent(solved)
                break if solved.stopped
                solved <-
                    hint: darray[darray[darray[u8]]] =
                        positions: darray[i64] = chosen(numbered, choice)
                        [[candidates[input][positions[input]][example] for input in 0..<candidates.count] for example in 0..<goal.answers.count]
                    decomposed(context, solved, index, rule, goal, fuel, hint, true)
                break if solved.route.count > 0 or solved.stopped

        # The values on every example of each hint of type `kind`: the scope inputs of that type,
        # then each constant rule's value, in rule order, where its step answers.
        def hint_columns(context: SearchContext&, goal: Goal&, kind: i64) -> darray[darray[darray[u8]]] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for rule in context.rules |columns: mutable darray[darray[darray[u8]]] = [[goal.inputs[example][position] for example in 0..<goal.answers.count] for position in 0..<goal.scope.count if goal.scope[position] == kind]| -> columns:
                continue if rule.phase != ConstantPhase or rule.output != kind
                if stepped(context.experts[rule.expert], no_arguments(), context.fallback.value_room.usize()) is value:
                    columns.push([value for _ in 0..<goal.answers.count])

        # The decomposition a slot expert's witness gives for the hint, an expansion, with the
        # hint's values as its input goals and the slot's examples as its slot goal.
        def slot_split(context: SearchContext&, entering: Solved, rule: SearchRule&, goal: Goal&, fuel: i64, hint: darray[darray[darray[u8]]]&) -> Solved can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            asked, offered = offered_examples(context, entering, rule, goal, hint)
            slot: Goal =
                examples: darray[darray[darray[u8]]] = get offered else return asked
                Goal{scope: [kind for kind in rule.slots[0].inputs], inputs: [[part for part in example[0:(example.count - 1)]] for example in examples], output: rule.slots[0].output, answers: [example[example.count - 1] for example in examples]}
            solved: Solved = spent(asked)
            return solved if solved.stopped
            for input in 0..<(rule.inputs.count + 1) |found: mutable Solved = Solved{state: solved.state, route: [], stopped: false}, routes: mutable darray[i64] = [entry for entry in rule.head], complete: mutable bool = true| -> Solved{state: found.state, route: (routes if complete and route_reproduces(context, routes, goal) else []), stopped: false}:
                found <-
                    child: Goal = slot if input == rule.inputs.count else Goal{scope: goal.scope, inputs: goal.inputs, output: rule.inputs[input], answers: [hint[example][input] for example in 0..<goal.answers.count]}
                    solve(context, found, child, fuel - 1)
                complete <- found.route.count > 0
                break if not complete
                routes.extend(found.route)

        # The slot examples the expert's query witness gives (queried_witness.elisa.inc), or else
        # its slot witness, with the state after any questions asked.
        def offered_examples(context: SearchContext&, entering: Solved, rule: SearchRule&, goal: Goal&, hint: darray[darray[darray[u8]]]&) -> (solved: Solved, examples: darray[darray[darray[u8]]]?) can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            width: usize = rule.slots[0].inputs.count + 1
            if context.experts[rule.expert].query_witness is queries:
                return queried_examples(context, entering, queries, rule, goal, hint, width)
            witness: Loaded = get context.experts[rule.expert].slot_witness else return (entering, null)
            (entering, slot_examples(witness, goal, hint, width))

        # The slot examples the witness gives for the goal's answers and the hint, each its
        # `width` parts (the slot's inputs, then its answer); none where it gives no
        # decomposition or writes another shape.
        def slot_examples(witness: Loaded, goal: Goal&, hint: darray[darray[darray[u8]]]&, width: usize) -> darray[darray[darray[u8]]]? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            count, goals, ends =
                ports: darray[darray[u8]] =
                    for example in 0..<goal.answers.count |ports: mutable darray[darray[u8]] = []| -> ports:
                        ports.push(goal.answers[example])
                        ports.extend(hint[example])
                storage: darray[u8] = joined(ports)
                stops: darray[i64] = bounds(ports, false)
                starts: darray[i64] = bounds(ports, true)
                while true |room: mutable i64 = 2 * storage.count.i64() + 64, goals: mutable darray[u8] = [], ends: mutable darray[i64] = [], status: mutable i64 = -1| -> (status, goals, ends):
                    goals <- [0.u8() for _ in 0..<room]
                    ends <- [0 for _ in 0..<(room / 8 + 1)]
                    status <- witness.step.call_as[fn(u8&, usize, i64&, usize, i64&, usize, mutable u8&, usize, mutable i64&, usize) -> i64](&storage[0], storage.count, &starts[0], ports.count, &stops[0], ports.count, &goals[0], room.usize(), &ends[0], ends.count) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                    break if status >= -1
                    room <- (-2 - status if -2 - status > room else 2 * room)
            return null if count < 0
            for example in 0..<count |found: mutable darray[darray[darray[u8]]] = []| -> found:
                parts: darray[darray[u8]] = sequence_parts(goals, (ends[example - 1] if example > 0 else 0), ends[example])
                return null if parts.count != width
                found.push(parts)

        # The parts of the packed sequence in `bytes` from `first` to `last`: its count, then
        # each part's length and bytes; no parts where it is malformed.
        def sequence_parts(bytes: darray[u8]&, first: i64, last: i64) -> darray[darray[u8]] can[Memory.Allocate, Abort.Panic]:
            return [] if first < 0 or first + 8 > last or last > bytes.count.i64()
            parts, end =
                for _ in 0..<word(bytes, first) |parts: mutable darray[darray[u8]] = [], at: mutable i64 = first + 8| -> (parts, at):
                    break if at + 8 > last or word(bytes, at) < 0 or at + 8 + word(bytes, at) > last
                    parts.push([bytes[position.usize()] for position in (at + 8)..<(at + 8 + word(bytes, at))])
                    at <- at + 8 + word(bytes, at)
            parts if end == last and parts.count.i64() == word(bytes, first) else []

        # The little-endian word at `at`.
        def word(bytes: darray[u8]&, at: i64) -> i64 can[Abort.Panic]:
            (value | (bytes[(at + position).usize()].i64() << (8 * position)) for position in 0..<8 with value: i64 = 0)

        # A rule's slot signatures from `at`: their count, then each one's input count, input
        # types and output type, and where they end.
        def slot_signatures(record: view[i64], at: usize) -> (signatures: darray[SlotSignature], end: usize) error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if at >= record.len or record[at] < 0
            for _ in 0..<record[at] |signatures: mutable darray[SlotSignature] = [], cursor: mutable usize = at + 1| -> (signatures, cursor):
                raise EpisodeError.InvalidContract if cursor >= record.len or record[cursor] < 0 or cursor + 2 + record[cursor].usize() > record.len
                signatures.push(SlotSignature{inputs: [kind for kind in record[(cursor + 1):(cursor + 1 + record[cursor].usize())]], output: record[cursor + 1 + record[cursor].usize()]})
                cursor <- cursor + 2 + record[cursor].usize()
