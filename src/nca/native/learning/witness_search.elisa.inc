"""
Witness search over ground rules without slots (§20, `nca.learning.witness.propose`), as one
native call. A goal is a scope of input types, each example's values for them, an output type
and the value each example's answer must have; the goals a decomposition makes for an expert's
inputs keep their parent's scope. For a goal the search tries, in order, an
input already holding every answer, a rule without inputs, one rule applied to inputs, and then
each rule's example decompositions: an expert's `nca_witness_v1` gives one, `nca_witness_next_v1`
gives them one per call. Each decomposition's goals are solved with one less fuel, and the
application is kept where the expert's `nca_step_v2` reproduces every answer from them. A goal
whose rules give no route, without the expansions running out, is handed to the bottom-up
enumeration (enumeration.elisa.inc) where the caller gives it one.
Successes are remembered by goal and fuel, a goal already being solved is not entered again,
and every goal, rule, argument choice and decomposition spends one expansion; running out
abandons the goal, as Python's `spend` does. Values are opaque bytes the caller encoded.

A route is written in preorder: `-1 - p` for its goal's scope input p, or an expert's index,
the universe index of each of its variables in sorted name order, then the routes of its
inputs; the enumeration writes its routes the same way.
"""
extend Native:
    private:
        # Where a rule is tried; a rule record names its phase by these values.
        const enum RulePhase of i64:
            # Without inputs.
            Constant = 0
            # Applied to inputs.
            Applied = 1
            # Decomposed by a witness.
            Decomposed = 2

        # A ground rule: its expert, output type and phase, the route entries naming it (the
        # expert and its binding) and its input types.
        struct SearchRule:
            expert: i64
            output: i64
            phase: RulePhase
            head: darray[i64]
            inputs: darray[i64]
            slots: darray[SlotSignature]

        enum WitnessSource:
            Single(entry: void&)
            Resumable(entry: void&)

        struct SearchExpert:
            step: BoundStep
            witness: WitnessSource?
            slot_witness: Loaded?
            query_witness: RequestLibrary?
            variables: i64
            inputs: i64
            slots: i64

        # The experts and rules, and the enumeration a goal without a rule's route falls back on:
        # experts, patterns and universe with no examples, the largest size and the work it may
        # spend on each goal, none where `fallback_size` is 0.
        struct SearchContext:
            experts: darray[SearchExpert]
            rules: darray[SearchRule]
            fallback: EnumerationSpace
            fallback_size: i64
            fallback_work: i64
            hinted: bool
            # Who answers a query witness's questions about the task's own goal, and how many
            # answers it may give in one search (queried_witness.elisa.inc).
            oracle: Loaded?
            query_limit: i64

        # A goal: its scope's input types, each example's values for them in scope order, its
        # output type and every example's answer.
        struct Goal:
            scope: darray[i64]
            inputs: darray[darray[darray[u8]]]
            output: i64
            answers: darray[darray[u8]]

        struct Remembered:
            goal: Goal
            fuel: i64
            route: darray[i64]

        # A search's memo, the goals being solved and the expansions left, and what rounds of
        # deepening share (witness_rounds.elisa.inc): the work spent and its limit, the most a
        # fallback may spend, the fallbacks that failed and the hint values already computed.
        struct SearchState:
            memo: mutable darray[Remembered]
            active: mutable darray[Goal]
            remaining: mutable i64
            shared: mutable SharedWork

        # A phase's outcome: the state, the route found (empty where none) and whether the
        # expansions ran out, which abandons the goal.
        struct Solved:
            state: mutable SearchState
            route: mutable darray[i64]
            stopped: mutable bool

        def same_bytes(left: darray[u8]&, right: darray[u8]&) -> bool can[Abort.Panic]:
            left.count == right.count and all index in 0..<left.count where left[index] == right[index]

        def same_goal(left: Goal&, right: Goal&) -> bool can[Abort.Panic]:
            left.output == right.output and left.answers.count == right.answers.count and left.scope.count == right.scope.count and (all position in 0..<left.scope.count where left.scope[position] == right.scope[position]) and (all index in 0..<left.answers.count where same_bytes(left.answers[index], right.answers[index]) and all position in 0..<left.scope.count where same_bytes(left.inputs[index][position], right.inputs[index][position]))

        # A goal's route with `fuel` levels left, threading `entering`'s state; never stopped, as a
        # failed goal does not abandon its parent.
        def solve(context: SearchContext&, entering: Solved, goal: Goal, fuel: i64) -> Solved can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            result: mutable Solved =
                started: mutable Solved = spent(Solved{state: entering.state, route: [], stopped: false})
                return Solved{state: started.state, route: [], stopped: false} if fuel <= 0 or started.stopped
                if recalled(started.state, goal, fuel) is route:
                    return Solved{state: started.state, route: route, stopped: false}
                return started if any pending in started.state.active where same_goal(pending, goal)
                started <- entered(started, goal)
                searched(context, started, goal, fuel)
            result <- finished(result, goal, fuel)
            result

        # The route remembered for the goal at this fuel, if any.
        def recalled(state: SearchState&, goal: Goal&, fuel: i64) -> darray[i64]? can[Memory.Allocate, Abort.Panic]:
            remembered: i64 = (found if found >= 0 or entry.fuel != fuel or not same_goal(entry.goal, goal) else index.i64() for index, entry in state.memo.enumerate() with found: i64 = -1)
            [step for step in state.memo[remembered].route] if remembered >= 0 else null

        # The first scope input whose values are the goal's answers, if any.
        def given_input(goal: Goal&) -> i64?:
            found: i64 = (found if found >= 0 or goal.scope[position] != goal.output or not all example in 0..<goal.answers.count where same_bytes(goal.inputs[example][position], goal.answers[example]) else position.i64() for position in 0..<goal.scope.count with found: i64 = -1)
            found if found >= 0 else null

        def entered(solved: lmut Solved, goal: Goal) -> void can[Memory.Allocate]:
            solved.state.active <- solved.state.active.push(goal)

        def finished(solved: lmut Solved, goal: Goal, fuel: i64) -> void can[Memory.Allocate, Abort.Panic]:
            _ = solved.state.active.pop()
            solved.state.memo <- solved.state.memo.push(Remembered{goal: goal, fuel: fuel, route: solved.route}) if solved.route.count > 0 else solved.state.memo
            solved.stopped <- false

        # One expansion spent, or the outcome stopped where none is left.
        def spent(solved: mutable Solved) -> Solved:
            solved.stopped <- solved.state.remaining <= 0 or solved.state.shared.work >= solved.state.shared.limit
            solved.state.remaining <- solved.state.remaining - (0 if solved.stopped else 1)
            solved.state.shared.work <- solved.state.shared.work + (0 if solved.stopped else 1)
            solved

        def searched(context: SearchContext&, entering: Solved, goal: Goal, fuel: i64) -> Solved can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            if given_input(goal) is given:
                return Solved{state: entering.state, route: [-1 - given], stopped: false}
            decomposed: mutable Solved =
                applied: Solved =
                    constant: Solved = phase(context, entering, goal, fuel, RulePhase.Constant)
                    return constant if constant.route.count > 0 or constant.stopped
                    phase(context, constant, goal, fuel, RulePhase.Applied)
                return applied if applied.route.count > 0 or applied.stopped
                phase(context, applied, goal, fuel, RulePhase.Decomposed)
            return decomposed if decomposed.route.count > 0 or decomposed.stopped or context.fallback_size == 0
            decomposed <- fallen_back(context, decomposed, goal)
            decomposed

        # The enumeration's route for the goal, empty where it finds none or its work runs out.
        # It may spend the fallback cap or the shared work left, whichever is less, and is not
        # run again on a goal where it failed with as much; its work is shared work.
        def fallen_back(context: SearchContext&, entering: lmut Solved, goal: Goal&) -> void can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            allowed: i64 = fallback_allowance(entering.state.shared)
            return if allowed <= 0 or goal.answers.count == 0 or goal.output >= context.fallback.universe.count.i64() or (any kind in goal.scope where kind >= context.fallback.universe.count.i64()) or failed_before(entering.state.shared, goal, allowed)
            entering.stopped <- false
            entering.route <- |entering|
                outcome: (work: i64, route: darray[i64]) = fallback_route(context, goal, allowed)
                entering.state.shared.work <- entering.state.shared.work + outcome.work
                outcome.route
            if entering.route.count == 0:
                entering.state.shared.failed <- entering.state.shared.failed.push(FailedFallback{goal: Goal{scope: [kind for kind in goal.scope], inputs: [[[byte for byte in value] for value in example] for example in goal.inputs], output: goal.output, answers: [[byte for byte in answer] for answer in goal.answers]}, allowed: allowed})

        # The enumeration's work and route for the goal, empty where it finds none or its work
        # runs out. Its tables live in this function's arena, freed when it returns, so a
        # search's many fallbacks do not hold their tables until the search ends.
        def fallback_route(context: SearchContext&, goal: Goal&, allowed: i64) -> (work: i64, route: darray[i64]) can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            searched: EnumerationState =
                space: EnumerationSpace = EnumerationSpace{experts: [expert for expert in context.fallback.experts], patterns: [pattern for pattern in context.fallback.patterns], arities: [arity for arity in context.fallback.arities], universe: [kind for kind in context.fallback.universe], scope: [kind for kind in goal.scope], target: goal.output, inputs: [[value for value in example] for example in goal.inputs], labels: [answer for answer in goal.answers], value_room: context.fallback.value_room}
                enumerated(space, EnumerationState{kept: [], classes: [[] for _ in space.universe], layers: [[[] for _ in space.universe] for _ in 0..<(context.fallback_size + 1)], work: 0, limit: allowed, candidates: 0, evaluations: 0, exhausted: false, found: []}, context.fallback_size)
            (searched.work, ([] if searched.exhausted else [entry for entry in searched.found]))

        # Every rule of `kind` producing the goal's type, in order, until one gives a route or the
        # expansions run out.
        def phase(context: SearchContext&, entering: Solved, goal: Goal, fuel: i64, kind: RulePhase) -> Solved can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for index, rule in context.rules.enumerate() |solved: mutable Solved = Solved{state: entering.state, route: [], stopped: false}| -> solved:
                continue if rule.phase != kind or rule.output != goal.output
                solved <- spent(solved)
                break if solved.stopped
                solved <- tried(context, solved, index.i64(), rule, goal, fuel)
                break if solved.route.count > 0 or solved.stopped

        def tried(context: SearchContext&, solved: Solved, index: i64, rule: SearchRule&, goal: Goal&, fuel: i64) -> Solved can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return Solved{state: solved.state, route: ([entry for entry in rule.head] if reproduces(context, rule, unargued(goal), goal) else []), stopped: false} if rule.phase == RulePhase.Constant
            return applications(context, solved, index, rule, goal) if rule.phase == RulePhase.Applied
            split(context, spent(solved), index, rule, goal, fuel)

        def unargued(goal: Goal&) -> darray[darray[darray[u8]]] can[Memory.Allocate]:
            [no_arguments() for _ in 0..<goal.answers.count]

        def no_arguments() -> darray[darray[u8]]:
            []

        # The rule applied to scope inputs of its input types, every choice in the order Python's
        # `product` gives them (the last input fastest), each choice an expansion.
        def applications(context: SearchContext&, entering: Solved, index: i64, rule: SearchRule&, goal: Goal&) -> Solved can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            candidates: darray[darray[i64]] = [[position.i64() for position in 0..<goal.scope.count if goal.scope[position] == wanted] for wanted in rule.inputs]
            choices: i64 = (total * options.count.i64() for options in candidates with total: i64 = 1)
            for choice in 0..<choices |solved: mutable Solved = Solved{state: entering.state, route: [], stopped: false}| -> solved:
                solved <- spent(solved)
                break if solved.stopped
                solved.route <- applied(context, rule, index, chosen(candidates, choice), goal)
                break if solved.route.count > 0

        # The positions of choice `choice` among the candidates, the last input fastest.
        def chosen(candidates: darray[darray[i64]]&, choice: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [candidates[input][((choice / (stride * options.count.i64() for options in candidates[input + 1:candidates.count] with stride: i64 = 1)) % candidates[input].count.i64()).usize()] for input in 0..<candidates.count]

        def applied(context: SearchContext&, rule: SearchRule&, index: i64, positions: darray[i64], goal: Goal&) -> darray[i64] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            applied_route(rule.head, positions) if reproduces(context, rule, inputs_at(goal, positions), goal) else []

        def applied_route(head: darray[i64]&, positions: darray[i64]&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            [(head[entry] if entry < head.count else -1 - positions[entry - head.count]) for entry in 0..<(head.count + positions.count)]

        def inputs_at(goal: Goal&, positions: darray[i64]&) -> darray[darray[darray[u8]]] can[Memory.Allocate, Abort.Panic]:
            [[goal.inputs[example][position.usize()] for position in positions] for example in 0..<goal.inputs.count]

        # A rule's example decompositions, each an expansion, its goals solved with one less fuel.
        # With hints, each hint is tried after the decomposition without one.
        def split(context: SearchContext&, entering: Solved, index: i64, rule: SearchRule&, goal: Goal&, fuel: i64) -> Solved can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return entering if entering.stopped
            unhinted: Solved = decomposed(context, entering, index, rule, goal, fuel, [], false)
            return unhinted if unhinted.route.count > 0 or unhinted.stopped or not context.hinted
            hinted(context, unhinted, index, rule, goal, fuel)

        # The decompositions for one hint, or none: an expert with a slot needs a hint, and an
        # expert without slots decomposes the answers alone, whatever the hint.
        def decomposed(context: SearchContext&, entering: Solved, index: i64, rule: SearchRule&, goal: Goal&, fuel: i64, hint: darray[darray[darray[u8]]], has_hint: bool) -> Solved can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return (slot_split(context, entering, rule, goal, fuel, hint) if has_hint else entering) if rule.slots.count > 0
            witness: WitnessSource = get context.experts[rule.expert].witness else return entering
            while true |solved: mutable Solved = entering, proposal: mutable WitnessProposal = WitnessProposal{status: 0, goals: [], cursor: [0 for _ in 0..<(goal.answers.count + 2)]}| -> solved:
                proposal <- proposed(witness, goal.answers, rule.inputs.count.i64(), proposal.cursor)
                break if proposal.status != 0
                solved <- spent(solved)
                break if solved.stopped
                solved <- children_solved(context, solved, index, rule, goal, proposal.goals, fuel)
                match witness:
                    WitnessSource.Single(_):
                        break
                    WitnessSource.Resumable(_):
                        break if solved.route.count > 0

        def children_solved(context: SearchContext&, entering: Solved, index: i64, rule: SearchRule&, goal: Goal&, answers: darray[darray[darray[u8]]]&, fuel: i64) -> Solved can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            for input in 0..<rule.inputs.count |solved: mutable Solved = Solved{state: entering.state, route: [], stopped: false}, routes: mutable darray[i64] = [entry for entry in rule.head], complete: mutable bool = true| -> Solved{state: solved.state, route: (routes if complete and reproduces(context, rule, by_example(answers, goal), goal) else []), stopped: false}:
                solved <- solve(context, solved, Goal{scope: goal.scope, inputs: goal.inputs, output: rule.inputs[input], answers: answers[input]}, fuel - 1)
                complete <- solved.route.count > 0
                break if not complete
                routes.extend(solved.route)

        # Each example's arguments: every goal's answer for it, in input order.
        def by_example(answers: darray[darray[darray[u8]]]&, goal: Goal&) -> darray[darray[darray[u8]]] can[Memory.Allocate, Abort.Panic]:
            [[answers[input][example] for input in 0..<answers.count] for example in 0..<goal.answers.count]

        struct WitnessProposal:
            status: i64
            goals: darray[darray[darray[u8]]]
            cursor: darray[i64]

        # The witness's next decomposition of `answers` into `arity` goals: status 0 with them, -2
        # once there are no more, -1 where it refuses. Room is offered again while it asks for more,
        # and its enumeration state is left as it was until a decomposition is written.
        def proposed(witness: WitnessSource, answers: darray[darray[u8]]&, arity: i64, cursor: mutable darray[i64]) -> WitnessProposal can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            offered(witness, joined(answers), port_edges(answers), answers.count.i64(), arity, cursor)

        def offered(witness: WitnessSource, storage: darray[u8]&, edges: darray[i64]&, examples: i64, arity: i64, cursor: mutable darray[i64]) -> WitnessProposal can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            while true |room: mutable i64 = 2 * storage.count.i64() + 64, goals: mutable darray[u8] = [], ends: mutable darray[i64] = [], status: mutable i64 = -1| -> WitnessProposal{status: status, goals: (split_goals(goals, ends, arity, examples) if status == 0 else []), cursor: cursor}:
                goals <- [0.u8() for _ in 0..<room]
                ends <- [0 for _ in 0..<(arity * examples + 1)]
                status <-
                    match witness:
                        WitnessSource.Single(entry):
                            entry.call_as[fn(u8&, usize, i64&, usize, i64&, usize, mutable u8&, usize, mutable i64&, usize) -> i64](&storage[0], storage.count, &edges[0], examples.usize(), &edges[1], examples.usize(), &goals[0], room.usize(), &ends[0], (arity * examples).usize()) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                        WitnessSource.Resumable(entry):
                            entry.call_as[fn(u8&, usize, i64&, usize, i64&, usize, mutable i64&, usize, mutable u8&, usize, mutable i64&, usize) -> i64](&storage[0], storage.count, &edges[0], examples.usize(), &edges[1], examples.usize(), &cursor[0], cursor.count, &goals[0], room.usize(), &ends[0], (arity * examples).usize()) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                break if status <= room
                room <- status

        def split_goals(goals: darray[u8]&, ends: darray[i64]&, arity: i64, examples: i64) -> darray[darray[darray[u8]]] can[Memory.Allocate, Abort.Panic]:
            [[[goals[byte.usize()] for byte in (ends[(goal * examples + example - 1).usize()] if goal * examples + example > 0 else 0)..<ends[(goal * examples + example).usize()]] for example in 0..<examples] for goal in 0..<arity]

        # Whether the rule's expert, given each example's arguments, answers as the goal does.
        def reproduces(context: SearchContext&, rule: SearchRule&, arguments: darray[darray[darray[u8]]]&, goal: Goal&) -> bool can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            all example in 0..<goal.answers.count where answered(context.experts[rule.expert], arguments[example], goal.answers[example])

        def answered(expert: SearchExpert&, arguments: darray[darray[u8]]&, answer: darray[u8]&) -> bool can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            output: darray[u8]? = stepped(expert, arguments, 2 * answer.count + 64)
            (get output else []).count == answer.count and same_bytes(get output else [], answer)

        # The step's answer on `arguments`, or none where it declines; `room` is the most bytes
        # an answer that can match may take. The storage starts with one unused byte and the port
        # bounds end with an unused entry, so no buffer passed is empty.
        def stepped(expert: SearchExpert&, arguments: darray[darray[u8]]&, room: usize) -> darray[u8]? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            match expert.step:
                BoundStep.Message(entry):
                    messaged(entry, arguments[0], room) if arguments.count == 1 else null
                BoundStep.Ports(entry):
                    can ExpertPorts with PlainPorts(entry):
                        port_answer(arguments, room, true)
                BoundStep.Slots(_):
                    # Only route evaluation can supply a slot frame.
                    null

        # ABI 2 permits an empty answer. A slot step must supply at least one byte.
        def port_answer(arguments: darray[darray[u8]]&, room: usize, accepts_empty: bool) -> darray[u8]? can[Memory.Allocate, Abort.Panic, ExpertPorts]:
            return null if room == 0
            output: mutable darray[u8] = [0.u8() for _ in 0..<room]
            written: i64 =
                storage = joined(arguments)
                edges = port_edges(arguments)
                confidence: mutable f64 = 0.0
                ExpertPorts.apply(&storage[0], storage.count, &edges[0], &edges[1], arguments.count, &storage[0], 0.usize(), &output[0], output.count, &confidence)
            return null if written < 0 or written.usize() > room or (not accepts_empty and written == 0)
            [byte for byte in output[:written.usize()]]

        # A version 1 step's answer on one message, with no previous output.
        def messaged(entry: void&, message: darray[u8]&, room: usize) -> darray[u8]? can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            return null if room == 0 or message.count == 0
            output: mutable darray[u8] = [0.u8() for _ in 0..<room]
            reply = unary_step(entry, message[:], &message[0], 0, output[:], 0, room)
            [byte for byte in output[:reply.length.usize()]] if reply.length >= 0 else null

        def joined(arguments: darray[darray[u8]]&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            for argument in arguments |storage: mutable darray[u8] = [0]| -> storage:
                storage.extend(argument)

        # Adjacent ports share an edge. Their starts and stops are overlapping read-only
        # spans one word apart. Keep both addresses valid even for a nullary invocation.
        def port_edges(arguments: darray[darray[u8]]&) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            for index, argument in arguments.enumerate() |edges: mutable darray[i64] = [1 for _ in 0..<(arguments.count + 2)]| -> edges:
                edges[index + 1] <- edges[index] + argument.count.i64()

    public:
        # The routes of many searches sharing experts, rules and a contract, written one after
        # another to `routes`, route t ending at `route_ends[t]` and empty where none was found.
        # Returns the entries written, or -2 minus the entries needed where `routes` is too small.
        # Experts are zero-ended library paths, one ending at each of `path_ends`, and `shapes`
        # holds each one's variable, input and slot counts. Rule r's columns, up to
        # `rule_ends[r]`, are its expert, output type, phase, variable count, the universe index
        # of each variable, its input count and input types, then its slot count and each slot's
        # input count, input types and output type. Types are universe indices. With `hinted`,
        # each decomposed rule is also tried with every hint of its inputs (slot_witness.elisa.inc). Each
        # example's values, one ending at each of `value_ends`, are its scope values and then its
        # answer; search t's examples end at example `target_ends[t]`. A goal without a rule's
        # route falls back on the enumeration over `patterns` (as `enumerate_routes` reads them)
        # up to `fallback_size`, spending at most `fallback_work` and failing an answer longer than
        # `value_room` bytes; a `fallback_size` of 0 has none.
        def search_witnesses(paths: view[u8], path_ends: view[i64], shapes: view[i64], rule_columns: view[i64], rule_ends: view[i64], patterns: EnumerationTables, fallback_size: i64, fallback_work: i64, value_room: i64, hinted: bool, scope: view[i64], goal: i64, values: view[u8], value_ends: view[i64], target_ends: view[i64], depth: i64, expansions: i64, oracle_path: view[u8], query_limit: i64, routes: mutable view[i64], route_ends: mutable view[i64]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            found = try witness_routes(paths, path_ends, shapes, rule_columns, rule_ends, patterns, fallback_size, fallback_work, value_room, hinted, scope, goal, values, value_ends, target_ends, depth, expansions, oracle_path, query_limit, route_ends.len) can Global{Read,Write}
            can WitnessOutput with BoundedWitnesses(routes):
                written: i64 = (try publish_witness_routes(found, route_ends)).i64()
                return written if written.usize() <= routes.len else -2 - written

        # Own the output when the caller cannot bound the winning routes. Words in
        # the returned bytes have the host's native i64 representation.
        def search_witnesses_packed(paths: view[u8], path_ends: view[i64], shapes: view[i64], rule_columns: view[i64], rule_ends: view[i64], patterns: EnumerationTables, fallback_size: i64, fallback_work: i64, value_room: i64, hinted: bool, scope: view[i64], goal: i64, values: view[u8], value_ends: view[i64], target_ends: view[i64], depth: i64, expansions: i64, oracle_path: view[u8], query_limit: i64, room: usize, route_ends: mutable view[i64]) -> darray[u8] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.ResourceLimit if room > MaxWitnessWords
            found = try witness_routes(paths, path_ends, shapes, rule_columns, rule_ends, patterns, fallback_size, fallback_work, value_room, hinted, scope, goal, values, value_ends, target_ends, depth, expansions, oracle_path, query_limit, route_ends.len) can Global{Read,Write}
            output: mutable darray[u8] = []
            output <- output.reserve(room * size_of(i64))
            _ = |output, route_ends|
                can WitnessOutput with PackedWitnesses(&output):
                    _ = try publish_witness_routes(found, route_ends) can Unsafe.PointerCast
            output

    private:
        const MaxWitnessWords: usize = 0x0FFFFFFFFFFFFFFF.usize()

        effect WitnessOutput:
            def write(start: usize, route: view[i64]) -> void

        handler static BoundedWitnesses(output: mutable view[i64]) for WitnessOutput:
            def write(start: usize, route: view[i64]) -> void:
                for index, word in route.enumerate() |output|:
                    output[start + index] <- word if start + index < output.len

        handler static PackedWitnesses(output: mutable darray[u8]&) for WitnessOutput:
            def write(start: usize, route: view[i64]) -> void:
                return if route.len == 0
                bytes: view[u8] =
                    first: u8& = (&route[0]).cast[u8&] can Unsafe.PointerCast
                    DynArrayView{data: first, len: route.len * size_of(i64)}
                output.extend(bytes)

        def publish_witness_routes(found: darray[darray[i64]]&, ends: mutable view[i64]) -> usize error[EpisodeError] can[WitnessOutput, Abort.Panic]:
            requires found.count == ends.len
            for target, route in found.enumerate() |ends, written: mutable usize = 0| -> written:
                raise EpisodeError.ResourceLimit if route.count > MaxWitnessWords - written
                WitnessOutput.write(written, route[:])
                written <- written + route.count
                ends[target] <- written.i64()

        def witness_routes(paths: view[u8], path_ends: view[i64], shapes: view[i64], rule_columns: view[i64], rule_ends: view[i64], patterns: EnumerationTables, fallback_size: i64, fallback_work: i64, value_room: i64, hinted: bool, scope: view[i64], goal: i64, values: view[u8], value_ends: view[i64], target_ends: view[i64], depth: i64, expansions: i64, oracle_path: view[u8], query_limit: i64, outputs: usize) -> darray[darray[i64]] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            ensure result.count == outputs
            raise EpisodeError.InvalidContract if:
                depth < 1 or expansions < 1 or query_limit < 0 or scope.len == 0 or value_ends.len % (scope.len + 1) != 0 or outputs != target_ends.len or fallback_size < 0 or fallback_work < 1 or value_room < 1
                not all index in 0..<target_ends.len where target_ends[index] > (target_ends[index - 1] if index > 0 else 0) and target_ends[index].usize() <= value_ends.len / (scope.len + 1)
            try check_packed(values, value_ends)
            found: darray[darray[i64]] =
                library: SearchContext = try asking_library(try search_library(paths, path_ends, shapes, rule_columns, rule_ends, patterns, fallback_size, fallback_work, value_room, hinted), oracle_path, query_limit) can Global{Read,Write}
                [searched_target(library, scope, values, value_ends, (target_ends[target - 1] if target > 0 else 0).usize(), target_ends[target].usize(), goal, depth, expansions) for target in 0..<target_ends.len]
            raise EpisodeError.ReleaseFailed if not (settled() can Global{Read,Write})
            found

        def value_at(values: view[u8], ends: view[i64], index: usize) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            [byte for byte in values[(ends[index - 1] if index > 0 else 0).usize():ends[index].usize()]]

        # The experts and rules every search shares.
        def search_library(paths: view[u8], path_ends: view[i64], shapes: view[i64], rule_columns: view[i64], rule_ends: view[i64], patterns: EnumerationTables, fallback_size: i64, fallback_work: i64, value_room: i64, hinted: bool) -> SearchContext error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise EpisodeError.InvalidContract if shapes.len != 3 * path_ends.len
            experts: darray[SearchExpert] = [(try search_expert(paths, path_ends, index, shapes[3 * index], shapes[3 * index + 1], shapes[3 * index + 2]) can Global{Read,Write}) for index in 0..<path_ends.len]
            rules: darray[SearchRule] = [try search_rule(rule_columns, rule_ends, index, experts) for index in 0..<rule_ends.len]
            fallback: EnumerationSpace = try enumeration_library([expert for expert in experts], patterns, value_room)
            SearchContext{experts: experts, rules: rules, fallback: fallback, fallback_size: fallback_size, fallback_work: fallback_work, hinted: hinted, oracle: null, query_limit: 0}

        # One search's route over examples `first` up to `last`, empty where none was found; its
        # memo and expansions are its own.
        def searched_target(library: SearchContext&, scope: view[i64], values: view[u8], value_ends: view[i64], first: usize, last: usize, goal: i64, depth: i64, expansions: i64) -> darray[i64] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            target: Goal = target_goal(scope, values, value_ends, first, last, goal)
            solve(library, Solved{state: SearchState{memo: [], active: [], remaining: expansions, shared: unlimited(library.fallback_work, target)}, route: [], stopped: false}, target, depth).route

        # The goal of a search over examples `first` up to `last`, each its scope values and then
        # its answer.
        def target_goal(scope: view[i64], values: view[u8], value_ends: view[i64], first: usize, last: usize, goal: i64) -> Goal can[Memory.Allocate, Abort.Panic]:
            width: usize = scope.len + 1
            Goal{scope: [kind for kind in scope], inputs: [[value_at(values, value_ends, example * width + position) for position in 0..<scope.len] for example in first..<last], output: goal, answers: [value_at(values, value_ends, example * width + scope.len) for example in first..<last]}

        # Expert `index`: its step, and its witness where it exports one.
        def search_expert(paths: view[u8], path_ends: view[i64], index: usize, variables: i64 = 0, inputs: i64 = 0, slots: i64 = 0) -> SearchExpert error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise EpisodeError.InvalidContract if variables < 0 or inputs < 0 or slots < 0
            path: cstr =
                first: i64 = path_ends[index - 1] if index > 0 else 0
                raise EpisodeError.InvalidContract if path_ends[index] <= first or path_ends[index].usize() > paths.len
                try library_path(paths[first.usize():path_ends[index].usize()])
            if slots > 0:
                if (load(path, "nca_step_v3") can Global{Read,Write}) is slotted:
                    return witnessed(path, slotted.handle, BoundStep.Slots(slotted.step), variables, inputs, slots) can Global{Read,Write}
                raise EpisodeError.InvalidContract
            if (load(path, "nca_step_v2") can Global{Read,Write}) is ported:
                return witnessed(path, ported.handle, BoundStep.Ports(ported.step), variables, inputs, slots) can Global{Read,Write}
            step: Loaded =
                messaged: Loaded? = load(path, "nca_step_v1") can Global{Read,Write}
                get messaged else raise EpisodeError.Unavailable
            witnessed(path, step.handle, BoundStep.Message(step.step), variables, inputs, slots) can Global{Read,Write}

        def witnessed(path: cstr, handle: void&, step: BoundStep, variables: i64, inputs: i64, slots: i64) -> SearchExpert can[Memory.Allocate, Abort.Panic]:
            slot_witness: Loaded? = load(path, "nca_slot_witness_v1") can Global{Read,Write}
            query_witness: RequestLibrary? = ForeignRequests::entries(handle, "nca_query_witness_v2")
            SearchExpert{step: step, witness: (witness_source(path) can Global{Read,Write}), slot_witness: slot_witness, query_witness: query_witness, variables: variables, inputs: inputs, slots: slots}

        def witness_source(path: cstr) -> WitnessSource? can[Memory.Allocate, Abort.Panic]:
            if (load(path, "nca_witness_v1") can Global{Read,Write}) is single:
                return WitnessSource.Single(single.step)
            if (load(path, "nca_witness_next_v1") can Global{Read,Write}) is resumable:
                return WitnessSource.Resumable(resumable.step)
            null

        # Rule `index`; a decomposed rule's expert must export a witness.
        def search_rule(columns: view[i64], ends: view[i64], index: usize, experts: darray[SearchExpert]&) -> SearchRule error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            record: view[i64] =
                first: i64 = ends[index - 1] if index > 0 else 0
                raise EpisodeError.InvalidContract if ends[index] < first + 6 or ends[index].usize() > columns.len
                columns[first.usize():ends[index].usize()]
            rule_phase: RulePhase = get RulePhase.from_value(record[2]) else raise EpisodeError.InvalidContract
            raise EpisodeError.InvalidContract if record[0] < 0 or record[0].usize() >= experts.count or record[3] != experts[record[0]].variables or 5 + record[3].usize() > record.len
            inputs_at: usize = 4 + record[3].usize()
            raise EpisodeError.InvalidContract if record[inputs_at] != experts[record[0]].inputs or inputs_at + 2 + record[inputs_at].usize() > record.len
            signatures, end = try slot_signatures(record, inputs_at + 1 + record[inputs_at].usize())
            raise EpisodeError.InvalidContract if end != record.len or signatures.count.i64() != experts[record[0]].slots
            raise EpisodeError.Unavailable if rule_phase == RulePhase.Decomposed and (experts[record[0]].witness == null if signatures.count == 0 else ((experts[record[0]].slot_witness == null and experts[record[0]].query_witness == null) or signatures.count != 1))
            SearchRule{expert: record[0], output: record[1], phase: rule_phase, head: [(record[0] if entry == 0 else record[3 + entry]) for entry in 0..<(record[3].usize() + 1)], inputs: [kind for kind in record[(inputs_at + 1):(inputs_at + 1 + record[inputs_at].usize())]], slots: signatures}
