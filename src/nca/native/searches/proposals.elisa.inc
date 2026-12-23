"""
A search for a route by the suggestions of witnesses (THEORY §20.22), over experts that only the caller can run.

The search owns the order in which candidates are tried, the goals solved and those being solved, what may still be
spent, and the routes. What only the caller can do it asks for through the effect `ProposalCaller`
(proposal_goals.elisa.inc): run a route on an example, tell what a witness suggests, give a hint, or find a route of
its own.

For a goal the search tries, in order, each input of the wanted type; each expert without inputs or slots; each expert
without slots applied to inputs, for every choice of its free variables and arguments; and what the witnesses suggest,
each suggested goal solved with one less fuel. The caller's own route comes last, or before the witnesses where inputs
are required. Goals visited, experts at chosen types, choices of arguments, hints and suggestions each spend one
expansion, and running out abandons a goal. A route is kept only if it answers every example.
"""
include "./proposal_goals.elisa.inc"

# What trying something came to.
const enum Outcome of i64:
    Nothing = 0
    # Its route is the end of the trail.
    Found = 1
    # The expansions ran out, which abandons the goal.
    Stopped = 2

# How a witness's last step went, and whether a question of it was refused.
struct WitnessWalk:
    step: Step
    refused: bool

module Proposals:
    private:
        const GoalWords: usize = 4

        # Whether the caller lets one more unit be spent, on an evaluation or an expansion.
        def allowed(state: ProposalState&, evaluation: bool) -> bool error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            return true if not state.limits.charged
            words: i64[1] = [1 if evaluation else 0]
            (try ProposalGoals::asked(Question.Charge, words[:])) != 0

        # Spends one expansion, or tells that none is left.
        def spent(state: mutable ProposalState&) -> bool error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            return false if state.expansions >= state.limits.expansions or not try allowed(state, false)
            state.expansions <- state.expansions + 1
            ProposalCaller.show(ProposalGoals::Expansions, state.expansions)
            true

        # Whether the route from `start` on in the trail uses what the goal requires and answers every example of it.
        def answers(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, start: usize) -> bool error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            return false if not ProposalGoals::uses_required(experts, &tables.lists, &state.borrowed, goal.required, state.trail[start:])
            ProposalGoals::name_types(&tables.types, state)
            words: mutable darray[i64] = [goal.number, 0]
            words <- words.extend(state.trail[start:])
            for example in 0..<goal.examples |state, words| -> true:
                return false if not try allowed(state, true)
                state.evaluations <- state.evaluations + 1
                ProposalCaller.show(ProposalGoals::Evaluations, state.evaluations)
                words[1] <- example
                return false if (try ProposalGoals::asked(Question.Evaluate, words[:])) == 0

        # Keeps the route from `start` on in the trail if it answers the goal.
        def answering(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, start: usize) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            return Outcome.Found if try answers(experts, tables, state, goal, start)
            state.trail.resize(start)
            Outcome.Nothing

        def by_input(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            for place, held in WordTables::entry(&tables.lists, goal.scope).enumerate() |state| -> Outcome.Nothing:
                continue if held != goal.output
                start: usize = state.trail.count
                state.trail.push(-1 - place.i64())
                return Outcome.Found if (try answering(experts, tables, state, goal, start)) == Outcome.Found

        # An expert that takes nothing.
        def alone(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, expert: usize) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            start: usize = state.trail.count
            _ = |state|
                values: darray[i64] = get SearchContracts::making(&experts.contracts[expert], &tables.types, goal.output) else return Outcome.Nothing
                return Outcome.Nothing if any value in values where value < 0
                return Outcome.Stopped if not try spent(state)
                state.trail.push(expert.i64())
                state.trail.extend(values[:])
            try answering(experts, tables, state, goal, start)

        def by_constant(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            for expert, contract in experts.contracts.enumerate() |state| -> Outcome.Nothing:
                continue if contract.inputs.count > 0 or contract.slots.targets.count > 0
                _ = |state|
                    outcome: Outcome = try alone(experts, tables, state, goal, expert)
                    return outcome if outcome != Outcome.Nothing

        # For each input of an expert at chosen types, the places of the goal's scope that hold its type.
        def places_for(experts: ProposalExperts&, tables: mutable ProposalTables&, goal: ProposalGoal, expert: usize, values: view[i64]) -> NumberRows can[Memory.Allocate, Abort.Panic]:
            for input in experts.contracts[expert].inputs |tables, places: NumberRows = Rows::empty()| -> places:
                fitting: darray[i64] = |tables|
                    wanted: i64 = TypeTerms::substituted(&tables.types, input, values)
                    [place.i64() for place, held in WordTables::entry(&tables.lists, goal.scope).enumerate() if held == wanted]
                Rows::add(&places, fitting[:])

        # An expert at chosen types applied to the inputs of the scope, for every choice of these.
        def applied(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, expert: usize, values: view[i64]) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            places: NumberRows = places_for(experts, tables, goal, expert, values)
            limits: darray[i64] = [Rows::size(&places, input.i64()) for input in 0..<places.ends.count]
            return Outcome.Nothing if any limit in limits where limit == 0
            digits: mutable darray[i64] = [0 for _ in limits]
            while more |state, digits, more: bool = true| -> Outcome.Nothing:
                return Outcome.Stopped if not try spent(state)
                _ = |state|
                    start: usize = state.trail.count
                    state.trail.push(expert.i64())
                    state.trail.extend(values)
                    for input, digit in digits.enumerate() |state|:
                        state.trail.push(-1 - Rows::at(&places, input.i64(), digit))
                    return Outcome.Found if (try answering(experts, tables, state, goal, start)) == Outcome.Found
                more <- SearchContracts::advanced(digits[:], limits[:])

        # An expert without slots applied to inputs, for every choice of the variables its output leaves free.
        def by_expert(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, expert: usize) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            values: darray[i64] = get SearchContracts::making_within(experts.universe[:], &experts.contracts[expert], &tables.types, goal.output) else return Outcome.Nothing
            limits: darray[i64] = [experts.universe.count.i64() for value in values if value < 0]
            digits: mutable darray[i64] = [0 for _ in limits]
            chosen: mutable darray[i64] = values.clone()
            while more |tables, state, digits, chosen, more: bool = true| -> Outcome.Nothing:
                return Outcome.Stopped if not try spent(state)
                SearchContracts::fill(experts.universe[:], values[:], digits[:], chosen[:])
                _ = |tables, state|
                    outcome: Outcome = try applied(experts, tables, state, goal, expert, chosen[:])
                    return outcome if outcome != Outcome.Nothing
                more <- SearchContracts::advanced(digits[:], limits[:])

        def by_application(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            for expert, contract in experts.contracts.enumerate() |tables, state| -> Outcome.Nothing:
                continue if contract.inputs.count == 0 or contract.slots.targets.count > 0
                _ = |tables, state|
                    outcome: Outcome = try by_expert(experts, tables, state, goal, expert)
                    return outcome if outcome != Outcome.Nothing

        # Whether the caller finds a route itself.
        def has_own(goal: ProposalGoal, fuel: i64) -> bool error[ProposalError] can[ProposalCaller, Abort.Panic]:
            words: i64[2] = [goal.number, fuel]
            (try ProposalGoals::asked(Question.Fallback, words[:])) != 0

        # The caller's own route. Its reply says whether that has the goal's type, how many inputs it uses and which.
        def by_caller(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            return Outcome.Nothing if not try has_own(goal, at.fuel)
            _ = |state|
                used: darray[i64] = try ProposalGoals::places_told(1, WordTables::entry(&tables.lists, goal.scope).len)
                Rows::add(&state.borrowed, used[:])
            return Outcome.Nothing if ProposalCaller.told(0) == 0
            start: usize = state.trail.count
            state.trail.push(experts.contracts.count.i64() + state.borrowed.ends.count.i64() - 1)
            try answering(experts, tables, state, goal, start)

        # The expert over routes for the goals of a suggestion, solved one after the other until one has none.
        def composed(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, head: view[i64]) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            start: usize = state.trail.count
            state.trail.extend(head)
            _ = |tables, state|
                inner: ProposalStanding = ProposalStanding{fuel: at.fuel - 1, level: at.level + 1, goals: state.goals.count.i64()}
                for number in at.goals..<inner.goals |tables, state|:
                    if not try solved(experts, tables, state, state.goals[number], inner):
                        state.trail.resize(start)
                        return Outcome.Nothing
            try answering(experts, tables, state, goal, start)

        def step_after(at: ProposalStanding, answer: i64) -> Step error[ProposalError] can[ProposalCaller, Abort.Panic]:
            words: i64[3] = [at.level, at.goals, answer]
            get Step.from_value(try ProposalGoals::asked(Question.Next, words[:])) else raise ProposalError.Stopped

        # Has the caller answer what the witness asked: 1 where it did, or 2.
        def answer_to(state: ProposalState&, goal: ProposalGoal, level: i64) -> i64 error[ProposalError] can[ProposalCaller, Abort.Panic]:
            return 2 if not state.limits.questions
            answered: i64 =
                words: i64[2] = [level, goal.number]
                try ProposalGoals::asked(Question.Answer, words[:])
            1 if answered != 0 else 2

        # The witness's next suggestion or its end, after a step that went as `from` says. Its questions are answered on
        # the way, until one is refused: after that it may ask no more.
        def walked(state: ProposalState&, goal: ProposalGoal, at: ProposalStanding, from: WitnessWalk) -> WitnessWalk error[ProposalError] can[ProposalCaller, Abort.Panic]:
            while walk.step == Step.Progressed or walk.step == Step.Asked |walk: WitnessWalk = from| -> walk:
                if walk.step == Step.Asked and walk.refused:
                    try left(at.level)
                    return WitnessWalk{step: Step.Ended, refused: true}
                walk <-
                    answer: i64 = try answer_to(state, goal, at.level) if walk.step == Step.Asked else 0
                    WitnessWalk{step: try step_after(at, answer), refused: walk.refused or answer == 2}

        # Begins the witness of an expert at chosen types, with the hint before it or without.
        def first_step(goal: ProposalGoal, at: ProposalStanding, head: view[i64], hinted: bool) -> Step error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            words: mutable darray[i64] = [at.level, at.goals, goal.number, 1 if hinted else 0]
            words <- words.extend(head)
            get Step.from_value(try ProposalGoals::asked(Question.Suggest, words[:])) else raise ProposalError.Stopped

        # Tells the caller that the witness is needed no more.
        def left(level: i64) -> void error[ProposalError] can[ProposalCaller]:
            words: i64[1] = [level]
            _ = try ProposalGoals::asked(Question.Leave, words[:])

        # Tries the suggestion that the reply holds.
        def by_suggestion(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, head: view[i64]) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            try ProposalGoals::suggested(experts, tables, state, at.goals, goal, head)
            return Outcome.Stopped if not try spent(state)
            try composed(experts, tables, state, goal, at, head)

        # What the expert's witness suggests at chosen types, until something is found.
        def by_suggestions(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, head: view[i64], hinted: bool) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            ProposalGoals::name_types(&tables.types, state)
            first: WitnessWalk = try walked(state, goal, at, WitnessWalk{step: try first_step(goal, at, head, hinted), refused: false})
            while walk.step == Step.Suggested |tables, state, walk: WitnessWalk = first| -> Outcome.Nothing:
                _ = |tables, state|
                    outcome: Outcome = try by_suggestion(experts, tables, state, goal, at, head)
                    if outcome != Outcome.Nothing:
                        try left(at.level)
                        return outcome
                walk <- try walked(state, goal, at, WitnessWalk{step: try step_after(at, 0), refused: walk.refused})

        def begin_hints(goal: ProposalGoal, level: i64, head: view[i64]) -> void error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            words: mutable darray[i64] = [goal.number, level]
            words <- words.extend(head)
            _ = try ProposalGoals::asked(Question.Hints, words[:])

        # Whether there is a hint after those taken.
        def hints(state: ProposalState&, level: i64) -> bool error[ProposalError] can[ProposalCaller, Abort.Panic]:
            return false if not state.limits.hinted
            words: i64[1] = [level]
            (try ProposalGoals::asked(Question.Hint, words[:])) != 0

        # An expert with a witness at chosen types, without a hint and then with each.
        def by_hints(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, head: view[i64]) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            if state.limits.hinted:
                ProposalGoals::name_types(&tables.types, state)
                try begin_hints(goal, at.level, head)
            while more |tables, state, more: bool = true, hinted: bool = false| -> Outcome.Nothing:
                return Outcome.Stopped if not try spent(state)
                _ = |tables, state|
                    outcome: Outcome = try by_suggestions(experts, tables, state, goal, at, head, hinted)
                    return outcome if outcome != Outcome.Nothing
                hinted <- true
                more <- try hints(state, at.level)

        # An expert with a witness, at every choice of its free variables.
        def by_witness(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, expert: usize) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            values: darray[i64] = get SearchContracts::making_within(experts.universe[:], &experts.contracts[expert], &tables.types, goal.output) else return Outcome.Nothing
            limits: darray[i64] = [experts.universe.count.i64() for value in values if value < 0]
            digits: mutable darray[i64] = [0 for _ in limits]
            head: mutable darray[i64] = [expert.i64()]
            head <- head.extend(values[:])
            while more |tables, state, digits, head, more: bool = true| -> Outcome.Nothing:
                return Outcome.Stopped if not try spent(state)
                SearchContracts::fill(experts.universe[:], values[:], digits[:], head[1:])
                _ = |tables, state|
                    outcome: Outcome = try by_hints(experts, tables, state, goal, at, head[:])
                    return outcome if outcome != Outcome.Nothing
                more <- SearchContracts::advanced(digits[:], limits[:])

        def asking(state: mutable ProposalState&, more: i64) -> void can[ProposalCaller]:
            state.asking <- state.asking + more
            ProposalCaller.show(ProposalGoals::Depth, state.asking)

        # The experts with a witness, those whose witness may ask first where questions are answered.
        def suggesting(experts: ProposalExperts&, state: ProposalState&) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            [expert for turn in 0..<2 for expert in 0..<experts.witnesses.count if experts.witnesses[expert] != 0 and (state.limits.questions and experts.witnesses[expert] == 2) == (turn == 0)]

        def by_witnesses(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            order: darray[usize] = suggesting(experts, state)
            for expert in order |tables, state| -> Outcome.Nothing:
                ProposalCaller.show(ProposalGoals::Path + state.asking.usize(), expert.i64())
                asking(state, 1)
                _ = |tables, state|
                    outcome: Outcome = try by_witness(experts, tables, state, goal, at, expert)
                    asking(state, -1)
                    return outcome if outcome != Outcome.Nothing

        # What needs no other goal solved.
        def directly(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            _ = |state|
                input: Outcome = try by_input(experts, tables, state, goal)
                return input if input != Outcome.Nothing
            _ = |state|
                constant: Outcome = try by_constant(experts, tables, state, goal)
                return constant if constant != Outcome.Nothing
            try by_application(experts, tables, state, goal)

        # Where inputs are required the caller, which is told of them, comes before the witnesses, which are not.
        def with_requirements(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            _ = |state|
                own: Outcome = try by_caller(experts, tables, state, goal, at)
                return own if own != Outcome.Nothing
            try by_witnesses(experts, tables, state, goal, at)

        def searched(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding) -> Outcome error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            _ = |tables, state|
                direct: Outcome = try directly(experts, tables, state, goal)
                return direct if direct != Outcome.Nothing
            return try with_requirements(experts, tables, state, goal, at) if WordTables::entry(&tables.lists, goal.required).len > 0
            _ = |tables, state|
                suggestion: Outcome = try by_witnesses(experts, tables, state, goal, at)
                return suggestion if suggestion != Outcome.Nothing
            try by_caller(experts, tables, state, goal, at)

        # Whether a goal is being solved, so that it would be solved within itself.
        def pending(state: ProposalState&, words: view[i64]) -> bool can[Abort.Panic]:
            any place in 0..<state.open.count / GoalWords where WordTables::equal(state.open[GoalWords * place:GoalWords * (place + 1)], words[0:GoalWords])

        # Whether the goal was solved, with its route again at the end of the trail.
        def recalled(state: mutable ProposalState&, words: view[i64]) -> bool can[Memory.Allocate, Abort.Panic]:
            _ = |state|
                known: i64 = WordTables::find(&state.solved, words)
                return false if known < 0
                state.trail.extend(Rows::row(&state.routes, known))
            true

        # Whether the goal has a route, which is then the end of the trail. A goal with a key is solved once for each
        # fuel, and not within itself.
        def solved(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding) -> bool error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            return false if at.fuel <= 0 or not try spent(state)
            raise ProposalError.Nested if at.level >= state.limits.nested
            return (try searched(experts, tables, state, goal, at)) == Outcome.Found if goal.key < 0
            words: i64[5] = [goal.scope, goal.output, goal.required, goal.key, at.fuel]
            return true if recalled(state, words[:])
            return false if pending(state, words[:])
            try solved_once(experts, tables, state, goal, at, words[:])

        def solved_once(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, words: view[i64]) -> bool error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            start: usize = state.trail.count
            state.open.extend(words[0:GoalWords])
            outcome: Outcome = try searched(experts, tables, state, goal, at)
            state.open.resize(state.open.count - GoalWords)
            outcome == Outcome.Found and noted(state, words, start)

        # Remembers the route from `start` on in the trail as the solution of a goal.
        def noted(state: mutable ProposalState&, words: view[i64], start: usize) -> bool can[Memory.Allocate, Abort.Panic]:
            WordTables::append(&state.solved, words)
            Rows::add(&state.routes, state.trail[start:])
            true

        def found(experts: ProposalExperts&, tables: mutable ProposalTables&, goal: ProposalGoal, limits: ProposalLimits) -> darray[i64] error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            state: mutable ProposalState = ProposalGoals::started(limits, goal)
            return [] if not try solved(experts, tables, &state, goal, ProposalStanding{fuel: limits.fuel, level: 0, goals: 1})
            state.trail.clone()

    public:
        # A route within the limits for the request, a line like `a seq[b] -> c`, or an empty one. `examples` is how many
        # examples it has and `key` their number or -1.
        def proposed(experts: ProposalExperts&, known: ProposalTables&, request: view[u8], required: view[i64], examples: i64, key: i64, limits: ProposalLimits) -> darray[i64] error[ProposalError] can[ProposalCaller, Memory.Allocate, Abort.Panic]:
            raise ProposalError.Malformed if limits.fuel < 1 or limits.expansions < 1 or limits.nested < 1
            tables: mutable ProposalTables = known.clone()
            goal: ProposalGoal = try ProposalGoals::requested(&tables, request, required, examples, key)
            try found(experts, &tables, goal, limits)
