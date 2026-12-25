"""
A search for a route by the suggestions of witnesses (THEORY §20.22), over experts that only the caller can run.

The search owns the order in which candidates are tried, the goals solved and those being solved, what may still be
spent, and the routes. What only the caller can do it asks for through the effect `RouteProposer`
(public/searching/proposing_types.elisa): run a route on an example, tell what a witness suggests, give a hint, or find a
route of its own.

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
    step: WitnessMove
    refused: bool

module ProposalSearch:
    private:
        const GoalWords: usize = 4

        # Whether the caller lets one more unit be spent, on an evaluation or an expansion.
        def allowed(state: ProposalState&, evaluation: bool) -> bool error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            return true if not state.limits.charged
            try RouteProposer.charge(evaluation)

        # Spends one expansion, or tells that none is left.
        def spent(state: mutable ProposalState&) -> bool error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            return false if state.expansions.usize() >= state.limits.expansions or not try allowed(state, false)
            state.expansions <- state.expansions + 1
            RouteProposer.show(SearchProgress.Expansions(state.expansions.usize()))
            true

        # Whether the route from `start` on in the trail uses what the goal requires and answers every example of it.
        def answers(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, start: usize) -> bool error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            return false if not ProposalGoals::uses_required(experts, &tables.lists, &state.borrowed, goal.required, state.trail[start:])
            ProposalGoals::name_types(&tables.types, state)
            for example in 0..<goal.examples |state| -> true:
                return false if not try allowed(state, true)
                state.evaluations <- state.evaluations + 1
                RouteProposer.show(SearchProgress.Evaluations(state.evaluations.usize()))
                return false if not try RouteProposer.evaluate(goal.number.usize(), example.usize(), state.trail[start:])

        # Keeps the route from `start` on in the trail if it answers the goal.
        def answering(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, start: usize) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            return Outcome.Found if try answers(experts, tables, state, goal, start)
            state.trail.resize(start)
            Outcome.Nothing

        def by_input(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            for place, held in WordTables::entry(&tables.lists, goal.scope).enumerate() |state| -> Outcome.Nothing:
                continue if held != goal.output
                start: usize = state.trail.count
                state.trail.push(-1 - place.i64())
                return Outcome.Found if (try answering(experts, tables, state, goal, start)) == Outcome.Found

        # An expert that takes nothing.
        def alone(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, expert: usize) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            start: usize = state.trail.count
            _ = |state|
                values: darray[i64] = get SearchContracts::making(&experts.contracts[expert], &tables.types, goal.output) else return Outcome.Nothing
                return Outcome.Nothing if any value in values where value < 0
                return Outcome.Stopped if not try spent(state)
                state.trail.push(expert.i64())
                state.trail.extend(values[:])
            try answering(experts, tables, state, goal, start)

        def by_constant(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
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
        def applied(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, expert: usize, values: view[i64]) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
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
                    state.trail.extend([-1 - Rows::at(&places, input.i64(), digit) for input, digit in digits.enumerate()])
                    return Outcome.Found if (try answering(experts, tables, state, goal, start)) == Outcome.Found
                more <- SearchContracts::advanced(digits[:], limits[:])

        # An expert without slots applied to inputs, for every choice of the variables its output leaves free.
        def by_expert(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, expert: usize) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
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

        def by_application(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            for expert, contract in experts.contracts.enumerate() |tables, state| -> Outcome.Nothing:
                continue if contract.inputs.count == 0 or contract.slots.targets.count > 0
                _ = |tables, state|
                    outcome: Outcome = try by_expert(experts, tables, state, goal, expert)
                    return outcome if outcome != Outcome.Nothing

        # The caller's own route, which counts among those that were found even where it does not have the goal's type.
        def by_caller(experts: ProposalExperts&, tables: ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            _ = |state|
                own: OwnRoute = get (try RouteProposer.own_route(goal.number.usize(), at.fuel.usize())) else return Outcome.Nothing
                Rows::add(&state.borrowed, (try ProposalGoals::places_told(own.used[:], WordTables::entry(&tables.lists, goal.scope).len))[:])
                return Outcome.Nothing if not own.fits
            start: usize = state.trail.count
            state.trail.push(experts.contracts.count.i64() + state.borrowed.ends.count.i64() - 1)
            try answering(experts, tables, state, goal, start)

        # The expert over routes for the goals of a suggestion, solved one after the other until one has none.
        def composed(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, head: view[i64]) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            start: usize = state.trail.count
            state.trail.extend(head)
            _ = |tables, state|
                inner: ProposalStanding = ProposalStanding{fuel: at.fuel - 1, level: at.level + 1, goals: state.goals.count.i64()}
                for number in at.goals..<inner.goals |tables, state|:
                    if not try solved(experts, tables, state, state.goals[number], inner):
                        state.trail.resize(start)
                        return Outcome.Nothing
            try answering(experts, tables, state, goal, start)

        def place_of(at: ProposalStanding) -> WitnessPlace:
            WitnessPlace{level: at.level.usize(), first_goal: at.goals.usize()}

        def step_after(state: mutable ProposalState&, at: ProposalStanding, reply: WitnessReply) -> WitnessMove error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            state.suggestion.resize(0)
            try RouteProposer.proceed(place_of(at), reply, &state.suggestion)

        # Has the caller answer what the witness asked.
        def answer_to(state: ProposalState&, goal: ProposalGoal, level: i64) -> WitnessReply error[ProposalError] can[RouteProposer]:
            return WitnessReply.Refused if not state.limits.questions
            answered: bool = try RouteProposer.answer(level.usize(), goal.number.usize())
            WitnessReply.Answered if answered else WitnessReply.Refused

        # The witness's next suggestion or its end, after a step that went as `from` says. Its questions are answered on
        # the way, until one is refused: after that it may ask no more.
        def walked(state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, from: WitnessWalk) -> WitnessWalk error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            while walk.step == WitnessMove.Progressed or walk.step == WitnessMove.Asked |state, walk: WitnessWalk = from| -> walk:
                if walk.step == WitnessMove.Asked and walk.refused:
                    try RouteProposer.leave(at.level.usize())
                    return WitnessWalk{step: WitnessMove.Ended, refused: true}
                walk <- |state|
                    reply: WitnessReply = try answer_to(state, goal, at.level) if walk.step == WitnessMove.Asked else WitnessReply.Unasked
                    WitnessWalk{step: try step_after(state, at, reply), refused: walk.refused or reply == WitnessReply.Refused}

        # An expert and its types as `head` has them.
        def chosen_by(head: view[i64]) -> ChosenExpert can[Abort.Panic]:
            ChosenExpert{expert: head[0].usize(), types: head[1:]}

        # Begins the witness of an expert at chosen types, with the hint before it or without.
        def first_step(state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, head: view[i64], hinted: bool) -> WitnessMove error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            state.suggestion.resize(0)
            try RouteProposer.suggest(place_of(at), goal.number.usize(), chosen_by(head), hinted, &state.suggestion)

        # Tries the last suggestion.
        def by_suggestion(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, head: view[i64]) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            try ProposalGoals::suggested(experts, tables, state, at.goals, goal, head)
            return Outcome.Stopped if not try spent(state)
            try composed(experts, tables, state, goal, at, head)

        # What the expert's witness suggests at chosen types, until something is found.
        def by_suggestions(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, head: view[i64], hinted: bool) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            ProposalGoals::name_types(&tables.types, state)
            first: WitnessWalk = try walked(state, goal, at, WitnessWalk{step: try first_step(state, goal, at, head, hinted), refused: false})
            while walk.step == WitnessMove.Suggested |tables, state, walk: WitnessWalk = first| -> Outcome.Nothing:
                _ = |tables, state|
                    outcome: Outcome = try by_suggestion(experts, tables, state, goal, at, head)
                    if outcome != Outcome.Nothing:
                        try RouteProposer.leave(at.level.usize())
                        return outcome
                walk <- try walked(state, goal, at, WitnessWalk{step: try step_after(state, at, WitnessReply.Unasked), refused: walk.refused})

        # Whether there is a hint after those taken.
        def hints(state: ProposalState&, level: i64) -> bool error[ProposalError] can[RouteProposer]:
            state.limits.hinted and (try RouteProposer.hint(level.usize()))

        # An expert with a witness at chosen types, without a hint and then with each.
        def by_hints(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, head: view[i64]) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            if state.limits.hinted:
                ProposalGoals::name_types(&tables.types, state)
                try RouteProposer.begin_hints(goal.number.usize(), at.level.usize(), chosen_by(head))
            while more |tables, state, more: bool = true, hinted: bool = false| -> Outcome.Nothing:
                return Outcome.Stopped if not try spent(state)
                _ = |tables, state|
                    outcome: Outcome = try by_suggestions(experts, tables, state, goal, at, head, hinted)
                    return outcome if outcome != Outcome.Nothing
                hinted <- true
                more <- try hints(state, at.level)

        # An expert with a witness, at every choice of its free variables.
        def by_witness(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, expert: usize) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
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

        def asking(state: mutable ProposalState&, more: i64) -> void can[RouteProposer]:
            state.asking <- state.asking + more
            RouteProposer.show(SearchProgress.Depth(state.asking.usize()))

        # The experts with a witness, those whose witness may ask first where questions are answered.
        def suggesting(experts: ProposalExperts&, state: ProposalState&) -> darray[usize] can[Memory.Allocate, Abort.Panic]:
            [expert for turn in 0..<2 for expert in 0..<experts.witnesses.count if experts.witnesses[expert] != 0 and (state.limits.questions and experts.witnesses[expert] == 2) == (turn == 0)]

        def by_witnesses(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            order: darray[usize] = suggesting(experts, state)
            for expert in order |tables, state| -> Outcome.Nothing:
                RouteProposer.show(SearchProgress.Asking(state.asking.usize(), expert))
                asking(state, 1)
                _ = |tables, state|
                    outcome: Outcome = try by_witness(experts, tables, state, goal, at, expert)
                    asking(state, -1)
                    return outcome if outcome != Outcome.Nothing

        # What needs no other goal solved.
        def directly(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            _ = |state|
                input: Outcome = try by_input(experts, tables, state, goal)
                return input if input != Outcome.Nothing
            _ = |state|
                constant: Outcome = try by_constant(experts, tables, state, goal)
                return constant if constant != Outcome.Nothing
            try by_application(experts, tables, state, goal)

        # Where inputs are required the caller, which is told of them, comes before the witnesses, which are not.
        def with_requirements(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            _ = |state|
                own: Outcome = try by_caller(experts, tables, state, goal, at)
                return own if own != Outcome.Nothing
            try by_witnesses(experts, tables, state, goal, at)

        def searched(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding) -> Outcome error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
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
        def solved(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding) -> bool error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            return false if at.fuel <= 0 or not try spent(state)
            raise ProposalError.Nested if at.level.usize() >= state.limits.nested
            return (try searched(experts, tables, state, goal, at)) == Outcome.Found if goal.key < 0
            words: i64[5] = [goal.scope, goal.output, goal.required, goal.key, at.fuel]
            return true if recalled(state, words[:])
            return false if pending(state, words[:])
            try solved_once(experts, tables, state, goal, at, words[:])

        def solved_once(experts: ProposalExperts&, tables: mutable ProposalTables&, state: mutable ProposalState&, goal: ProposalGoal, at: ProposalStanding, words: view[i64]) -> bool error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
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

        def found(experts: ProposalExperts&, tables: mutable ProposalTables&, goal: ProposalGoal, limits: ProposalLimits) -> darray[i64] error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            state: mutable ProposalState = ProposalGoals::started(limits, goal)
            return [] if not try solved(experts, tables, &state, goal, ProposalStanding{fuel: min(limits.fuel, 1 << 32).i64(), level: 0, goals: 1})
            state.trail.clone()

    public:
        # A route within the limits for a goal, or an empty one.
        def proposed(experts: ProposalExperts&, known: ProposalTables&, goal: RouteGoal, limits: ProposalLimits) -> darray[i64] error[ProposalError] can[RouteProposer, Memory.Allocate, Abort.Panic]:
            raise ProposalError.Malformed if limits.fuel == 0 or limits.expansions == 0 or limits.nested == 0
            tables: mutable ProposalTables = known.clone()
            wanted: ProposalGoal = try ProposalGoals::requested(&tables, goal)
            try found(experts, &tables, wanted, limits)
