include "./branching.elisa.inc"
include "./horizon.elisa.inc"

error AdaptiveError:
    InvalidEpisode
    BudgetExceeded
    CounterExhausted

struct AdaptiveEpisode:
    actions: darray[i64]
    depths: darray[i64]
    values: darray[f64]
    steps: darray[i64]

struct AdaptiveVisit:
    depth: i64
    action: i64
    value: f64
    charged: i64

struct AdaptiveSimulation:
    actions: darray[i64]
    depths: darray[i64]
    values: darray[f64]
    steps: darray[i64]
    observations: darray[i64]
    rewards: darray[f64]
    last_state: i64
    final_belief: darray[f64]

module AdaptivePlanning:
    private:
        def evaluate(actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], belief: view[f64], depth: i64, budget: i64, discount: f64, alternatives: bool) -> BranchOptions error[AdaptiveError] can[Memory.Allocate, Abort.Panic]:
            if budget <= 0:
                raise AdaptiveError.BudgetExceeded
            else:
                catch BranchSearch::evaluate(actions, outcomes, ends, targets, observations, chances, rewards, leaves, belief, depth, budget, discount, alternatives):
                    result:
                        result
                    error failure:
                        if failure == BranchError.BudgetExceeded:
                            raise AdaptiveError.BudgetExceeded
                        else:
                            raise AdaptiveError.InvalidEpisode

        def check(depths: view[i64], costs: view[f64], rate: f64, settle: i64, period: i64, contexts: view[i64], visits: view[i64], losses: view[f64]) -> void error[AdaptiveError] can[Memory.Allocate, Abort.Panic]:
            try AdaptiveHorizon::validate_model(depths, costs, rate, settle, period, visits, losses) else raise AdaptiveError.InvalidEpisode
            catch AdaptiveHorizon::validate_contexts(contexts, visits):
                _:
                    return
                error failure:
                    if failure == HorizonError.CounterExhausted:
                        raise AdaptiveError.CounterExhausted
                    else:
                        raise AdaptiveError.InvalidEpisode

        def audit(depths: view[i64], deep: view[f64], best: f64, rate: f64, reflex: i64, budget: i64, actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], belief: view[f64], discount: f64, row: mutable view[f64]) -> i64 error[AdaptiveError] can[Memory.Allocate, Abort.Panic]:
            remaining: i64 = |row|
                values, remaining =
                    for index, depth in depths.enumerate() |values: mutable darray[f64] = [], remaining: mutable i64 = budget| -> (values, remaining):
                        if index + 1 == depths.len.i64():
                            values.push(best)
                        elif depth == 0:
                            values.push(deep[reflex])
                        else:
                            shallow: BranchOptions = try evaluate(actions, outcomes, ends, targets, observations, chances, rewards, leaves, belief, depth, remaining, discount, false)
                            remaining -= shallow.decision.steps
                            values.push(deep[shallow.decision.action])
                measured = values[0:values.count]
                try AdaptiveHorizon::validate_values(best, measured) else raise AdaptiveError.InvalidEpisode
                raise AdaptiveError.InvalidEpisode if measured.len != row.len
                AdaptiveHorizon::update(best, measured, rate, row)
                remaining
            budget - remaining

        def visit(depths: view[i64], costs: view[f64], rate: f64, settle: i64, period: i64, visits: i64, loss: mutable view[f64], belief: view[f64], reflex: i64, budget: i64, actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], discount: f64) -> AdaptiveVisit error[AdaptiveError] can[Memory.Allocate, Abort.Panic]:
            depth: i64 = AdaptiveHorizon::choose(depths, costs, loss, visits, settle, period)
            result: BranchOptions = try evaluate(actions, outcomes, ends, targets, observations, chances, rewards, leaves, belief, depth, budget, discount, depth == depths[depths.len - 1] and depth > 0)
            extra: i64 =
                if depth == depths[depths.len - 1] and depth > 0:
                    try audit(depths, result.values[0:result.values.count], result.decision.worth, rate, reflex, budget - result.decision.steps, actions, outcomes, ends, targets, observations, chances, rewards, leaves, belief, discount, loss)
                else:
                    0
            AdaptiveVisit{depth: depth, action: reflex if depth == 0 else result.decision.action, value: result.decision.worth, charged: result.decision.steps + extra}

        def draw_edge(row: i64, draw: f64, ends: view[i64], chances: view[f64]) -> i64 can[Abort.Panic]:
            if ends.len == 0:
                row
            else:
                first: i64 = 0 if row == 0 else ends[row - 1]
                for edge in first..<ends[row] |last: mutable i64 = first, cumulative: mutable f64 = 0.0| -> last:
                    if chances[edge] > 0.0:
                        last <- edge
                        cumulative += chances[edge]
                        break if draw < cumulative

        struct SimulationState:
            actual: mutable i64
            shown: mutable darray[i64]
            paid: mutable darray[f64]

        effect Feedback:
            def prior(index: usize) -> view[f64]
            def observe(index: usize, action: i64) -> void error[AdaptiveError]

        handler static Supplied(beliefs: view[f64], width: usize) for Feedback:
            def prior(index: usize) -> view[f64]:
                beliefs[index * width:(index + 1) * width]

            def observe(index: usize, action: i64) -> void error[AdaptiveError]:
                pass

        handler static Simulated(state: mutable SimulationState&, workspace: mutable view[f64], draws: view[f64], actions: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64]) for Feedback:
            def prior(index: usize) -> view[f64]:
                workspace[0:workspace.len / 2]

            def observe(index: usize, action: i64) -> void error[AdaptiveError]:
                edge = draw_edge(state.actual * actions + action, draws[index] if ends.len > 0 else 0.0, ends, chances)
                try BranchSearch::revise(actions, action, observations[edge], ends, targets, observations, chances, workspace) else raise AdaptiveError.InvalidEpisode
                state.shown.push(observations[edge])
                state.paid.push(rewards[edge])
                state.actual <- targets[edge]

        # Publish counters and losses only after every plan and observation succeeds.
        def episode(depths: view[i64], costs: view[f64], rate: f64, settle: i64, period: i64, contexts: view[i64], visits: mutable view[i64], losses: mutable view[f64], reflex: i64, budget: i64, actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], discount: f64) -> AdaptiveEpisode error[AdaptiveError] can[Feedback, Memory.Allocate, Abort.Panic]:
            picks, selected, values, steps, next_visits, next_losses =
                for index, context in contexts.enumerate() |picks: mutable darray[i64] = [], selected: mutable darray[i64] = [], values: mutable darray[f64] = [], steps: mutable darray[i64] = [], next_visits: mutable darray[i64] = [count for count in visits], next_losses: mutable darray[f64] = [loss for loss in losses]| -> (picks, selected, values, steps, next_visits, next_losses):
                    _ = |picks, selected, values, steps, next_losses|
                        planned: AdaptiveVisit = |next_losses|
                            start: i64 = context * depths.len.i64()
                            belief: view[f64] = Feedback.prior(index.usize())
                            try visit(depths, costs, rate, settle, period, next_visits[context], next_losses[start:start + depths.len.i64()], belief, reflex, budget, actions, outcomes, ends, targets, observations, chances, rewards, leaves, discount)
                        try Feedback.observe(index.usize(), planned.action)
                        picks.push(planned.action)
                        selected.push(planned.depth)
                        values.push(planned.value)
                        steps.push(planned.charged)
                    next_visits[context] += 1
            for context, count in next_visits.enumerate() |visits|:
                visits[context] <- count
            for index, loss in next_losses.enumerate() |losses|:
                losses[index] <- loss
            AdaptiveEpisode{actions: picks, depths: selected, values: values, steps: steps}

    public:
        permission Interaction:
            includes Feedback

        # Each visit chooses a horizon and plans from the supplied belief.
        # A deepest visit also measures all shallower choices at the
        # deepest horizon. The budget covers all searches for one visit.
        def run(depths: view[i64], costs: view[f64], rate: f64, settle: i64, period: i64, contexts: view[i64], beliefs: view[f64], visits: mutable view[i64], losses: mutable view[f64], reflex: i64, budget: i64, actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], discount: f64) -> AdaptiveEpisode error[AdaptiveError] can[Interaction, Memory.Allocate, Abort.Panic]:
            try check(depths, costs, rate, settle, period, contexts, visits, losses)
            raise AdaptiveError.InvalidEpisode if leaves.len == 0 or beliefs.len % leaves.len != 0 or beliefs.len / leaves.len != contexts.len
            raise AdaptiveError.InvalidEpisode if depths[0] < 0 or reflex < 0 or reflex >= actions or budget < 1
            can Feedback as Interaction:
                can Feedback with Supplied(beliefs, leaves.len):
                    return try episode(depths, costs, rate, settle, period, contexts, visits, losses, reflex, budget, actions, outcomes, ends, targets, observations, chances, rewards, leaves, discount)

        # Simulate a finite closed-loop episode from an installed hidden
        # state. The host supplies reproducible draws in [0,1).
        def simulate(depths: view[i64], costs: view[f64], rate: f64, settle: i64, period: i64, contexts: view[i64], belief: view[f64], actual: i64, draws: view[f64], visits: mutable view[i64], losses: mutable view[f64], reflex: i64, budget: i64, actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], discount: f64) -> AdaptiveSimulation error[AdaptiveError] can[Interaction, Memory.Allocate, Abort.Panic]:
            try check(depths, costs, rate, settle, period, contexts, visits, losses)
            raise AdaptiveError.InvalidEpisode if belief.len != leaves.len or belief.len.i64() >= 576460752303423487 or actual < 0 or actual >= belief.len.i64() or not (belief[actual] > 0.0)
            raise AdaptiveError.InvalidEpisode if depths[0] < 0 or reflex < 0 or reflex >= actions or budget < 1
            raise AdaptiveError.InvalidEpisode if draws.len != contexts.len and (ends.len > 0 or draws.len != 0)
            raise AdaptiveError.InvalidEpisode if any draw in draws where not (draw >= 0.0 and draw < 1.0)
            raise AdaptiveError.InvalidEpisode if any mass in belief where not (mass >= 0.0 and mass - mass == 0.0)
            state: mutable SimulationState = SimulationState{actual: actual, shown: [], paid: []}
            workspace: mutable darray[f64] = [belief[i] if i < belief.len else 0.0 for i in 0..<(2 * belief.len)]
            can Feedback as Interaction:
                can Feedback with Simulated(&state, workspace[0:workspace.count], draws, actions, ends, targets, observations, chances, rewards):
                    result: AdaptiveEpisode = try episode(depths, costs, rate, settle, period, contexts, visits, losses, reflex, budget, actions, outcomes, ends, targets, observations, chances, rewards, leaves, discount)
                    return AdaptiveSimulation{actions: result.actions, depths: result.depths, values: result.values, steps: result.steps, observations: state.shown, rewards: state.paid, last_state: state.actual, final_belief: [weight for weight in workspace[0:belief.len]]}
