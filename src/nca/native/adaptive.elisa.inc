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
            _ = catch AdaptiveHorizon::validate_model(depths, costs, rate, settle, period, visits, losses):
                valid:
                    0
                error failure:
                    raise AdaptiveError.InvalidEpisode
            _ = catch AdaptiveHorizon::validate_contexts(contexts, visits):
                valid:
                    0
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
                _ = catch AdaptiveHorizon::validate_values(best, values[0:values.count]):
                    valid:
                        0
                    error failure:
                        raise AdaptiveError.InvalidEpisode
                AdaptiveHorizon::update(best, values[0:values.count], rate, row)
                remaining
            budget - remaining

    public:
        # Each visit chooses a horizon and plans from the supplied belief.
        # A deepest visit also measures all shallower choices at the
        # deepest horizon. The budget covers all searches for one visit.
        def run(depths: view[i64], costs: view[f64], rate: f64, settle: i64, period: i64, contexts: view[i64], beliefs: view[f64], visits: mutable view[i64], losses: mutable view[f64], reflex: i64, budget: i64, actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], discount: f64) -> AdaptiveEpisode error[AdaptiveError] can[Memory.Allocate, Abort.Panic]:
            try check(depths, costs, rate, settle, period, contexts, visits, losses)
            raise AdaptiveError.InvalidEpisode if leaves.len == 0 or beliefs.len % leaves.len != 0 or beliefs.len / leaves.len != contexts.len
            raise AdaptiveError.InvalidEpisode if depths[0] < 0 or reflex < 0 or reflex >= actions or budget < 1
            picks, selected, values, steps, next_visits, next_losses =
                for index, context in contexts.enumerate() |picks: mutable darray[i64] = [], selected: mutable darray[i64] = [], values: mutable darray[f64] = [], steps: mutable darray[i64] = [], next_visits: mutable darray[i64] = [count for count in visits], next_losses: mutable darray[f64] = [loss for loss in losses]| -> (picks, selected, values, steps, next_visits, next_losses):
                    depth, action, value, charged = |next_losses|
                        depth: i64 =
                            start: i64 = context * depths.len.i64()
                            AdaptiveHorizon::choose(depths, costs, next_losses[start:start + depths.len.i64()], next_visits[context], settle, period)
                        belief: view[f64] = beliefs[index * leaves.len.i64():(index + 1) * leaves.len.i64()]
                        result: BranchOptions = try evaluate(actions, outcomes, ends, targets, observations, chances, rewards, leaves, belief, depth, budget, discount, depth == depths[depths.len - 1] and depth > 0)
                        extra: i64 = |next_losses|
                            if depth == depths[depths.len - 1] and depth > 0:
                                start: i64 = context * depths.len.i64()
                                try audit(depths, result.values[0:result.values.count], result.decision.worth, rate, reflex, budget - result.decision.steps, actions, outcomes, ends, targets, observations, chances, rewards, leaves, belief, discount, next_losses[start:start + depths.len.i64()])
                            else:
                                0
                        (depth, reflex if depth == 0 else result.decision.action, result.decision.worth, result.decision.steps + extra)
                    picks.push(action)
                    selected.push(depth)
                    values.push(value)
                    steps.push(charged)
                    next_visits[context] += 1
            for context, count in next_visits.enumerate() |visits|:
                visits[context] <- count
            for index, loss in next_losses.enumerate() |losses|:
                losses[index] <- loss
            AdaptiveEpisode{actions: picks, depths: selected, values: values, steps: steps}
