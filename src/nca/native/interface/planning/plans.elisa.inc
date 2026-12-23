"""
Forecasts, causal queries and plans as C calls them. These calls keep nothing: every array is the caller's,
and one that receives results is changed only as each call says. A malformed model answers 90, a
search that would pass its budget 91, and evidence that nothing in the model allows 92.

Forecasts. `forecast_seal` turns the probabilities that models gave each outcome of each action into log scores
no lower than the log of `least`. The table is ordered by action, then model, then outcome. `forecast_score`
scores an episode of (action, outcome) pairs, -1 for an unseen outcome, and moves `weights`, the log weights
of the open explanation and then each model. `broad` is the log score of the open explanation and `share` how
much weight spreads at each step. `surprise` receives the episode's log loss. A refused episode leaves the
weights as they were. `forecast_mix` scores one event by the finite log loss each explanation gave it.

Causal queries. Variables come in an order where parents precede children. Each has a domain, its parents,
the chances of its own noise and a table of responses, by its parents' values and then its noise. A request is
a target and three rows with a cell for each variable: what was set, what was seen, and what is set in the
question. A cell of -1 is none. `masses` receives the chance of each value of each target, or -1
where the evidence rules the value out.

Plans. A model has a row for each state and action, whose edges end at `ends`. An edge has a target state, an
observation, a chance and a reward. `leaves` holds each state's worth where a plan stops. `plan_decide` answers
the best first action, or -1 if there is none to take, and `plan_contingent` the whole tree: node 0 is the root
and each other node the observation that leads to it from its parent. `count` receives the nodes and the
steps the search took, also when the arrays are too small, which answers 7. `plan_adaptive` plans once for each
of `contexts` from a belief of its own, and learns in `visits` and `losses` how deep each context is worth
searching. It writes one action, depth, worth and number of steps for each. Where every row has one certain
edge, `ends` and `chances` may be empty there.
"""
include "../../public/beliefs/sealed_forecasts.elisa"
include "../../causal.elisa.inc"
include "../../adaptive.elisa.inc"

module PlanInterface:
    private:
        const Success: i32 = 0
        const Small: i32 = 7
        const Shape: i32 = 20
        const Malformed: i32 = 90
        const Exceeded: i32 = 91
        const Impossible: i32 = 92
        const Exhausted: i32 = 93

        def forecasting(reason: ForecastError) -> i32:
            match reason:
                ForecastError.InvalidModel: Malformed
                ForecastError.InvalidEpisode: Malformed
                ForecastError.ImpossibleObservation: Impossible
                ForecastError.Damaged: Malformed

        def asking(reason: CausalError) -> i32:
            match reason:
                CausalError.InvalidGraph: Malformed
                CausalError.InvalidCost: Malformed
                CausalError.ResourceLimit: Exceeded
                CausalError.Unavailable: Impossible
                CausalError.Damaged: Malformed

        def branching(reason: BranchError) -> i32:
            match reason:
                BranchError.InvalidModel: Malformed
                BranchError.InvalidBelief: Malformed
                BranchError.BudgetExceeded: Exceeded

        def adapting(reason: AdaptiveError) -> i32:
            match reason:
                AdaptiveError.InvalidEpisode: Malformed
                AdaptiveError.BudgetExceeded: Exceeded
                AdaptiveError.CounterExhausted: Exhausted

        def written[T](values: view[T], output: mutable view[T]) -> void can[Abort.Panic]:
            requires values.len <= output.len
            for index, value in values.enumerate() |output|:
                output[index] <- value

    public:
        def seal(probabilities: view[f64], least: f64, scores: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if scores.len != probabilities.len
            catch Forecasting::seal(probabilities, least):
                sealed:
                    written(sealed[:], scores)
                    Success
                error reason:
                    forecasting(reason)

        def score(actions: i64, outcomes: i64, scores: view[f64], rows: view[i64], broad: f64, share: f64, weights: mutable view[f64], surprise: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if surprise.len != 1
            catch Forecasting::score(actions, outcomes, scores, rows, broad, share, weights):
                loss:
                    surprise[0] <- loss
                    Success
                error reason:
                    forecasting(reason)

        def mix(losses: view[f64], weights: mutable view[f64], surprise: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if surprise.len != 1 or losses.len != weights.len
            work: mutable darray[f64] = [0.0 for _ in weights]
            catch Forecasting::mix_losses(losses, weights, work[:]):
                loss:
                    surprise[0] <- loss
                    Success
                error reason:
                    forecasting(reason)

        def infer(domains: view[i64], parent_ends: view[i64], parents: view[i64], noise_ends: view[i64], noise: view[f64], responses: view[i64], requests: view[i64], most_cases: i64, masses: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            catch Causal::infer(domains, parent_ends, parents, noise_ends, noise, responses, requests, most_cases):
                found:
                    return Shape if found.count != masses.len
                    written(found[:], masses)
                    Success
                error reason:
                    asking(reason)

        def decide(actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], belief: view[f64], depth: i64, budget: i64, discount: f64, action: mutable view[i64], worth: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if action.len != 1 or worth.len != 1
            catch BranchSearch::stochastic_decide(actions, outcomes, ends, targets, observations, chances, rewards, leaves, belief, depth, budget, discount):
                decision:
                    action[0] <- decision.action
                    worth[0] <- decision.worth
                    Success
                error reason:
                    branching(reason)

        def contingent(actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], belief: view[f64], depth: i64, budget: i64, discount: f64, chosen: mutable view[i64], seen: mutable view[i64], parents: mutable view[i64], worths: mutable view[f64], count: mutable view[u64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if count.len != 2
            catch BranchSearch::stochastic_plan(actions, outcomes, ends, targets, observations, chances, rewards, leaves, belief, depth, budget, discount):
                policy:
                    count[0] <- policy.actions.count.u64()
                    count[1] <- policy.steps.u64()
                    return Small if any room in [chosen.len, seen.len, parents.len, worths.len] where room < policy.actions.count
                    written(policy.actions[:], chosen)
                    written(policy.observations[:], seen)
                    written(policy.parents[:], parents)
                    written(policy.values[:], worths)
                    Success
                error reason:
                    branching(reason)

        def adaptive(depths: view[i64], costs: view[f64], rate: f64, settle: i64, period: i64, contexts: view[i64], beliefs: view[f64], visits: mutable view[i64], losses: mutable view[f64], reflex: i64, budget: i64, actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], discount: f64, chosen: mutable view[i64], reached: mutable view[i64], worths: mutable view[f64], steps: mutable view[i64]) -> i32 can[AdaptivePlanning::Interaction, Abort.Panic, Memory.Allocate]:
            return Shape if any room in [chosen.len, reached.len, worths.len, steps.len] where room != contexts.len
            catch AdaptivePlanning::run(depths, costs, rate, settle, period, contexts, beliefs, visits, losses, reflex, budget, actions, outcomes, ends, targets, observations, chances, rewards, leaves, discount):
                episode:
                    written(episode.actions[:], chosen)
                    written(episode.depths[:], reached)
                    written(episode.values[:], worths)
                    written(episode.steps[:], steps)
                    Success
                error reason:
                    adapting(reason)

export fn elisa_agent_forecast_seal(probabilities: view[f64], least: f64, scores: mutable view[f64]) -> i32 = PlanInterface::seal
export fn elisa_agent_forecast_score(actions: i64, outcomes: i64, scores: view[f64], rows: view[i64], broad: f64, share: f64, weights: mutable view[f64], surprise: mutable view[f64]) -> i32 = PlanInterface::score
export fn elisa_agent_forecast_mix(losses: view[f64], weights: mutable view[f64], surprise: mutable view[f64]) -> i32 = PlanInterface::mix
export fn elisa_agent_causal_infer(domains: view[i64], parent_ends: view[i64], parents: view[i64], noise_ends: view[i64], noise: view[f64], responses: view[i64], requests: view[i64], most_cases: i64, masses: mutable view[f64]) -> i32 = PlanInterface::infer
export fn elisa_agent_plan_decide(actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], belief: view[f64], depth: i64, budget: i64, discount: f64, action: mutable view[i64], worth: mutable view[f64]) -> i32 = PlanInterface::decide
export fn elisa_agent_plan_contingent(actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], belief: view[f64], depth: i64, budget: i64, discount: f64, chosen: mutable view[i64], seen: mutable view[i64], parents: mutable view[i64], worths: mutable view[f64], count: mutable view[u64]) -> i32 = PlanInterface::contingent
export fn elisa_agent_plan_adaptive(depths: view[i64], costs: view[f64], rate: f64, settle: i64, period: i64, contexts: view[i64], beliefs: view[f64], visits: mutable view[i64], losses: mutable view[f64], reflex: i64, budget: i64, actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], chances: view[f64], rewards: view[f64], leaves: view[f64], discount: f64, chosen: mutable view[i64], reached: mutable view[i64], worths: mutable view[f64], steps: mutable view[i64]) -> i32 = PlanInterface::adaptive
