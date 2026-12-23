"""
Inferring goals from moves (THEORY §92), as C calls it. These calls keep nothing: every array is the
caller's.

A model has a row for each state and move, state by state, whose edges end at `ends`. An edge has a target state and a
chance. `values` holds what each state is worth under each goal, state by state. The one watched is taken to
choose better moves more often, the more so the greater `sureness`, for the worth of the last state it
reaches or, with `along` nonzero, of every state on the way. `goals_infer` reads evidence in pairs, a row and the steps
left at the time, at least 1, and writes each goal's weight after it, from its `priors`.
`goals_expect` writes the chance of each move for each query, a pair of a state and the steps left.
`goals_fit` instead finds the weights of features of states under which paths of moves are likeliest. `choices` holds
the rows taken, path after path, each path ending at `path_ends`. It climbs from the given `weights` for
`rounds` steps at `rate`, held near zero by a Gaussian prior of width `spread`.
"""
include "../planning.elisa.inc"
include "../inverse.elisa.inc"

module GoalInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Malformed: i32 = 90
        const Exceeded: i32 = 91
        const Impossible: i32 = 92

        def refused(reason: PlanningError) -> i32:
            match reason:
                PlanningError.InvalidGraph: Malformed
                PlanningError.InvalidWorkspace: Shape
                PlanningError.InvalidCost: Impossible
                PlanningError.ResourceLimit: Exceeded
                PlanningError.RequiresScope: Malformed
                PlanningError.Unsupported: Malformed
                PlanningError.DecisionLimit: Exceeded

        def written(found: view[f64], output: mutable view[f64]) -> i32 can[Abort.Panic]:
            return Shape if found.len != output.len
            for index, value in found.enumerate() |output| -> Success:
                output[index] <- value

    public:
        def infer(moves: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], evidence: view[i64], priors: view[f64], sureness: f64, along: u32, weights: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if weights.len != priors.len
            catch Inverse::infer_goals(moves, ends, targets, chances, values, evidence, priors, sureness, along != 0):
                found: written(found[:], weights)
                error reason: refused(reason)

        def expect(moves: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], queries: view[i64], priors: view[f64], weights: view[f64], sureness: f64, along: u32, probabilities: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            catch Inverse::expected_moves(moves, ends, targets, chances, values, queries, priors, weights, sureness, along != 0, probabilities):
                _: Success
                error reason: refused(reason)

        def fit(moves: i64, ends: view[i64], targets: view[i64], chances: view[f64], features: view[f64], choices: view[i64], path_ends: view[i64], spread: f64, rate: f64, rounds: i64, weights: mutable view[f64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Malformed if rounds < 1
            catch Inverse::paths(moves, ends, targets, chances, features, choices, path_ends, weights, spread, rate, rounds):
                found: written(found[:], weights)
                error reason: refused(reason)

export fn elisa_agent_goals_infer(moves: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], evidence: view[i64], priors: view[f64], sureness: f64, along: u32, weights: mutable view[f64]) -> i32 = GoalInterface::infer
export fn elisa_agent_goals_expect(moves: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], queries: view[i64], priors: view[f64], weights: view[f64], sureness: f64, along: u32, probabilities: mutable view[f64]) -> i32 = GoalInterface::expect
export fn elisa_agent_goals_fit(moves: i64, ends: view[i64], targets: view[i64], chances: view[f64], features: view[f64], choices: view[i64], path_ends: view[i64], spread: f64, rate: f64, rounds: i64, weights: mutable view[f64]) -> i32 = GoalInterface::fit
