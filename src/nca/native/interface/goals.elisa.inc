"""
Inferring goals from moves (THEORY §92), and planning over typed contracts (§2.19), as C calls them. These
calls keep nothing: every array is the caller's.

Goals. A model has a row for each state and move, state by state, whose edges end at `ends`. An edge has a target state and a
chance. `values` holds what each state is worth under each goal, state by state. The one watched is taken to
choose better moves more often, the more so the greater `sureness`, for the worth of the last state it
reaches or, with `along` nonzero, of every state on the way. `goals_infer` reads evidence in pairs, a row and the steps
left at the time, at least 1, and writes each goal's weight after it, from its `priors`.
`goals_expect` writes the chance of each move for each query, a pair of a state and the steps left.
`goals_fit` instead finds the weights of features of states under which paths of moves are likeliest. `choices` holds
the rows taken, path after path, each path ending at `path_ends`. It climbs from the given `weights` for
`rounds` steps at `rate`, held near zero by a Gaussian prior of width `spread`.

Typed plans. A type is spelled in words: a constructor's number followed by the words of its arguments, as many as
`arities` says, where a contract may have a variable in place of a type, -1 for its first and -2 for its second.
`contracts` holds each contract's output and then its inputs, ending at `contract_ends`. A slot is an input that is itself a
way from some types to another: `slot_inputs` and `slot_targets` hold their types, and `contract_slots` says where
each contract's slots end. `sequence` is the constructor of sequences, over which plans may map, or -1.
Request r gives the types of `givens` up to `given_ends[r]` and asks for the one type of `goals` up to
`goal_ends[r]`. `plan_types` answers each with its first plan of the least depth up to `depth`.
`limits` bounds a request: the words of grounding, the cells of a graph column, those of a graph of positions and those of the
table of decisions. A plan's nodes come in an order where each follows those it uses, and its last word names its root.
A given is -1, its position or -1, and its type's word count and words. A map is -2, the node of its body, that of its
source, and its element type's word count and words. Any other node is a contract, its slots and its inputs, the
nodes that fill them, and the word count and words that ground it. `statuses` receives 0, with no words where there
is no plan, or why a request failed. `answered` receives how many requests were answered: with too little room for a
plan the call answers 7, and goes on from `first` when called again with more.
"""
include "../pareto.elisa.inc"
include "../planning_parts/word_table.elisa.inc"
include "../specialize.elisa.inc"
include "../planning_parts/joined_install.elisa.inc"
include "../planning_parts/grounding.elisa.inc"
include "../planning_parts/scoped_install.elisa.inc"
include "../planning_parts/scoped_batch.elisa.inc"
include "../witness.elisa.inc"
include "../shallow.elisa.inc"
include "../map_witness.elisa.inc"
include "../positions.elisa.inc"
include "../scopes.elisa.inc"
include "../inverse.elisa.inc"

module GoalInterface:
    private:
        const Success: i32 = 0
        const Small: i32 = 7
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

        # The kernel numbers its errors by their place, counted from one.
        def translated(status: i64) -> i32:
            match status:
                0: Success
                2: Shape
                3: Impossible
                4: Exceeded
                7: Exceeded
                _: Malformed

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

        def plan(arities: view[i64], contracts: view[i64], contract_ends: view[i64], slot_inputs: view[i64], slot_input_ends: view[i64], slot_targets: view[i64], slot_target_ends: view[i64], contract_slots: view[i64], sequence: i64, givens: view[i64], given_ends: view[i64], goals: view[i64], goal_ends: view[i64], depth: i64, limits: view[i64], first: i64, plans: mutable view[i64], plan_ends: mutable view[i64], statuses: mutable view[i64], answered: mutable view[i64]) -> i32 can[Abort.Panic, Memory.Allocate]:
            return Shape if limits.len != 4 or answered.len != 1
            unpriced: f64[1] = []
            library = ScopedLibrary{arities: arities, program: contracts, ends: contract_ends, slots: SlotPatterns{inputs: slot_inputs, input_ends: slot_input_ends, targets: slot_targets, target_ends: slot_target_ends, rule_slots: contract_slots}, sequence: sequence, charges: RuleCharges{costs: unpriced[0:0], fixed: unpriced[0:0], rates: unpriced[0:0]}}
            catch ScopedBatch::shallow(library, ScopedRequests{givens: givens, given_ends: given_ends, goals: goals, goal_ends: goal_ends}, BatchLimits{words: limits[0], cells: limits[1], positions: limits[2], decisions: limits[3], grounding: depth, depth: depth}, first, PlanColumns{words: plans, ends: plan_ends, statuses: statuses}):
                done:
                    for request in first.usize()..<done.usize() |statuses|:
                        statuses[request] <- translated(statuses[request]).i64()
                    answered[0] <- done
                    Success if done.usize() == given_ends.len else Small
                error reason:
                    refused(reason)

export fn elisa_agent_goals_infer(moves: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], evidence: view[i64], priors: view[f64], sureness: f64, along: u32, weights: mutable view[f64]) -> i32 = GoalInterface::infer
export fn elisa_agent_goals_expect(moves: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], queries: view[i64], priors: view[f64], weights: view[f64], sureness: f64, along: u32, probabilities: mutable view[f64]) -> i32 = GoalInterface::expect
export fn elisa_agent_goals_fit(moves: i64, ends: view[i64], targets: view[i64], chances: view[f64], features: view[f64], choices: view[i64], path_ends: view[i64], spread: f64, rate: f64, rounds: i64, weights: mutable view[f64]) -> i32 = GoalInterface::fit
export fn elisa_agent_plan_types(arities: view[i64], contracts: view[i64], contract_ends: view[i64], slot_inputs: view[i64], slot_input_ends: view[i64], slot_targets: view[i64], slot_target_ends: view[i64], contract_slots: view[i64], sequence: i64, givens: view[i64], given_ends: view[i64], goals: view[i64], goal_ends: view[i64], depth: i64, limits: view[i64], first: i64, plans: mutable view[i64], plan_ends: mutable view[i64], statuses: mutable view[i64], answered: mutable view[i64]) -> i32 = GoalInterface::plan
