error BranchError:
    InvalidModel
    InvalidBelief
    BudgetExceeded

struct BranchDecision:
    action: i64
    worth: f64
    steps: i64

# Work on unnormalized outcome masses. An additive terminal value and
# every discounted continuation are homogeneous in those masses.
module BranchSearch:
    private:
        def finite(value: f64) -> bool:
            value - value == 0.0

        def immediate(actions: i64, action: i64, row: view[f64], rewards: view[f64]) -> f64 can[Abort.Panic]:
            for state, weight in row.enumerate() |value: mutable f64 = 0.0| -> value:
                value += weight * rewards[state * actions + action] if weight > 0.0

        def child_row(states: i64, level: i64, actions: i64, action: i64, outcome: i64, targets: view[i64], observations: view[i64], beliefs: mutable view[f64]) -> bool can[Abort.Panic]:
            base: i64 = level * states
            child: i64 = base + states
            for state in 0..<states |beliefs|:
                beliefs[child + state] <- 0.0
            for state in 0..<states |beliefs, present: mutable bool = false| -> present:
                row: i64 = state * actions + action
                if observations[row] == outcome and beliefs[base + state] > 0.0:
                    beliefs[child + targets[row]] += beliefs[base + state]
                    present <- true

        def terminal(belief: view[f64], leaves: view[f64]) -> f64 can[Abort.Panic]:
            for state, value in leaves.enumerate() |total: mutable f64 = 0.0| -> total:
                total += belief[state] * value

    public:
        # Each state is a caller-defined world/state pair. The deterministic
        # transition rows are state-major and action-minor.
        def decide(actions: i64, outcomes: i64, targets: view[i64], observations: view[i64], rewards: view[f64], leaves: view[f64], initial: view[f64], depth: i64, budget: i64, discount: f64) -> BranchDecision error[BranchError] can[Memory.Allocate, Abort.Panic]:
            states: i64 = initial.len.i64()
            raise BranchError.InvalidModel if states <= 0 or actions <= 0 or outcomes <= 0 or targets.len != observations.len or targets.len != rewards.len or leaves.len != initial.len
            raise BranchError.InvalidModel if actions > targets.len.i64() / states or targets.len.i64() != states * actions
            raise BranchError.InvalidModel if (any target in targets where target < 0 or target >= states) or (any seen in observations where seen < 0 or seen >= outcomes)
            raise BranchError.InvalidModel if (any reward in rewards where not finite(reward)) or (any value in leaves where not finite(value)) or not (discount > 0.0 and discount <= 1.0)
            raise BranchError.InvalidBelief if (any weight in initial where not (weight >= 0.0 and finite(weight))) or not (any weight in initial where weight > 0.0)
            raise BranchError.InvalidModel if depth < 0 or budget < 1
            raise BranchError.BudgetExceeded if depth > budget or depth >= 1152921504606846975 / states
            slots: i64 = depth + 1
            while level >= 0 |level: mutable i64 = 0, charged: mutable i64 = 0, beliefs: mutable darray[f64] = [0.0 if index >= states else initial[index] for index in 0..<(slots * states)], choices: mutable darray[i64] = [0 for _ in 0..<slots], actions_seen: mutable darray[i64] = [0 for _ in 0..<slots], next_outcome: mutable darray[i64] = [-1 for _ in 0..<slots], trial: mutable darray[f64] = [0.0 for _ in 0..<slots], best: mutable darray[f64] = [0.0 for _ in 0..<slots]| -> BranchDecision{action: choices[0], worth: best[0], steps: charged}:
                if level == depth or actions_seen[level] == actions:
                    value: f64 =
                        if level == depth:
                            terminal(beliefs[level * states:(level + 1) * states], leaves)
                        else:
                            best[level]
                    raise BranchError.InvalidBelief if not finite(value)
                    if level == 0:
                        return BranchDecision{action: -1 if depth == 0 else choices[0], worth: value, steps: charged}
                    level -= 1
                    trial[level] += discount * value
                elif next_outcome[level] < 0:
                    charged <-
                        count: i64 =
                            for weight in beliefs[level * states:(level + 1) * states] |count: mutable i64 = 0| -> count:
                                count += 1 if weight > 0.0
                        raise BranchError.BudgetExceeded if count > budget - charged
                        charged + count
                    trial[level] <- immediate(actions, actions_seen[level], beliefs[level * states:(level + 1) * states], rewards)
                    next_outcome[level] <- 0
                elif next_outcome[level] == outcomes:
                    raise BranchError.InvalidBelief if not finite(trial[level])
                    if actions_seen[level] == 0 or trial[level] > best[level]:
                        best[level] <- trial[level]
                        choices[level] <- actions_seen[level]
                    actions_seen[level] += 1
                    next_outcome[level] <- -1
                else:
                    next_level: i64 = |beliefs, next_outcome|
                        seen: i64 = next_outcome[level]
                        next_outcome[level] += 1
                        level + 1 if child_row(states, level, actions, actions_seen[level], seen, targets, observations, beliefs[0:beliefs.count]) else level
                    if next_level > level:
                        level <- next_level
                        actions_seen[level] <- 0
                        next_outcome[level] <- -1
