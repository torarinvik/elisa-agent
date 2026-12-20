extern exp(x: f64) -> f64
extern log(x: f64) -> f64

error BranchError:
    InvalidModel
    InvalidBelief
    BudgetExceeded

struct BranchMass:
    probability: f64
    log_probability: f64

struct RewardCharge:
    value: f64
    steps: i64

struct BranchDecision:
    action: i64
    worth: f64
    steps: i64

struct PolicyNode:
    action: i64
    observation: i64
    worth: f64
    first_child: i64
    next_sibling: i64

struct BranchOptions:
    decision: BranchDecision
    values: darray[f64]

struct BranchRun:
    decision: BranchDecision
    trace: darray[PolicyNode]
    root_values: darray[f64]

struct PolicyContinuation:
    index: usize
    action: i64
    worth: f64

struct BranchPolicy:
    actions: darray[i64]
    observations: darray[i64]
    parents: darray[i64]
    values: darray[f64]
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

        def edge_start(ends: view[i64], row: i64) -> i64 can[Abort.Panic]:
            0 if row == 0 else ends[row - 1]

        def validate_probabilities(ends: view[i64], probabilities: view[f64]) -> void error[BranchError] can[Abort.Panic]:
            consumed: i64 =
                for end in ends |start: mutable i64 = 0| -> start:
                    raise BranchError.InvalidModel if end <= start or end > probabilities.len.i64()
                    start <-
                        mass: f64 =
                            for probability in probabilities[start:end] |total: mutable f64 = 0.0| -> total:
                                raise BranchError.InvalidModel if not (probability >= 0.0 and probability <= 1.0)
                                total += probability
                        if mass < 0.999999999999 or mass > 1.000000000001:
                            raise BranchError.InvalidModel
                        else:
                            end
            raise BranchError.InvalidModel if consumed != probabilities.len.i64()

        def stochastic_reward(actions: i64, action: i64, row: view[f64], ends: view[i64], probabilities: view[f64], rewards: view[f64], budget: i64) -> RewardCharge error[BranchError] can[Abort.Panic]:
            reward, charged =
                for state, weight in row.enumerate() |value: mutable f64 = 0.0, charged: mutable i64 = 0| -> (value, charged):
                    if weight > 0.0:
                        action_row: i64 = state * actions + action
                        for edge in edge_start(ends, action_row)..<ends[action_row] |value, charged|:
                            if probabilities[edge] > 0.0:
                                raise BranchError.BudgetExceeded if charged == budget
                                value += weight * (probabilities[edge] * rewards[edge])
                                charged += 1
            RewardCharge{value: reward, steps: charged}

        def accumulate_outcome(states: i64, base: i64, child: i64, actions: i64, action: i64, outcome: i64, ends: view[i64], targets: view[i64], observations: view[i64], probabilities: view[f64], beliefs: mutable view[f64], log_scale: f64, scaled: bool) -> f64 can[Abort.Panic]:
            for state in 0..<states |beliefs, total: mutable f64 = 0.0| -> total:
                if beliefs[base + state] > 0.0:
                    row: i64 = state * actions + action
                    for edge in edge_start(ends, row)..<ends[row] |beliefs, total|:
                        if observations[edge] == outcome and probabilities[edge] > 0.0:
                            term: f64 =
                                if scaled:
                                    exp(log(beliefs[base + state]) + log(probabilities[edge]) - log_scale)
                                else:
                                    beliefs[base + state] * probabilities[edge]
                            beliefs[child + targets[edge]] += term
                            total += term

        def outcome_scale(states: i64, base: i64, actions: i64, action: i64, outcome: i64, ends: view[i64], observations: view[i64], probabilities: view[f64], beliefs: view[f64]) -> f64 can[Abort.Panic]:
            for state in 0..<states |best: mutable f64 = log(0.0)| -> best:
                if beliefs[base + state] > 0.0:
                    row: i64 = state * actions + action
                    for edge in edge_start(ends, row)..<ends[row] |best|:
                        if observations[edge] == outcome and probabilities[edge] > 0.0:
                            term: f64 = log(beliefs[base + state]) + log(probabilities[edge])
                            best <- term if term > best

        def stochastic_child(states: i64, level: i64, actions: i64, action: i64, outcome: i64, ends: view[i64], targets: view[i64], observations: view[i64], probabilities: view[f64], beliefs: mutable view[f64]) -> BranchMass error[BranchError] can[Abort.Panic]:
            base: i64 = level * states
            child: i64 = base + states
            for state in 0..<states |beliefs|:
                beliefs[child + state] <- 0.0
            ordinary: f64 = accumulate_outcome(states, base, child, actions, action, outcome, ends, targets, observations, probabilities, beliefs, 0.0, false)
            if ordinary >= 1e-280:
                raise BranchError.InvalidBelief if not finite(ordinary)
                for state in 0..<states |beliefs|:
                    beliefs[child + state] /= ordinary
                BranchMass{probability: ordinary, log_probability: 0.0}
            else:
                # Preserve the conditional policy even if its incoming
                # probability is too small to represent as a float.
                scale: f64 = outcome_scale(states, base, actions, action, outcome, ends, observations, probabilities, beliefs)
                if not finite(scale):
                    BranchMass{probability: -1.0, log_probability: 0.0}
                else:
                    for state in 0..<states |beliefs|:
                        beliefs[child + state] <- 0.0
                    normalizer: f64 = accumulate_outcome(states, base, child, actions, action, outcome, ends, targets, observations, probabilities, beliefs, scale, true)
                    for state in 0..<states |beliefs|:
                        beliefs[child + state] /= normalizer
                    BranchMass{probability: 0.0, log_probability: scale + log(normalizer)}

        def weighted(value: f64, mass: BranchMass) -> f64:
            if mass.probability > 0.0:
                value * mass.probability
            elif value == 0.0:
                0.0
            else:
                magnitude: f64 = exp(mass.log_probability + log(value if value > 0.0 else -value))
                magnitude if value > 0.0 else -magnitude

        def terminal(belief: view[f64], leaves: view[f64]) -> f64 can[Abort.Panic]:
            for state, value in leaves.enumerate() |total: mutable f64 = 0.0| -> total:
                total += belief[state] * value

        def complete_rows(actions: i64, states: i64, rows: i64) -> bool:
            requires states > 0
            actions <= rows / states and rows == states * actions

        # Each state is a caller-defined world/state pair. The deterministic
        # transition rows are state-major and action-minor.
        @inline(always)
        def search(actions: i64, outcomes: i64, targets: view[i64], observations: view[i64], rewards: view[f64], leaves: view[f64], initial: view[f64], depth: i64, budget: i64, discount: f64, retain: bool, alternatives: bool, stochastic: bool, ends: view[i64], probabilities: view[f64]) -> BranchRun error[BranchError] can[Memory.Allocate, Abort.Panic]:
            states: i64 = initial.len.i64()
            raise BranchError.InvalidModel if:
                states <= 0 or actions <= 0 or outcomes <= 0 or targets.len != observations.len or targets.len != rewards.len or leaves.len != initial.len
                not complete_rows(actions, states, ends.len.i64() if stochastic else targets.len.i64())
            if stochastic:
                raise BranchError.InvalidModel if probabilities.len != targets.len
                try validate_probabilities(ends, probabilities)
            raise BranchError.InvalidModel if:
                (any target in targets where target < 0 or target >= states) or (any seen in observations where seen < 0 or seen >= outcomes)
                (any reward in rewards where not finite(reward)) or (any value in leaves where not finite(value)) or not (discount > 0.0 and discount <= 1.0)
            raise BranchError.InvalidBelief if (any weight in initial where not (weight >= 0.0 and finite(weight))) or not (any weight in initial where weight > 0.0)
            raise BranchError.InvalidModel if depth < 0 or budget < 1
            raise BranchError.BudgetExceeded if depth > budget or depth >= 1152921504606846975 / states
            slots: i64 = depth + 1
            while level >= 0 |level: mutable i64 = 0, charged: mutable i64 = 0, beliefs: mutable darray[f64] = [0.0 if index >= states else initial[index] for index in 0..<(slots * states)], choices: mutable darray[i64] = [0 for _ in 0..<slots], actions_seen: mutable darray[i64] = [0 for _ in 0..<slots], next_outcome: mutable darray[i64] = [-1 for _ in 0..<slots], trial: mutable darray[f64] = [0.0 for _ in 0..<slots], best: mutable darray[f64] = [0.0 for _ in 0..<slots], trial_heads: mutable darray[i64] = [-1 for _ in 0..<(slots if retain else 0)], best_heads: mutable darray[i64] = [-1 for _ in 0..<(slots if retain else 0)], trace: mutable darray[PolicyNode] = [], root_values: mutable darray[f64] = [0.0 for _ in 0..<(actions if alternatives and depth > 0 else 0)], scales: mutable darray[BranchMass] = [BranchMass{probability: 1.0, log_probability: 0.0} for _ in 0..<(slots if stochastic else 0)]| -> BranchRun{decision: BranchDecision{action: choices[0], worth: best[0], steps: charged}, trace: trace, root_values: root_values}:
                if level == depth or actions_seen[level] == actions:
                    value: f64 =
                        if level == depth:
                            terminal(beliefs[level * states:(level + 1) * states], leaves)
                        else:
                            best[level]
                    raise BranchError.InvalidBelief if not finite(value)
                    if retain:
                        node: PolicyNode =
                            action: i64 = -1 if level == depth else choices[level]
                            children: i64 = -1 if level == depth else best_heads[level]
                            if level == 0:
                                PolicyNode{action: action, observation: -1, worth: value, first_child: children, next_sibling: -1}
                            else:
                                mass: f64 =
                                    if stochastic:
                                        1.0
                                    else:
                                        for weight in beliefs[level * states:(level + 1) * states] |total: mutable f64 = 0.0| -> total:
                                            total += weight
                                raise BranchError.InvalidBelief if not (mass > 0.0 and finite(mass) and finite(value / mass))
                                PolicyNode{action: action, observation: next_outcome[level - 1] - 1, worth: value / mass, first_child: children, next_sibling: trial_heads[level - 1]}
                        if level > 0:
                            trial_heads[level - 1] <- trace.count.i64()
                        trace.push(node)
                    if level == 0:
                        return BranchRun{decision: BranchDecision{action: -1 if depth == 0 else choices[0], worth: value, steps: charged}, trace: trace, root_values: root_values}
                    level -= 1
                    trial[level] += discount * (weighted(value, scales[level + 1]) if stochastic else value)
                elif next_outcome[level] < 0:
                    if stochastic:
                        trial[level] <- |charged|
                            work: RewardCharge = try stochastic_reward(actions, actions_seen[level], beliefs[level * states:(level + 1) * states], ends, probabilities, rewards, budget - charged)
                            charged += work.steps
                            work.value
                    else:
                        charged <-
                            count: i64 =
                                for weight in beliefs[level * states:(level + 1) * states] |count: mutable i64 = 0| -> count:
                                    count += 1 if weight > 0.0
                            raise BranchError.BudgetExceeded if count > budget - charged
                            charged + count
                        trial[level] <- immediate(actions, actions_seen[level], beliefs[level * states:(level + 1) * states], rewards)
                    next_outcome[level] <- 0
                    trial_heads[level] <- -1 if retain
                elif next_outcome[level] == outcomes:
                    raise BranchError.InvalidBelief if not finite(trial[level])
                    root_values[actions_seen[level]] <- trial[level] if alternatives and level == 0
                    if actions_seen[level] == 0 or trial[level] > best[level]:
                        best[level] <- trial[level]
                        choices[level] <- actions_seen[level]
                        best_heads[level] <- trial_heads[level] if retain
                    actions_seen[level] += 1
                    next_outcome[level] <- -1
                else:
                    next_level: i64 = |beliefs, next_outcome, scales|
                        seen: i64 = next_outcome[level]
                        next_outcome[level] += 1
                        if stochastic:
                            chance: BranchMass = try stochastic_child(states, level, actions, actions_seen[level], seen, ends, targets, observations, probabilities, beliefs[0:beliefs.count])
                            if chance.probability < 0.0:
                                level
                            else:
                                scales[level + 1] <- chance
                                level + 1
                        else:
                            level + 1 if child_row(states, level, actions, actions_seen[level], seen, targets, observations, beliefs[0:beliefs.count]) else level
                    if next_level > level:
                        level <- next_level
                        actions_seen[level] <- 0
                        next_outcome[level] <- -1

        # Project only descendants of the selected root. Parents precede
        # children in this representation and the root's parent is -1.
        def project(trace: view[PolicyNode], steps: i64) -> BranchPolicy can[Memory.Allocate, Abort.Panic]:
            actions, observations, parents, values =
                while index < pending.count.i64() |index: mutable i64 = 0, pending: mutable darray[i64] = [trace.len.i64() - 1], actions: mutable darray[i64] = [], observations: mutable darray[i64] = [], parents: mutable darray[i64] = [-1], values: mutable darray[f64] = []| -> (actions, observations, parents, values):
                    index <- |pending, actions, observations, parents, values|
                        node: PolicyNode = trace[pending[index]]
                        actions.push(node.action)
                        observations.push(node.observation)
                        values.push(node.worth)
                        while sibling >= 0 |sibling: mutable i64 = node.first_child, pending, parents| -> index + 1:
                            pending.push(sibling)
                            parents.push(index)
                            sibling <- trace[sibling].next_sibling
            BranchPolicy{actions: actions, observations: observations, parents: parents, values: values, steps: steps}

    public:
        # Start at index zero. Reuse the returned index only with this policy.
        # Projection emits increasing parent indices and prepends each outcome
        # to its sibling list, so observations within a parent are descending.
        def follow(policy: BranchPolicy&, parent: usize, observed: i64) -> PolicyContinuation? can[Abort.Panic]:
            child =
                count = policy.parents.len
                return null if:
                    observed < 0 or parent >= count
                    policy.actions.len != count or policy.observations.len != count or policy.values.len != count
                    policy.actions[parent] < 0
                while first < end |first: mutable usize = parent + 1, end: mutable usize = count| -> first:
                    middle = first + (end - first) / 2
                    owner = policy.parents[middle]
                    if owner < parent.i64() or (owner == parent.i64() and policy.observations[middle] > observed):
                        first <- middle + 1
                    else:
                        end <- middle
            return null if child == policy.parents.len or policy.parents[child] != parent.i64() or policy.observations[child] != observed
            PolicyContinuation{index: child, action: policy.actions[child], worth: policy.values[child]}

        # Each history starts at the root. Empty histories request the root.
        # A terminal action is -1. A missing continuation is -2.
        def actions_after(policy: BranchPolicy&, observations: view[i64], ends: view[i64], selected: mutable view[i64]) -> void error[BranchError] can[Abort.Panic]:
            raise BranchError.InvalidModel if:
                policy.actions.len == 0 or ends.len != selected.len
                observations.len.i64() != (0 if ends.len == 0 else ends[ends.len - 1])
            for index, end in ends.enumerate():
                raise BranchError.InvalidModel if end < 0 or (index > 0 and end < ends[index - 1])
            for index, end in ends.enumerate() |selected|:
                selected[index] <-
                    start = 0 if index == 0 else ends[index - 1]
                    for seen in observations[start:end] |parent: mutable usize = 0, action: mutable i64 = policy.actions[0]| -> action:
                        if follow(policy, parent, seen) is child:
                            parent <- child.index
                            action <- child.action
                        else:
                            action <- -2
                            break

        def decide(actions: i64, outcomes: i64, targets: view[i64], observations: view[i64], rewards: view[f64], leaves: view[f64], initial: view[f64], depth: i64, budget: i64, discount: f64) -> BranchDecision error[BranchError] can[Memory.Allocate, Abort.Panic]:
            run: BranchRun = try search(actions, outcomes, targets, observations, rewards, leaves, initial, depth, budget, discount, false, false, false, targets[0:0], rewards[0:0])
            run.decision

        def plan(actions: i64, outcomes: i64, targets: view[i64], observations: view[i64], rewards: view[f64], leaves: view[f64], initial: view[f64], depth: i64, budget: i64, discount: f64) -> BranchPolicy error[BranchError] can[Memory.Allocate, Abort.Panic]:
            run: BranchRun = try search(actions, outcomes, targets, observations, rewards, leaves, initial, depth, budget, discount, true, false, false, targets[0:0], rewards[0:0])
            project(run.trace[0:run.trace.count], run.decision.steps)

        def stochastic_decide(actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], probabilities: view[f64], rewards: view[f64], leaves: view[f64], initial: view[f64], depth: i64, budget: i64, discount: f64) -> BranchDecision error[BranchError] can[Memory.Allocate, Abort.Panic]:
            run: BranchRun = try search(actions, outcomes, targets, observations, rewards, leaves, initial, depth, budget, discount, false, false, true, ends, probabilities)
            run.decision

        def stochastic_plan(actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], probabilities: view[f64], rewards: view[f64], leaves: view[f64], initial: view[f64], depth: i64, budget: i64, discount: f64) -> BranchPolicy error[BranchError] can[Memory.Allocate, Abort.Panic]:
            run: BranchRun = try search(actions, outcomes, targets, observations, rewards, leaves, initial, depth, budget, discount, true, false, true, ends, probabilities)
            project(run.trace[0:run.trace.count], run.decision.steps)

        def evaluate(actions: i64, outcomes: i64, ends: view[i64], targets: view[i64], observations: view[i64], probabilities: view[f64], rewards: view[f64], leaves: view[f64], initial: view[f64], depth: i64, budget: i64, discount: f64, alternatives: bool) -> BranchOptions error[BranchError] can[Memory.Allocate, Abort.Panic]:
            run: BranchRun =
                if ends.len > 0:
                    try search(actions, outcomes, targets, observations, rewards, leaves, initial, depth, budget, discount, false, alternatives, true, ends, probabilities)
                else:
                    try search(actions, outcomes, targets, observations, rewards, leaves, initial, depth, budget, discount, false, alternatives, false, ends, probabilities)
            BranchOptions{decision: run.decision, values: run.root_values}

        # Condition a two-row workspace on a realized observation. Its
        # first row holds the prior on entry and the normalized posterior
        # on return. The installed model and action must be validated.
        def revise(actions: i64, action: i64, seen: i64, ends: view[i64], targets: view[i64], observations: view[i64], probabilities: view[f64], workspace: mutable view[f64]) -> void error[BranchError] can[Abort.Panic]:
            states: i64 = workspace.len.i64() / 2
            if ends.len > 0:
                raise BranchError.InvalidBelief if (try stochastic_child(states, 0, actions, action, seen, ends, targets, observations, probabilities, workspace)).probability < 0.0
                for index in 0..<states |workspace|:
                    workspace[index] <- workspace[states + index]
            else:
                raise BranchError.InvalidBelief if not child_row(states, 0, actions, action, seen, targets, observations, workspace)
                mass: f64 =
                    for weight in workspace[states:states * 2] |total: mutable f64 = 0.0| -> total:
                        total += weight
                raise BranchError.InvalidBelief if not (mass > 0.0 and finite(mass))
                for index in 0..<states |workspace|:
                    workspace[index] <- workspace[states + index] / mass
