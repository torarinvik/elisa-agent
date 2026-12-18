include "./stochastic.elisa.inc"

extern exp(x: f64) -> f64

# Soft Bellman values and their weight derivatives (§92.2). Transition
# rows are indexed by state * actions + choice. Empty rows are permitted
# only for states reached exclusively at the terminal horizon.
module Inverse:
    private:
        def validate(actions: i64, ends: view[i64], targets: view[i64], chances: view[f64], features: view[f64], observations: view[i64], limits: view[i64], root: i64, weights: view[f64]) -> i64 error[PlanningError] can[Abort.Panic]:
            ensure actions > 0
            raise PlanningError.InvalidGraph if actions <= 0 or ends.len == 0 or ends.len.i64() % actions != 0
            states: i64 = ends.len.i64() / actions
            raise PlanningError.InvalidGraph if:
                root < -1 or root >= states or (root >= 0 and limits.len == 0)
                any choice in observations where choice < 0 or choice >= ends.len.i64()
            raise PlanningError.InvalidCost if (any weight in weights where not Stochastic::finite(weight)) or (any value in features where not Stochastic::finite(value))
            raise PlanningError.ResourceLimit if weights.len.i64() >= 9223372036854775807 / 16 / max(max(actions, states), 1)
            raise PlanningError.InvalidGraph if features.len.i64() != states * weights.len.i64()
            try Stochastic::validate_rows(states, ends, targets, chances, true)
            seen: i64 =
                for limit in limits |start: mutable i64 = 0| -> start:
                    raise PlanningError.InvalidGraph if limit < start or limit > observations.len.i64()
                    start <- limit
            if seen == observations.len.i64():
                states
            else:
                raise PlanningError.InvalidGraph

        # Discover only reachable (state, remaining steps) pairs. The next
        # shorter layer includes both successors and new observations.
        def schedule(actions: i64, ends: view[i64], targets: view[i64], observations: view[i64], limits: view[i64], root: i64) -> (order: darray[i64], starts: darray[i64]) error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            requires actions > 0
            for offset in 0..<limits.len.i64() |order: mutable darray[i64] = [], marks: mutable darray[i64] = [-1 for _ in 0..<(ends.len.i64() / actions)], starts: mutable darray[i64] = [0 for _ in 0..<(limits.len + 1)]| -> (order, starts):
                layer: i64 = limits.len.i64() - 1 - offset
                if offset == 0:
                    if root >= 0:
                        marks[root] <- layer
                        order.push(root)
                else:
                    for index in starts[layer + 2]..<starts[layer + 1] |marks, order|:
                        first: i64 = order[index] * actions
                        for target in targets[(0 if first == 0 else ends[first - 1]):ends[first + actions - 1]] |marks, order|:
                            if marks[target] != layer:
                                marks[target] <- layer
                                order.push(target)
                for choice in observations[(0 if layer == 0 else limits[layer - 1]):limits[layer]] |marks, order|:
                    state: i64 = choice / actions
                    if marks[state] != layer:
                        marks[state] <- layer
                        order.push(state)
                starts[layer] <- order.count.i64()
                for index in starts[layer + 1]..<starts[layer]:
                    first: i64 = order[index] * actions
                    for row in first..<(first + actions):
                        raise PlanningError.InvalidGraph if ends[row] == (0 if row == 0 else ends[row - 1])

        def reward(weights: view[f64], features: view[f64]) -> f64 can[Abort.Panic]:
            requires weights.len == features.len
            total, correction =
                for index, weight in weights.enumerate() |value: mutable f64 = 0.0, carry: mutable f64 = 0.0| -> (value, carry):
                    term: f64 = weight * features[index]
                    carry += Stochastic::residual(value, term, value + term)
                    value += term
            total + correction

        # Column zero holds the soft value. Other columns hold derivatives.
        def conditional(row: i64, column: i64, width: i64, ends: view[i64], targets: view[i64], chances: view[f64], features: view[f64], rewards: view[f64], previous: view[f64], terminal: bool) -> f64 can[Abort.Panic]:
            requires row >= 0 and row < ends.len.i64() and column >= 0 and column <= width
            total, correction =
                for edge in (0 if row == 0 else ends[row - 1])..<ends[row] |value: mutable f64 = 0.0, carry: mutable f64 = 0.0| -> (value, carry):
                    term: f64 =
                        target: i64 = targets[edge]
                        immediate: f64 = rewards[target] if column == 0 else features[target * width + column - 1]
                        chances[edge] * (immediate + (0.0 if terminal else previous[target * (width + 1) + column]))
                    carry += Stochastic::residual(value, term, value + term)
                    value += term
            total + correction

        def layer(actions: i64, ends: view[i64], targets: view[i64], chances: view[f64], features: view[f64], rewards: view[f64], states: view[i64], moves: view[i64], terminal: bool, root: i64, history: mutable view[f64], prior: i64, counts: mutable view[i64], scores: mutable view[f64], policy: mutable view[f64], gradient: mutable view[f64], result: mutable view[f64]) -> f64 error[PlanningError] can[Abort.Panic]:
            requires actions > 0 and policy.len.i64() == actions and counts.len == ends.len
            width: i64 = gradient.len.i64()
            stride: i64 = width + 1
            cells: i64 = history.len.i64() / 2
            next: i64 = cells - prior
            for choice in moves |counts|:
                counts[choice] += 1
            for state in states |history, counts, scores, policy, gradient, result, likelihood: mutable f64 = 0.0| -> likelihood:
                first: i64 = state * actions
                _ = |scores, policy, history, likelihood, result|
                    top: f64 = |scores|
                        for action in 0..<actions |scores, maximum: mutable f64 = 0.0| -> maximum:
                            for column in 0..<stride |scores|:
                                assert(first + action >= 0 and first + action < ends.len.i64() and column >= 0 and column <= width)
                                scores[action * stride + column] <- conditional(first + action, column, width, ends, targets, chances, features, rewards, history[prior:prior + cells], terminal)
                            maximum <- scores[action * stride] if action == 0 or scores[action * stride] > maximum
                    scale: f64 = |policy|
                        for action in 0..<actions |policy, total: mutable f64 = 0.0| -> total:
                            policy[action] <- exp(scores[action * stride] - top)
                            total += policy[action]
                    raise PlanningError.InvalidCost if not (scale >= 1.0 and Stochastic::finite(top))
                    normalizer: f64 = log(scale)
                    history[next + state * stride] <- top + normalizer
                    for action in 0..<actions |policy, likelihood, result|:
                        policy[action] <- policy[action] / scale
                        result[1 + 2 * width + action] <- policy[action] if state == root
                        if counts[first + action] > 0:
                            likelihood += counts[first + action].f64() * ((scores[action * stride] - top) - normalizer)
                for column in 1..<stride |history, gradient, result|:
                    expected: f64 =
                        total, correction =
                            for action, probability in policy.enumerate() |value: mutable f64 = 0.0, carry: mutable f64 = 0.0| -> (value, carry):
                                term: f64 = probability * scores[action * stride + column]
                                carry += Stochastic::residual(value, term, value + term)
                                value += term
                        total + correction
                    raise PlanningError.InvalidCost if not Stochastic::finite(expected)
                    history[next + state * stride + column] <- expected
                    result[width + column] <- expected if state == root
                    for action in 0..<actions |gradient|:
                        if counts[first + action] > 0:
                            gradient[column - 1] += counts[first + action].f64() * (scores[action * stride + column] - expected)
                for action in 0..<actions |counts|:
                    counts[first + action] <- 0

        # Hard Bellman values for one goal. Scores are retained for the
        # observations in this layer and overwritten in the next layer.
        def hard_layer(actions: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], states: view[i64], history: mutable view[f64], next: i64, scores: mutable view[f64], immediate: bool, terminal: bool) -> void error[PlanningError] can[Abort.Panic]:
            requires actions > 0
            prior: i64 = history.len.i64() / 2 - next
            for state in states |history, scores|:
                first: i64 = state * actions
                history[next + state] <- |scores|
                    for row in first..<(first + actions) |scores, best: mutable f64 = 0.0| -> best:
                        worth: f64 =
                            total, correction =
                                for edge in (0 if row == 0 else ends[row - 1])..<ends[row] |sum: mutable f64 = 0.0, carry: mutable f64 = 0.0| -> (sum, carry):
                                    term: f64 =
                                        target: i64 = targets[edge]
                                        chances[edge] * ((values[target] if immediate else 0.0) + (0.0 if terminal else history[prior + target]))
                                    carry += Stochastic::residual(sum, term, sum + term)
                                    sum += term
                            total + correction
                        raise PlanningError.InvalidCost if not Stochastic::finite(worth)
                        scores[row] <- worth
                        best <- worth if row == first or worth > best

        def centered(worth: f64, best: f64, sureness: f64) -> f64:
            difference: f64 = worth - best
            if sureness == 0.0:
                0.0
            elif Stochastic::finite(difference) or sureness >= 1.0:
                sureness * difference
            else:
                sureness * worth - sureness * best

        def log_normalizer(scores: view[f64], best: f64, sureness: f64) -> f64 can[Abort.Panic]:
            scale: f64 =
                for worth in scores |total: mutable f64 = 0.0| -> total:
                    total += exp(centered(worth, best, sureness))
            log(scale)

    public:
        # limits[k-1] ends the observations with k moves left. A query root
        # (or -1 for none) uses the largest horizon. With zero rounds return
        # log likelihood, penalized gradient, root expectations and policy.
        # Positive rounds return only the fitted weights.
        def solve(actions: i64, ends: view[i64], targets: view[i64], chances: view[f64], features: view[f64], observations: view[i64], limits: view[i64], root: i64, initial: view[f64], spread: f64, rate: f64, rounds: i64) -> darray[f64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidCost if rounds < 0 or not (spread > 0.0 and Stochastic::finite(spread) and Stochastic::finite(rate))
            states: i64 = try validate(actions, ends, targets, chances, features, observations, limits, root, initial)
            width: i64 = initial.len.i64()
            stride: i64 = width + 1
            cells: i64 = states * stride
            order, starts = try schedule(actions, ends, targets, observations, limits, root)
            for _ in 0..<max(rounds, 1) |weights: mutable darray[f64] = [weight for weight in initial], rewards: mutable darray[f64] = [0.0 for _ in 0..<states], counts: mutable darray[i64] = [0 for _ in ends], history: mutable darray[f64] = [0.0 for _ in 0..<(2 * cells)], scores: mutable darray[f64] = [0.0 for _ in 0..<(actions * stride)], policy: mutable darray[f64] = [0.0 for _ in 0..<actions], gradient: mutable darray[f64] = [0.0 for _ in initial], result: mutable darray[f64] = [0.0 for _ in 0..<(1 + 2 * width + actions)]| -> weights:
                for state in 0..<states |rewards|:
                    assert(weights.count == features[state * width:(state + 1) * width].len)
                    rewards[state] <- reward(weights[0:weights.count], features[state * width:(state + 1) * width])
                for index, weight in weights.enumerate() |gradient|:
                    gradient[index] <- -weight / spread / spread
                result[0] <- |history, counts, scores, policy, gradient, result|
                    for depth, stop in limits.enumerate() |history, counts, scores, policy, gradient, result, total: mutable f64 = 0.0, first: mutable i64 = 0| -> total:
                        total <- |history, counts, scores, policy, gradient, result|
                            query: i64 = root if depth + 1 == limits.len.i64() else -1
                            prior: i64 = (depth % 2) * cells
                            total + (try layer(
                                actions, ends, targets, chances, features, rewards[0:rewards.count],
                                order[starts[depth + 1]:starts[depth]], observations[first:stop],
                                depth == 0, query, history[0:history.count], prior,
                                counts[0:counts.count], scores[0:scores.count], policy[0:policy.count],
                                gradient[0:gradient.count], result[0:result.count]))
                        first <- stop
                if rounds == 0:
                    for index, step in gradient.enumerate() |result|:
                        result[index + 1] <- step
                    return result
                for index, step in gradient.enumerate() |weights|:
                    weights[index] <- weights[index] + rate * step
                    raise PlanningError.InvalidCost if not Stochastic::finite(weights[index])

        # Group chronological observations by remaining horizon in linear
        # time. The end offsets may repeat when an input path has no moves.
        def paths(actions: i64, ends: view[i64], targets: view[i64], chances: view[f64], features: view[f64], choices: view[i64], boundaries: view[i64], initial: view[f64], spread: f64, rate: f64, rounds: i64) -> darray[f64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if boundaries.len == 0 or boundaries[boundaries.len - 1] != choices.len.i64()
            limits: mutable darray[i64] =
                counts: mutable darray[i64] =
                    horizon: i64 =
                        for stop in boundaries |start: mutable i64 = 0, longest: mutable i64 = 0| -> longest:
                            raise PlanningError.InvalidGraph if stop < start or stop > choices.len.i64()
                            longest <- max(longest, stop - start)
                            start <- stop
                    for stop in boundaries |start: mutable i64 = 0, sizes: mutable darray[i64] = [0 for _ in 0..<horizon]| -> sizes:
                        for level in 0..<(stop - start) |sizes|:
                            sizes[level] += 1
                        start <- stop
                StableBuckets::starts(counts)
            observations: darray[i64] = |limits|
                for stop in boundaries |limits, records: mutable darray[i64] = [0 for _ in choices], start: mutable i64 = 0| -> records:
                    for index in start..<stop |limits, records|:
                        level: i64 = stop - index - 1
                        records[limits[level]] <- choices[index]
                        limits[level] += 1
                    start <- stop
            solve(actions, ends, targets, chances, features, observations[0:observations.count], limits[0:limits.count], -1, initial, spread, rate, rounds)

    private:
        effect Evidence:
            def horizon(event: i64) -> i64
            def choice(event: i64) -> i64 error[PlanningError]

        handler static Packed(requests: view[i64]) for Evidence:
            def horizon(event: i64) -> i64:
                requests[2 * event + 1]

            def choice(event: i64) -> i64 error[PlanningError]:
                requests[2 * event]

        handler static Labeled(events: view[i64], states: dict[i64, i64], moves: dict[i64, i64], width: i64) for Evidence:
            def horizon(event: i64) -> i64:
                events[3 * event + 2]

            def choice(event: i64) -> i64 error[PlanningError]:
                state: i64 = get states[events[3 * event]] else raise PlanningError.InvalidGraph
                column: i64 = get moves[events[3 * event + 1]] else raise PlanningError.InvalidGraph
                state * width + column

        def label_index(labels: view[i64]) -> dict[i64, i64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            for position, label in labels.enumerate() |index: mutable dict[i64, i64] = {}| -> index:
                raise PlanningError.InvalidGraph if index.contains(label)
                index <- index.put(label, position.i64())

        handler static ActionColumns(events: view[i64], moves: dict[i64, i64]) for Evidence:
            def horizon(event: i64) -> i64:
                events[3 * event + 2]

            def choice(event: i64) -> i64 error[PlanningError]:
                get moves[events[3 * event + 1]] else raise PlanningError.InvalidGraph

        # Group by horizon once. The filter restores the original chronology
        # when applying the log likelihoods to avoid reordering evidence.
        def group_evidence(count: i64, priors: view[f64], sureness: f64) -> (grouped: darray[i64], indices: darray[i64], limits: darray[i64]) error[PlanningError] can[Evidence, Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidCost if priors.len == 0 or not Stochastic::finite(sureness) or sureness < 0.0 or (any prior in priors where not Stochastic::finite(prior) or prior < 0.0) or not (any prior in priors where prior > 0.0)
            raise PlanningError.ResourceLimit if count >= 9223372036854775807 / 16 / priors.len.i64()
            grouped, indices, limits =
                offsets: mutable darray[i64] =
                    sizes: mutable darray[i64] =
                        horizon: i64 =
                            for event in 0..<count |longest: mutable i64 = 0| -> longest:
                                left: i64 = Evidence.horizon(event)
                                raise PlanningError.InvalidGraph if left < 1
                                raise PlanningError.ResourceLimit if left > 576460752303423487
                                longest <- max(longest, left)
                        for event in 0..<count |sizes: mutable darray[i64] = [0 for _ in 0..<horizon]| -> sizes:
                            sizes[Evidence.horizon(event) - 1] += 1
                    StableBuckets::starts(sizes)
                for event in 0..<count |grouped: mutable darray[i64] = [0 for _ in 0..<count], indices: mutable darray[i64] = [0 for _ in 0..<count], offsets| -> (grouped, indices, offsets):
                    depth: i64 = Evidence.horizon(event) - 1
                    indices[offsets[depth]] <- |grouped|
                        grouped[offsets[depth]] <- try Evidence.choice(event)
                        event
                    offsets[depth] += 1
            (grouped, indices, limits)

        # Query pairs name a state and a horizon. Reuse evidence scheduling
        # with the first row of the state's action block as its representative.
        handler static Questions(queries: view[i64], actions: i64, rows: i64) for Evidence:
            def horizon(event: i64) -> i64:
                queries[2 * event + 1]

            def choice(event: i64) -> i64 error[PlanningError]:
                state = queries[2 * event]
                raise PlanningError.InvalidGraph if actions <= 0 or state < 0 or state >= rows / actions
                state * actions

        def questions(queries: view[i64], actions: i64, rows: i64, weights: view[f64], sureness: f64) -> (grouped: darray[i64], indices: darray[i64], limits: darray[i64]) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            can Evidence as EvidenceInput:
                can Evidence with Questions(queries, actions, rows):
                    return try group_evidence(queries.len.i64() / 2, weights, sureness)

    public:
        # Mix the action policies for a fixed belief without conditioning on
        # the queries. Commit only after every reachable layer has succeeded.
        def expected_moves(actions: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], queries: view[i64], priors: view[f64], weights: view[f64], sureness: f64, along: bool, probabilities: mutable view[f64]) -> void error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if:
                actions <= 0 or queries.len % 2 != 0
                priors.len != weights.len
            # The installer never evaluates goals with zero prior.
            for goal, prior in priors.enumerate():
                raise PlanningError.InvalidCost if not Stochastic::finite(prior) or prior < 0.0 or (prior == 0.0 and weights[goal] != 0.0)
            raise PlanningError.InvalidWorkspace if probabilities.len % actions.usize() != 0 or probabilities.len / actions.usize() != queries.len / 2
            mixed: darray[f64] =
                grouped, indices, limits = try questions(queries, actions, ends.len.i64(), weights, sureness)
                states = try validate(actions, ends, targets, chances, values, grouped[:], limits[:], -1, weights)
                order, starts = try schedule(actions, ends, targets, grouped[:], limits[:], -1)
                largest = for weight in weights |best: f64 = 0.0| -> best:
                    best <- weight if weight > best
                scale = for weight in weights |sum: f64 = 0.0| -> sum:
                    sum += weight / largest
                for goal, weight in weights.enumerate() |policy: mutable darray[f64] = [0.0 for _ in 0..<actions], mixed: mutable darray[f64] = [0.0 for _ in probabilities], history: mutable darray[f64] = [0.0 for _ in 0..<(2 * states)], scores: mutable darray[f64] = [0.0 for _ in ends], rewards: mutable darray[f64] = [0.0 for _ in 0..<states]| -> mixed:
                    if weight > 0.0:
                        share = weight / largest / scale
                        for state in 0..<states |rewards|:
                            rewards[state] <- values[state.usize() * weights.len + goal]
                        for depth, stop in limits.enumerate() |history, scores, mixed, policy, first: mutable i64 = 0|:
                            _ = |history, scores, mixed, policy|
                                offset: i64 = (1 - depth % 2) * states
                                try hard_layer(actions, ends, targets, chances, rewards[:], order[starts[depth + 1]:starts[depth]], history[:], offset, scores[:], along or depth == 0, depth == 0)
                                for entry in first..<stop |mixed, policy|:
                                    mass: f64 = |policy|
                                        base = grouped[entry]
                                        best = history[offset + base / actions]
                                        for action in 0..<actions |policy, total: f64 = 0.0| -> total:
                                            policy[action] <- exp(centered(scores[base + action], best, sureness))
                                            total += policy[action]
                                    for action, chance in policy.enumerate() |mixed|:
                                        mixed[indices[entry] * actions + action.i64()] += share * (chance / mass)
                            first <- stop
            for index, probability in mixed.enumerate() |probabilities|:
                probabilities[index] <- probability

    private:
        def group_labeled(events: view[i64], state_ids: dict[i64, i64], move_ids: dict[i64, i64], width: i64, priors: view[f64], sureness: f64) -> (grouped: darray[i64], indices: darray[i64], limits: darray[i64]) error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            can Evidence as EvidenceInput:
                can Evidence with Labeled(events, state_ids, move_ids, width):
                    return try group_evidence(events.len.i64() / 3, priors, sureness)

        def read_evidence(actions: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], count: i64, priors: view[f64], sureness: f64, along: bool) -> darray[f64] error[PlanningError] can[Evidence, Memory.Allocate, Abort.Panic]:
            grouped, indices, limits = try group_evidence(count, priors, sureness)
            try filter_goals(actions, ends, targets, chances, values, grouped[0:grouped.count], indices[0:indices.count], limits[0:limits.count], priors, sureness, along)

        def filter_goals(actions: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], grouped: view[i64], indices: view[i64], limits: view[i64], priors: view[f64], sureness: f64, along: bool) -> darray[f64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            # Keep chronological likelihoods only for goals with positive mass.
            supported: darray[i64] = [goal.i64() for goal, prior in priors.enumerate() if prior > 0.0]
            posterior: mutable darray[f64] =
                goals: i64 = supported.count.i64()
                count: i64 = grouped.len.i64()
                likelihoods: darray[f64] =
                    states: i64 = try validate(actions, ends, targets, chances, values, grouped, limits, -1, priors)
                    order, starts = try schedule(actions, ends, targets, grouped, limits, -1)
                    for column, goal in supported.enumerate() |likelihoods: mutable darray[f64] = [0.0 for _ in 0..<(goals * count)], history: mutable darray[f64] = [0.0 for _ in 0..<(2 * states)], scores: mutable darray[f64] = [0.0 for _ in ends], rewards: mutable darray[f64] = [0.0 for _ in 0..<states]| -> likelihoods:
                        for state in 0..<states |rewards|:
                            rewards[state] <- values[state * priors.len.i64() + goal]
                        for depth, stop in limits.enumerate() |history, scores, likelihoods, first: mutable i64 = 0|:
                            likelihoods <- |history, scores|
                                layer_base: i64 = |history, scores|
                                    offset: i64 = (1 - depth % 2) * states
                                    try hard_layer(actions, ends, targets, chances, rewards[0:rewards.count], order[starts[depth + 1]:starts[depth]], history[0:history.count], offset, scores[0:scores.count], along or depth == 0, depth == 0)
                                    offset
                                # Once this layer is complete the preceding row is free.
                                # Reuse it for normalizers when there are enough observations
                                # to pay for evaluating every reachable state.
                                spare: i64 = states - layer_base
                                reuse: bool = stop - first > starts[depth] - starts[depth + 1]
                                if reuse:
                                    for state in order[starts[depth + 1]:starts[depth]] |history|:
                                        history[spare + state] <-
                                            base: i64 = state * actions
                                            log_normalizer(scores[base:base + actions], history[layer_base + state], sureness)
                                for entry in first..<stop |likelihoods| -> likelihoods:
                                    row: i64 = grouped[entry]
                                    state: i64 = row / actions
                                    normalizer: f64 =
                                        if reuse:
                                            history[spare + state]
                                        else:
                                            base: i64 = state * actions
                                            log_normalizer(scores[base:base + actions], history[layer_base + state], sureness)
                                    likelihoods[indices[entry] * goals + column.i64()] <- centered(scores[row], history[layer_base + state], sureness) - normalizer
                            first <- stop
                impossible: f64 = log(0.0)
                weights: mutable darray[f64] = [log(priors[goal]) for goal in supported]
                # Apply each shift before the next addition. The final
                # softmax centers the last event (or the unobserved prior).
                for event in 0..<count |weights, shift: mutable f64 = 0.0| -> weights:
                    best: f64 = |weights|
                        for goal in 0..<goals |weights, best: mutable f64 = impossible| -> best:
                            weights[goal] <- (weights[goal] - shift) + likelihoods[event * goals + goal]
                            best <- weights[goal] if weights[goal] > best
                    raise PlanningError.InvalidCost if not Stochastic::finite(best)
                    shift <- best
            scale: f64 = |posterior|
                best: f64 =
                    for weight in posterior |best: mutable f64 = log(0.0)| -> best:
                        best <- weight if weight > best
                for goal in 0..<posterior.count.i64() |posterior, sum: mutable f64 = 0.0| -> sum:
                    posterior[goal] <- exp(posterior[goal] - best)
                    sum += posterior[goal]
            for column, goal in supported.enumerate() |result: mutable darray[f64] = [0.0 for _ in priors]| -> result:
                result[goal] <- posterior[column] / scale

    public:
        permission EvidenceInput:
            includes Evidence

        # Each request is (state * actions + move, positive horizon).
        def infer_goals(actions: i64, ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], requests: view[i64], priors: view[f64], sureness: f64, along: bool) -> darray[f64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if requests.len % 2 != 0
            can Evidence as EvidenceInput:
                can Evidence with Packed(requests):
                    return try read_evidence(actions, ends, targets, chances, values, requests.len.i64() / 2, priors, sureness, along)

        # Chronological triples of state label, move label and positive horizon.
        # Label order defines the rows and columns of the transition table.
        def infer_labeled_goals(states: view[i64], moves: view[i64], ends: view[i64], targets: view[i64], chances: view[f64], values: view[f64], events: view[i64], priors: view[f64], sureness: f64, along: bool) -> darray[f64] error[PlanningError] can[Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if events.len % 3 != 0 or moves.len == 0 or ends.len % moves.len != 0 or states.len != ends.len / moves.len
            grouped, indices, limits =
                state_ids: dict[i64, i64] = try label_index(states)
                move_ids: dict[i64, i64] = try label_index(moves)
                try group_labeled(events, state_ids, move_ids, moves.len.i64(), priors, sureness)
            try filter_goals(moves.len.i64(), ends, targets, chances, values, grouped[0:grouped.count], indices[0:indices.count], limits[0:limits.count], priors, sureness, along)

        # The caller supplies a finite stationary model. State and action
        # arguments are labels, goal and outcome positions are zero-based.
        effect GoalModel:
            def outcomes(state: i64, action: i64) -> usize error[PlanningError]
            def outcome(state: i64, action: i64, index: usize) -> (target: i64, chance: f64) error[PlanningError]
            def value(state: i64, goal: usize) -> f64 error[PlanningError]

        def infer_model(states: view[i64], moves: view[i64], events: view[i64], priors: view[f64], sureness: f64, along: bool) -> darray[f64] error[PlanningError] can[GoalModel, Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if states.len == 0 or moves.len == 0 or events.len % 3 != 0
            raise PlanningError.InvalidCost if priors.len == 0
            raise PlanningError.ResourceLimit if max(moves.len, priors.len) >= 576460752303423487 / states.len
            grouped, indices, limits, ends, targets, chances =
                state_ids: dict[i64, i64] = try label_index(states)
                grouped, indices, limits =
                    move_ids: dict[i64, i64] = try label_index(moves)
                    try group_labeled(events, state_ids, move_ids, moves.len.i64(), priors, sureness)
                for state in states |ends: mutable darray[i64] = [], targets: mutable darray[i64] = [], chances: mutable darray[f64] = []| -> (grouped, indices, limits, ends, targets, chances):
                    for action in moves |ends, targets, chances|:
                        _ = |targets, chances|
                            count: usize = try GoalModel.outcomes(state, action)
                            raise PlanningError.ResourceLimit if count > 576460752303423487 - targets.count
                            for index in 0..<count |targets, chances|:
                                label, chance = try GoalModel.outcome(state, action, index)
                                targets <-
                                    target: i64 = get state_ids[label] else raise PlanningError.InvalidGraph
                                    targets.push(target)
                                chances <- chances.push(chance)
                        ends <- ends.push(targets.count.i64())
            values: darray[f64] =
                for state in states |values: mutable darray[f64] = []| -> values:
                    for goal in 0..<priors.len |values|:
                        values <- values.push(try GoalModel.value(state, goal))
            try filter_goals(moves.len.i64(), ends[0:ends.count], targets[0:targets.count], chances[0:chances.count], values[0:values.count], grouped[0:grouped.count], indices[0:indices.count], limits[0:limits.count], priors, sureness, along)

    private:
        struct Frontier[@owner]:
            ids: mutable dict[i64, i64]
            labels: mutable darray[i64]
            reached: mutable darray[bool]

        # Every growing field belongs to the same discovery arena.
        def register[@owner](frontier: mutable Frontier& @owner, label: i64, successor: bool, capacity: usize) -> i64 error[PlanningError] can[Abort.Panic, Memory.Allocate]:
            existing: i64 = get frontier.ids[label] else -1
            if existing >= 0:
                if successor:
                    frontier.reached[existing] <- true
                existing
            else:
                raise PlanningError.ResourceLimit if frontier.labels.count >= capacity
                index: i64 = frontier.labels.count.i64()
                frontier.ids <- frontier.ids.put(label, index)
                frontier.labels <- frontier.labels.push(label)
                frontier.reached <- frontier.reached.push(successor)
                index

        def discover(moves: view[i64], events: view[i64], priors: view[f64], sureness: f64, along: bool, grouped: mutable view[i64], indices: view[i64], limits: view[i64]) -> darray[f64] error[PlanningError] can[GoalModel, Memory.Allocate, Abort.Panic]:
            frontier, partial, targets, chances =
                capacity: usize = 576460752303423487 / max(moves.len, priors.len)
                # New observation roots enter after the preceding layer's successors.
                # Freeze each frontier before expanding it, leaving terminal rows empty.
                for offset in 0..<limits.len |first: mutable usize = 0, frontier: mutable Frontier = Frontier{ids: {}, labels: [], reached: []}, ends: mutable darray[i64] = [], targets: mutable darray[i64] = [], chances: mutable darray[f64] = [], grouped| -> (frontier, ends, targets, chances):
                    _ = |frontier, grouped|
                        depth: usize = limits.len - 1 - offset
                        for slot in (0 if depth == 0 else limits[depth - 1])..<limits[depth] |frontier, grouped|:
                            grouped[slot] <- |frontier|
                                row: i64 = try register(&frontier, events[3 * indices[slot]], false, capacity)
                                row * moves.len.i64() + grouped[slot]
                    first <- |frontier, ends, targets, chances|
                        stop: usize = frontier.labels.count
                        for row in first..<stop |frontier, ends, targets, chances|:
                            state: i64 = frontier.labels[row]
                            for action in moves |frontier, ends, targets, chances|:
                                _ = |frontier, targets, chances|
                                    count: usize = try GoalModel.outcomes(state, action)
                                    raise PlanningError.ResourceLimit if count > 576460752303423487 - targets.count
                                    for index in 0..<count |frontier, targets, chances|:
                                        label, chance = try GoalModel.outcome(state, action, index)
                                        targets <- |frontier|
                                            target: i64 = try register(&frontier, label, true, capacity)
                                            targets.push(target)
                                        chances <- chances.push(chance)
                                ends <- ends.push(targets.count.i64())
                        stop
            rows: darray[i64] =
                for index in partial.count..<(max(1, frontier.labels.count) * moves.len) |ends: mutable darray[i64] = partial| -> ends:
                    ends <- ends.push(targets.count.i64())
            values: darray[f64] =
                for row in 0..<max(1, frontier.labels.count) |values: mutable darray[f64] = []| -> values:
                    for goal, prior in priors.enumerate() |values|:
                        values <- values.push((try GoalModel.value(frontier.labels[row], goal)) if prior > 0.0 and row < frontier.labels.count and frontier.reached[row] else 0.0)
            try filter_goals(moves.len.i64(), rows[0:rows.count], targets[0:targets.count], chances[0:chances.count], values[0:values.count], grouped, indices, limits, priors, sureness, along)

    public:
        def infer_reachable(moves: view[i64], events: view[i64], priors: view[f64], sureness: f64, along: bool) -> darray[f64] error[PlanningError] can[GoalModel, Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidGraph if moves.len == 0 or events.len % 3 != 0
            # Resolve every action before expanding any state. Discovery fills
            # in the row offsets in the same buffer as the validated columns.
            move_ids: dict[i64, i64] = try label_index(moves)
            can Evidence as EvidenceInput:
                can Evidence with ActionColumns(events, move_ids):
                    columns, indices, limits = try group_evidence(events.len.i64() / 3, priors, sureness)
                    grouped: mutable darray[i64] = columns
                    return try discover(moves, events, priors, sureness, along, grouped[0:grouped.count], indices[0:indices.count], limits[0:limits.count])

        enum GoalStates:
            Finite(labels: view[i64])
            Reachable

        # Publish only after the handler and filter have both succeeded.
        def infer_model_into(states: GoalStates, moves: view[i64], events: view[i64], priors: view[f64], sureness: f64, along: bool, weights: mutable view[f64]) -> void error[PlanningError] can[GoalModel, Memory.Allocate, Abort.Panic]:
            raise PlanningError.InvalidWorkspace if weights.len != priors.len
            posterior: darray[f64] =
                match states:
                    GoalStates.Finite(labels):
                        try infer_model(labels, moves, events, priors, sureness, along)
                    GoalStates.Reachable:
                        try infer_reachable(moves, events, priors, sureness, along)
            for index, weight in posterior.enumerate() |weights|:
                weights[index] <- weight
