include "std:elisacore_math.elisa"

# Sampled admission on fresh retained cases (§43.7, Theorem 43.1).
#
# Each decision draws `m` unused cases from the pool of every route a proposal
# changes, in pool order, and accepts only if the candidate loses none of them:
# no drawn case that the retained baseline got right may be answered wrongly.
# Decision `k` spends at most δ / ((k + 1)(k + 2)) of the risk budget δ, shared
# among its routes, every share rounded down, and `m` conservatively covers
# -log(level) / -log(1 - ε) (`NCA.zeroLoss_log_upper`). So `m` depends on the
# tolerance, the risk and the decision count, never on how many cases are
# retained, and a decision reads only the cases it draws. Drawn cases are
# consumed before they are answered, whatever the outcome, so no case informs
# two decisions (`NCA.allocate_fresh`). A route short of `m` unused cases
# refuses the decision, which then draws nothing and spends no budget.
struct Sampling:
    # The most bytes of one answer.
    capacity: i64
    # The least chance an answer needs to stand as its route's output.
    confidence: f64
    # The loss rate ε that an admitted candidate exceeds on a route only with chance `risk`.
    tolerance: f64
    # The chance δ that any decision ever admits a candidate whose loss rate exceeds ε.
    risk: f64

struct Sampled:
    # The decision's place in the risk budget, or -1 when it drew nothing.
    index: i64
    # The cases drawn from each route the proposal changes.
    cases: i64
    accepted: bool
    # The expert and judge calls made.
    calls: i64

extend Native:
    private:
        # The largest finite binary64, the direction of upward steps from finite values.
        const LargestFinite: f64 = 1.7976931348623157e308

        # The largest decision index whose budget share has a divisor below 2^63.
        const LastDecision: i64 = 3037000497

        # A route's drawn cases answered by its candidate: the losses, the calls and any failure.
        struct Draw:
            losses: i64
            calls: i64
            failure: Failure

        # The largest positive binary64 no greater than total / parts (`family_audit_alpha`).
        def share(total: f64, parts: i64) -> f64 error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.ResourceLimit if parts < 1 or parts > LargestExactCount
            level: f64 =
                divisor: f64 = parts.f64()
                rounded: f64 = total / divisor
                nextafter(rounded, 0.0) if fma(rounded, divisor, -total) > 0.0 else rounded
            raise EpisodeError.ResourceLimit if not (level > 0.0)
            level

        # Decision `index`'s budget: δ / ((index + 1)(index + 2)), rounded down (`decision_level`).
        def decision_level(risk: f64, index: i64) -> f64 error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.ResourceLimit if index < 0 or index > LastDecision
            try share(risk, (index + 1) * (index + 2))

        # The fewest cases, at least one, whose zero losses leave at most `level` chance of missing a
        # loss rate above `tolerance` (`required_cases`): the least m with m · rate ≥ need, exactly.
        def required_cases(tolerance: f64, level: f64) -> i64 error[EpisodeError] can[Abort.Panic]:
            need: f64 = nextafter(-log(level), LargestFinite)
            rate: f64 = fmax(tolerance, nextafter(-log1p(-tolerance), 0.0))
            lowered: f64 =
                estimate: f64 = ceil(need / rate)
                raise EpisodeError.ResourceLimit if not (estimate < LargestExactCount.f64())
                estimate - 1.0 if estimate > 1.0 and fma(estimate - 1.0, rate, -need) >= 0.0 else estimate
            fmax(lowered + 1.0 if fma(lowered, rate, -need) < 0.0 else lowered, 1.0).i64()

        def pool_start(pool_ends: view[i64], route: usize) -> usize can[Abort.Panic]:
            (pool_ends[route - 1] if route > 0 else 0).usize()

        def unused(pool_ends: view[i64], positions: view[i64], route: usize) -> i64 can[Abort.Panic]:
            pool_ends[route] - pool_start(pool_ends, route).i64() - positions[route]

        # Whether piece `index` of a packed span is nonempty and inside it.
        def packed_at(ends: view[i64], index: i64, length: usize) -> bool can[Abort.Panic]:
            start: i64 = ends[index - 1] if index > 0 else 0
            start >= 0 and ends[index] > start and ends[index].usize() <= length

        def check_sampling(libraries: usize, routes: view[i64], candidates: view[i64], cases: usize, label_ends: usize, baseline: usize, pools: view[i64], pool_ends: view[i64], sampling: Sampling, positions: view[i64], losses: usize, outcomes: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if sampling.capacity <= 0 or not (sampling.confidence >= 0.0 and sampling.confidence <= 1.0)
            raise EpisodeError.InvalidContract if not (sampling.tolerance > 0.0 and sampling.tolerance < 1.0 and sampling.risk > 0.0 and sampling.risk < 1.0)
            raise EpisodeError.InvalidContract if routes.len % ReplayColumns != 0 or candidates.len != routes.len / ReplayColumns or losses != candidates.len
            for route in 0..<candidates.len:
                raise EpisodeError.InvalidContract if routes[ReplayColumns * route + 1] != -1 and not is_library(routes[ReplayColumns * route + 1], libraries)
                raise EpisodeError.InvalidContract if candidates[route] != -1 and not is_library(candidates[route], libraries)
            raise EpisodeError.InvalidObservation if label_ends != cases or baseline != cases or outcomes != cases
            raise EpisodeError.InvalidObservation if pool_ends.len != candidates.len or positions.len != candidates.len + 1 or positions[candidates.len] < 0
            for route in 0..<candidates.len |start: mutable i64 = 0|:
                raise EpisodeError.InvalidObservation if pool_ends[route] < start or pool_ends[route].usize() > pools.len or positions[route] < 0 or positions[route] > pool_ends[route] - start
                start <- pool_ends[route]
            raise EpisodeError.InvalidObservation if (pool_ends[pool_ends.len - 1] if pool_ends.len > 0 else 0) != pools.len.i64()

        # Every case a decision draws names a retained case with an input, a label and a baseline bit.
        def check_drawn(candidates: view[i64], pools: view[i64], pool_ends: view[i64], positions: view[i64], cases: i64, inputs: usize, input_ends: view[i64], labels: usize, label_ends: view[i64], baseline: view[u8]) -> void error[EpisodeError] can[Abort.Panic]:
            for route in 0..<candidates.len:
                continue if candidates[route] < 0
                first: usize = pool_start(pool_ends, route) + positions[route].usize()
                for case in pools[first:first + cases.usize()]:
                    raise EpisodeError.InvalidObservation if case < 0 or case.usize() >= input_ends.len
                    raise EpisodeError.InvalidObservation if not packed_at(input_ends, case, inputs) or not packed_at(label_ends, case, labels) or baseline[case] > 1

        # The drawn cases of one route answered by its candidate, each outcome written.
        def drawn_route(libraries: Libraries&, candidate: i64, judge_index: i64, drawn: view[i64], inputs: view[u8], input_ends: view[i64], labels: view[u8], label_ends: view[i64], baseline: view[u8], answer: mutable view[u8], confidence: f64, outcomes: mutable view[u8]) -> Draw can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            judge: Loaded? = judge_at(libraries, judge_index)
            if libraries.steps[candidate] is proposed:
                if judge_index >= 0 and judge == null:
                    Draw{losses: 0, calls: 0, failure: Failure.Unavailable}
                else:
                    losses, calls, failure =
                        for case in drawn |outcomes, answer, losses: mutable i64 = 0, calls: mutable i64 = 0, failure: mutable Failure = Failure.None| -> (losses, calls, failure):
                            judgement: Judged =
                                input_start: usize = input_ends[case - 1].usize() if case > 0 else 0
                                label_start: usize = label_ends[case - 1].usize() if case > 0 else 0
                                answered(proposed, judge, inputs[input_start:input_ends[case].usize()], labels[label_start:label_ends[case].usize()], answer, confidence)
                            if judgement.verdict < 0:
                                failure <- Failure.InvalidResponse
                                break
                            outcomes[case] <- judgement.verdict.u8()
                            losses, calls <- (losses + (1 if baseline[case] == 1 and judgement.verdict == 0 else 0), calls + judgement.calls)
                    Draw{losses: losses, calls: calls, failure: failure}
            else:
                Draw{losses: 0, calls: 0, failure: Failure.Unavailable}

        def recorded(counted: mutable darray[i64], route: usize, losses: i64) -> darray[i64] can[Abort.Panic]:
            counted[route] <- losses
            counted

        # The losses of the drawn cases of every route with a candidate, and the calls made.
        def drawn_losses(names: darray[cstr], routes: view[i64], candidates: view[i64], inputs: view[u8], input_ends: view[i64], labels: view[u8], label_ends: view[i64], baseline: view[u8], pools: view[i64], pool_ends: view[i64], first: view[i64], cases: i64, sampling: Sampling, outcomes: mutable view[u8]) -> (losses: darray[i64], calls: i64) error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            libraries: mutable Libraries = Libraries{names: names, steps: [null for _ in names], judges: [null for _ in names]}
            counted, calls, failure =
                answer: mutable darray[u8] = [0 for _ in 0..<sampling.capacity]
                for route in 0..<candidates.len |libraries, answer, outcomes, counted: mutable darray[i64] = [0 for _ in candidates], calls: mutable i64 = 0, failure: mutable Failure = Failure.None| -> (counted, calls, failure):
                    break if failure != Failure.None
                    continue if candidates[route] < 0
                    libraries <- with_judge(with_step(libraries, candidates[route]), routes[ReplayColumns * route + 1])
                    draw: Draw =
                        start: usize = pool_start(pool_ends, route) + first[route].usize()
                        drawn_route(libraries, candidates[route], routes[ReplayColumns * route + 1], pools[start:start + cases.usize()], inputs, input_ends, labels, label_ends, baseline, answer[0:answer.count], sampling.confidence, outcomes)
                    counted, calls, failure <- (recorded(counted, route, draw.losses), calls + draw.calls, draw.failure)
            closed: bool = released(libraries)
            raise EpisodeError.Unavailable if failure == Failure.Unavailable
            raise EpisodeError.InvalidResponse if failure == Failure.InvalidResponse
            if closed:
                (counted, calls)
            else:
                raise EpisodeError.ReleaseFailed

    public:
        # Decide a proposal by sampled admission. `pools` holds each route's retained cases in draw
        # order, route after route, ending where `pool_ends` says; `positions` holds each route's
        # next unused place in its pool, then the decisions made. Every route with a candidate has
        # its losses written, -1 where its pool is short (which refuses the decision and draws
        # nothing), and each drawn case its candidate's outcome. Cases are consumed, and the
        # decision counted, before any is answered.
        def sample(paths: view[u8], library_ends: view[i64], routes: view[i64], candidates: view[i64], inputs: view[u8], input_ends: view[i64], labels: view[u8], label_ends: view[i64], baseline: view[u8], pools: view[i64], pool_ends: view[i64], sampling: Sampling, positions: mutable view[i64], losses: mutable view[i64], outcomes: mutable view[u8]) -> Sampled error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            names: darray[cstr] = try library_names(paths, library_ends)
            try check_sampling(names.count, routes, candidates, input_ends.len, label_ends.len, baseline.len, pools, pool_ends, sampling, positions, losses.len, outcomes.len)
            index: i64 = positions[candidates.len]
            # No route changed means nothing to draw: at least one case is needed otherwise.
            cases: i64 =
                affected: i64 = for candidate in candidates |count: mutable i64 = 0| -> count:
                    count <- count + (1 if candidate >= 0 else 0)
                try required_cases(sampling.tolerance, try share(try decision_level(sampling.risk, index), affected)) if affected > 0 else 0
            for route in 0..<candidates.len |losses|:
                losses[route] <- -1 if candidates[route] >= 0 and unused(pool_ends, positions, route) < cases else 0
            return Sampled{index: -1, cases: cases, accepted: not (any loss in losses where loss < 0), calls: 0} if cases == 0 or (any loss in losses where loss < 0)
            try check_drawn(candidates, pools, pool_ends, positions, cases, inputs.len, input_ends, labels.len, label_ends, baseline)
            first: darray[i64] = [positions[route] for route in 0..<candidates.len]
            for route in 0..<candidates.len |positions|:
                positions[route] <- positions[route] + (cases if candidates[route] >= 0 else 0)
            positions[candidates.len] <- index + 1
            counted, calls = try drawn_losses(names, routes, candidates, inputs, input_ends, labels, label_ends, baseline, pools, pool_ends, first[0:first.count], cases, sampling, outcomes)
            for route in 0..<candidates.len |losses|:
                losses[route] <- counted[route]
            Sampled{index: index, cases: cases, accepted: not (any loss in counted where loss > 0), calls: calls}
