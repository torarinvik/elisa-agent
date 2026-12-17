include "objectives/grouping.elisa"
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

# The decisions of one call, taken in order.
struct SampledBatch:
    decisions: i64
    accepted: i64
    # The cases drawn and the expert and judge calls made, over all of them.
    cases: i64
    calls: i64

# Each route's pool of retained cases in draw order, route after route, ending where `ends` says.
struct Pools:
    cases: view[i64]
    ends: view[i64]

effect CaseSource:
    def at(cases: view[i64], index: usize) -> i64

handler static ExplicitCases() for CaseSource:
    def at(cases: view[i64], index: usize) -> i64:
        cases[index]

handler static RecentCases(start: usize) for CaseSource:
    def at(cases: view[i64], index: usize) -> i64:
        (start + index).i64()

extend Native:
    private:
        # The largest finite binary64, the direction of upward steps from finite values.
        const LargestFinite: f64 = 1.7976931348623157e308

        # The largest decision index whose budget share has a divisor below 2^63.
        const LastDecision: i64 = 3037000497

        # A decision's index, cases, acceptance and calls.
        const VerdictColumns: usize = 4

        # A route's drawn cases answered by its candidate: the losses, the calls and any failure.
        struct Draw:
            losses: i64
            calls: i64
            failure: Failure

        # One decision taken with the libraries opened so far.
        struct Decided:
            libraries: Libraries
            verdict: Sampled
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

        # The cases decision `index` draws from each of `affected` routes.
        def case_count(sampling: Sampling, index: i64, affected: i64) -> i64 error[EpisodeError] can[Abort.Panic]:
            try required_cases(sampling.tolerance, try share(try decision_level(sampling.risk, index), affected))

        # The cases decision `index` draws from each of `affected` routes, or -1 past the resource limits.
        def drawn_count(sampling: Sampling, index: i64, affected: i64) -> i64 can[Abort.Panic]:
            catch case_count(sampling, index, affected):
                result:
                    result
                error failure:
                    -1

        def pool_start(pools: Pools, route: usize) -> usize can[Abort.Panic]:
            (pools.ends[route - 1] if route > 0 else 0).usize()

        def unused(pools: Pools, positions: view[i64], route: usize) -> i64 can[Abort.Panic]:
            pools.ends[route] - pool_start(pools, route).i64() - positions[route]

        # Whether piece `index` of a packed span is nonempty and inside it.
        def packed_at(ends: view[i64], index: i64, length: usize) -> bool can[Abort.Panic]:
            start: i64 = ends[index - 1] if index > 0 else 0
            start >= 0 and ends[index] > start and ends[index].usize() <= length

        def check_sampling(libraries: usize, routes: view[i64], candidates: view[i64], retained: RetainedCases, pools: Pools, sampling: Sampling, positions: view[i64], losses: usize, outcomes: usize, verdicts: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if sampling.capacity <= 0 or not (sampling.confidence >= 0.0 and sampling.confidence <= 1.0)
            raise EpisodeError.InvalidContract if not (sampling.tolerance > 0.0 and sampling.tolerance < 1.0 and sampling.risk > 0.0 and sampling.risk < 1.0)
            count: usize = pools.ends.len
            raise EpisodeError.InvalidContract if routes.len != ReplayColumns * count or count == 0 or candidates.len % count != 0 or losses != candidates.len or verdicts != VerdictColumns * (candidates.len / count)
            for route in 0..<count:
                raise EpisodeError.InvalidContract if routes[ReplayColumns * route + 1] != -1 and not is_library(routes[ReplayColumns * route + 1], libraries)
            for candidate in candidates:
                raise EpisodeError.InvalidContract if candidate != -1 and not is_library(candidate, libraries)
            raise EpisodeError.InvalidObservation if retained.label_ends.len != retained.input_ends.len or retained.baseline.len != retained.input_ends.len or outcomes != retained.input_ends.len
            raise EpisodeError.InvalidObservation if positions.len != count + 1 or positions[count] < 0
            for route in 0..<count |start: mutable i64 = 0|:
                raise EpisodeError.InvalidObservation if pools.ends[route] < start or pools.ends[route].usize() > pools.cases.len or positions[route] < 0 or positions[route] > pools.ends[route] - start
                start <- pools.ends[route]
            raise EpisodeError.InvalidObservation if pools.ends[count - 1] != pools.cases.len.i64()

        # Whether every case a decision draws names a retained case with an input, a label and a baseline bit.
        def drawable(candidates: view[i64], pools: Pools, positions: view[i64], cases: i64, retained: RetainedCases) -> bool can[Abort.Panic]:
            for route in 0..<candidates.len |valid: mutable bool = true| -> valid:
                continue if candidates[route] < 0
                first: usize = pool_start(pools, route) + positions[route].usize()
                for case in pools.cases[first:first + cases.usize()] |valid|:
                    valid <- valid and case >= 0 and case.usize() < retained.input_ends.len and packed_at(retained.input_ends, case, retained.inputs.len) and packed_at(retained.label_ends, case, retained.labels.len) and retained.baseline[case] <= 1

        # The drawn cases of one route answered by its candidate, each outcome written.
        def drawn_route(libraries: Libraries&, candidate: i64, judge_index: i64, drawn: view[i64], retained: RetainedCases, answer: mutable view[u8], confidence: f64, outcomes: mutable view[u8]) -> Draw can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            judge: Loaded? = judge_at(libraries, judge_index)
            if libraries.steps[candidate] is proposed:
                if judge_index >= 0 and judge == null:
                    Draw{losses: 0, calls: 0, failure: Failure.Unavailable}
                else:
                    losses, calls, failure =
                        for case in drawn |outcomes, answer, losses: mutable i64 = 0, calls: mutable i64 = 0, failure: mutable Failure = Failure.None| -> (losses, calls, failure):
                            judgement: Judged =
                                input_start: usize = retained.input_ends[case - 1].usize() if case > 0 else 0
                                label_start: usize = retained.label_ends[case - 1].usize() if case > 0 else 0
                                answered(proposed, judge, retained.inputs[input_start:retained.input_ends[case].usize()], retained.labels[label_start:retained.label_ends[case].usize()], answer, confidence)
                            if judgement.verdict < 0:
                                failure <- Failure.InvalidResponse
                                break
                            outcomes[case] <- judgement.verdict.u8()
                            losses, calls <- (losses + (1 if retained.baseline[case] == 1 and judgement.verdict == 0 else 0), calls + judgement.calls)
                    Draw{losses: losses, calls: calls, failure: failure}
            else:
                Draw{losses: 0, calls: 0, failure: Failure.Unavailable}

        def refused(libraries: Libraries, cases: i64, failure: Failure) -> Decided:
            Decided{libraries: libraries, verdict: Sampled{index: -1, cases: cases, accepted: false, calls: 0}, failure: failure}

        # Draw a decision's cases, consume them, count the decision, then answer them route by route.
        def drawn_decision(libraries: mutable Libraries, routes: view[i64], candidates: view[i64], retained: RetainedCases, pools: Pools, cases: i64, sampling: Sampling, positions: mutable view[i64], losses: mutable view[i64], outcomes: mutable view[u8], answer: mutable view[u8]) -> Decided can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            index: i64 = positions[candidates.len]
            first: darray[i64] = [positions[route] for route in 0..<candidates.len]
            for route in 0..<candidates.len |positions|:
                positions[route] <- positions[route] + (cases if candidates[route] >= 0 else 0)
            positions[candidates.len] <- index + 1
            for route in 0..<candidates.len |libraries, answer, outcomes, losses, calls: mutable i64 = 0, failure: mutable Failure = Failure.None| -> Decided{libraries: libraries, verdict: Sampled{index: index, cases: cases, accepted: failure == Failure.None and not (any loss in losses where loss > 0), calls: calls}, failure: failure}:
                break if failure != Failure.None
                continue if candidates[route] < 0
                can Global{Read,Write}:
                    libraries <- with_judge(with_step(libraries, candidates[route]), routes[ReplayColumns * route + 1])
                draw: Draw =
                    start: usize = pool_start(pools, route) + first[route].usize()
                    drawn_route(libraries, candidates[route], routes[ReplayColumns * route + 1], pools.cases[start:start + cases.usize()], retained, answer, sampling.confidence, outcomes)
                losses[route] <- draw.losses
                calls, failure <- (calls + draw.calls, draw.failure)

        # One decision: refused when a changed route's pool is short or a drawn case is malformed, else drawn.
        def decision(libraries: mutable Libraries, routes: view[i64], candidates: view[i64], retained: RetainedCases, pools: Pools, sampling: Sampling, positions: mutable view[i64], losses: mutable view[i64], outcomes: mutable view[u8], answer: mutable view[u8]) -> Decided can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            # No route changed means nothing to draw: at least one case is needed otherwise.
            cases: i64 =
                affected: i64 = for candidate in candidates |count: mutable i64 = 0| -> count:
                    count <- count + (1 if candidate >= 0 else 0)
                drawn_count(sampling, positions[candidates.len], affected) if affected > 0 else 0
            for route in 0..<candidates.len |losses|:
                losses[route] <- -1 if cases > 0 and candidates[route] >= 0 and unused(pools, positions, route) < cases else 0
            if cases < 0:
                refused(libraries, 0, Failure.ResourceLimit)
            elif cases == 0 or (any loss in losses where loss < 0):
                Decided{libraries: libraries, verdict: Sampled{index: -1, cases: cases, accepted: cases == 0, calls: 0}, failure: Failure.None}
            elif not drawable(candidates, pools, positions, cases, retained):
                refused(libraries, cases, Failure.InvalidObservation)
            else:
                drawn_decision(libraries, routes, candidates, retained, pools, cases, sampling, positions, losses, outcomes, answer) can Global{Read,Write}

        def tallied(batch: SampledBatch, verdict: Sampled) -> SampledBatch:
            SampledBatch{decisions: batch.decisions + 1, accepted: batch.accepted + (1 if verdict.accepted else 0), cases: batch.cases + (verdict.cases if verdict.index >= 0 else 0), calls: batch.calls + verdict.calls}

        def recorded(verdicts: mutable view[i64], decision: usize, verdict: Sampled) -> void can[Abort.Panic]:
            row: i64[4] = [verdict.index, verdict.cases, 1 if verdict.accepted else 0, verdict.calls]
            for column in 0..<VerdictColumns |verdicts|:
                verdicts[VerdictColumns * decision + column] <- row[column]

        # One bit per retained case, kept after drawing. Validate every owner
        # before changing either buffer. Compact unseen cases in input order.
        def admit_from(route: i64, owners: view[i64], membership: mutable view[u8], cases: mutable view[i64]) -> usize error[EpisodeError] can[CaseSource, Abort.Panic]:
            raise EpisodeError.InvalidObservation if route < 0 or membership.len < (owners.len + 7) / 8
            for index in 0..<cases.len:
                case: i64 = CaseSource.at(cases, index)
                raise EpisodeError.InvalidObservation if case < 0 or case.usize() >= owners.len or owners[case.usize()] != route
            for index in 0..<cases.len |membership, cases, admitted: mutable usize = 0| -> admitted:
                admitted <- |membership, cases|
                    case: i64 = CaseSource.at(cases, index)
                    slot: usize = case.usize() / 8
                    bit: u8 = 1.u8() << (case.usize() % 8).u8()
                    if (membership[slot] & bit) == 0:
                        membership[slot] <- membership[slot] | bit
                        cases[admitted] <- case
                        admitted + 1
                    else:
                        admitted

        # Reject an invalid stream before marking membership. Only new cases
        # consume draws, so replaying an admission preserves the stream.
        def pool_from(route: i64, owners: view[i64], membership: mutable view[u8], cases: mutable view[i64], state: mutable view[u32]) -> usize error[EpisodeError] can[CaseSource, Abort.Panic]:
            raise EpisodeError.InvalidObservation if not Grouping::valid_shuffle(state)
            count: usize = try admit_from(route, owners, membership, cases)
            _ = Grouping::shuffle(state, cases[0:count])
            count

        effect Withdrawal:
            def keep(membership: mutable view[u8], slot: usize, bit: u8, present: u8) -> bool

        handler static Reusable() for Withdrawal:
            def keep(membership: mutable view[u8], slot: usize, bit: u8, present: u8) -> bool:
                # The pool was validated, so only a removed bit can change.
                membership[slot] <- membership[slot] ^ (bit ^ present)
                present != 0

        handler static Retired() for Withdrawal:
            def keep(membership: mutable view[u8], slot: usize, bit: u8, present: u8) -> bool:
                present != 0

        def already_absent(route: i64, owners: view[i64], pool: view[u8], case: i64) -> bool can[Abort.Panic]:
            case >= 0 and case.usize() < owners.len and owners[case.usize()] == route and (pool[case.usize() / 8] & (1.u8() << (case.usize() % 8).u8())) == 0

        # Preserve order and the untouched tail. For a removed case the
        # destination is its own slot, which has not been overwritten.
        def compact_pool(membership: mutable view[u8], cases: mutable view[i64], remaining: view[u8], first: usize, stop: usize, start: usize) -> usize can[Withdrawal, Abort.Panic]:
            for index in first..<stop |cases, membership, kept: mutable usize = start| -> kept:
                keep: bool = |membership|
                    slot, bit =
                        case: usize = cases[index].usize()
                        (case / 8, 1.u8() << (case % 8).u8())
                    Withdrawal.keep(membership, slot, bit, remaining[slot] & bit)
                cases[kept if keep else index] <- cases[index]
                kept += 1 if keep else 0

    public:
        # Withdraw from one route without recycling a draw. Positions ends
        # with the decision count, which withdrawal must never change.
        def withdraw_cases(route: i64, owners: view[i64], membership: mutable view[u8], cases: mutable view[i64], positions: mutable view[i64], removed: view[i64], retire: bool = false) -> usize error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidObservation if route < 0 or positions.len < 2 or route.usize() >= positions.len - 1
            raise EpisodeError.InvalidObservation if membership.len < (owners.len + 7) / 8
            drawn: i64 = positions[route]
            raise EpisodeError.InvalidObservation if drawn < 0 or drawn.usize() > cases.len
            # Validate uniqueness before compaction. A repeated drawn case
            # in the unused suffix would otherwise clear its retirement bit.
            remaining: mutable darray[u8] =
                for case in cases |mask: mutable darray[u8] = [0.u8() for _ in 0..<((owners.len + 7) / 8)]| -> mask:
                    raise EpisodeError.InvalidObservation if case < 0 or case.usize() >= owners.len or owners[case.usize()] != route
                    slot: usize = case.usize() / 8
                    bit: u8 = 1.u8() << (case.usize() % 8).u8()
                    # Every marked bit is a member. Their difference is the set still eligible.
                    raise EpisodeError.InvalidObservation if ((membership[slot] ^ mask[slot]) & bit) == 0
                    mask[slot] <- mask[slot] | bit
            return cases.len if removed.len == 0
            _ = |remaining, membership|
                # Short retries need no compaction. Stop probing at the first
                # live case, then validate the full request before publication.
                retry: bool = removed.len < cases.len and (all case in removed where already_absent(route, owners, remaining[:], case))
                if not retry:
                    for case in removed |remaining|:
                        raise EpisodeError.InvalidObservation if case < 0 or case.usize() >= owners.len or owners[case.usize()] != route
                        slot: usize = case.usize() / 8
                        bit: u8 = 1.u8() << (case.usize() % 8).u8()
                        remaining[slot] <- remaining[slot] & (255.u8() ^ bit)
                # Durable deletion retires even a case withdrawn earlier while
                # unused. Publish retirement only after all owners are checked.
                if retire:
                    for case in removed |membership|:
                        membership[case.usize() / 8] <- membership[case.usize() / 8] | (1.u8() << (case.usize() % 8).u8())
                return cases.len if retry
            # A whole-pool withdrawal needs no compaction. Repeated requests
            # can inflate the count, so confirm coverage in the validated mask.
            if removed.len >= cases.len and not (any byte in remaining where byte != 0):
                if not retire:
                    for case in cases[drawn.usize():] |membership|:
                        membership[case.usize() / 8] <- membership[case.usize() / 8] ^ (1.u8() << (case.usize() % 8).u8())
                positions[route] <- 0
                return 0
            can Withdrawal with Retired():
                positions[route] <- compact_pool(membership, cases, remaining[:], 0, drawn.usize(), 0).i64()
            kept: usize = positions[route].usize()
            if retire:
                can Withdrawal with Retired():
                    return compact_pool(membership, cases, remaining[:], drawn.usize(), cases.len, kept)
            can Withdrawal with Reusable():
                return compact_pool(membership, cases, remaining[:], drawn.usize(), cases.len, kept)

        def admit_cases(route: i64, owners: view[i64], membership: mutable view[u8], cases: mutable view[i64]) -> usize error[EpisodeError] can[Abort.Panic]:
            can CaseSource with ExplicitCases():
                return try admit_from(route, owners, membership, cases)

        def pool_cases(route: i64, owners: view[i64], membership: mutable view[u8], cases: mutable view[i64], state: mutable view[u32]) -> usize error[EpisodeError] can[Abort.Panic]:
            can CaseSource with ExplicitCases():
                return try pool_from(route, owners, membership, cases, state)

        # The output length selects the most recently retained cases.
        def pool_suffix(route: i64, owners: view[i64], membership: mutable view[u8], cases: mutable view[i64], state: mutable view[u32]) -> usize error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidObservation if cases.len > owners.len
            can CaseSource with RecentCases(owners.len - cases.len):
                return try pool_from(route, owners, membership, cases, state)

        # Decide proposals in order by sampled admission, the libraries opened once for all of them.
        # `candidates` holds a row for each decision, each route's candidate library or -1; `positions`
        # each route's next unused place in its pool, then the decisions made. Each decision writes a
        # row of `verdicts` (its index or -1, its cases, 1 if accepted, its calls) and a row of `losses`,
        # -1 where a changed route's pool is short (which refuses it and draws nothing), and each
        # drawn case its candidate's outcome. Cases are consumed, and a decision counted, before any is
        # answered, so a failure leaves earlier decisions and the failing one's draws in place.
        def sample(versions: Versions, routes: view[i64], candidates: view[i64], retained: RetainedCases, pools: Pools, sampling: Sampling, positions: mutable view[i64], losses: mutable view[i64], outcomes: mutable view[u8], verdicts: mutable view[i64]) -> SampledBatch error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            names: darray[cstr] = try version_names(versions)
            try check_sampling(names.count, routes, candidates, retained, pools, sampling, positions, losses.len, outcomes.len, verdicts.len)
            batch, failure, libraries =
                width: usize = pools.ends.len
                answer: mutable darray[u8] = [0 for _ in 0..<sampling.capacity]
                for decision in 0..<candidates.len / width |positions, losses, outcomes, verdicts, answer, libraries: mutable Libraries = unopened(names, versions), batch: mutable SampledBatch = SampledBatch{decisions: 0, accepted: 0, cases: 0, calls: 0}, failure: mutable Failure = Failure.None| -> (batch, failure, libraries):
                    break if failure != Failure.None
                    step: Decided = decision(libraries, routes, candidates[width * decision:width * (decision + 1)], retained, pools, sampling, positions, losses[width * decision:width * (decision + 1)], outcomes, answer[0:answer.count])
                    recorded(verdicts, decision, step.verdict)
                    libraries, batch, failure <- (step.libraries, tallied(batch, step.verdict), step.failure)
            closed: bool = settled() can Global{Read,Write}
            raise EpisodeError.Unavailable if failure == Failure.Unavailable
            raise EpisodeError.InvalidResponse if failure == Failure.InvalidResponse
            raise EpisodeError.InvalidObservation if failure == Failure.InvalidObservation
            raise EpisodeError.ResourceLimit if failure == Failure.ResourceLimit
            if closed:
                batch
            else:
                raise EpisodeError.ReleaseFailed
