# Replaying retained cases through native versions of routes (§43.4, §43.5).
#
# A route is one native expert, and a proposal gives some routes a candidate
# version. Each retained case of such a route is answered by both versions, asked
# with no previous output, and each answer is judged against the case's label: by
# the route's native judge where it names one, by equal bytes otherwise. No
# answer, or one whose chance is below the confidence asked for, is wrong. The
# proposal is accepted only if, on every route it changes, the candidate loses at
# most `max_losses` of the cases the retained baseline got right, and at most as
# many of those the current version gets right. Versions and judges must answer a
# case alike whenever asked: what is known of the current versions is kept between
# calls, and an accepted proposal may be installed, its candidates' answers
# becoming what is known.
struct Replaying:
    # The most bytes of one answer.
    capacity: i64
    # The least chance an answer needs to stand as its route's output.
    confidence: f64
    max_losses: i64
    # Whether an accepted proposal's candidates become the current versions.
    install: bool

struct Verdict:
    accepted: bool
    # The cases replayed, and the expert and judge calls made for them.
    cases: i64
    calls: i64

extend Native:
    private:
        # A route's current version and its judge, or -1 for equal bytes.
        const ReplayColumns: usize = 2
        # Losses and wins against the retained baseline, then against the current version.
        const TallyColumns: usize = 4

        # What is known of a current version on a retained case.
        const UnknownCase: u8 = 0
        const WrongCase: u8 = 1
        const RightCase: u8 = 2

        # The libraries a replay names, and those it opened as experts and as judges.
        struct Libraries:
            names: darray[cstr]
            steps: darray[Loaded?]
            judges: darray[Loaded?]

        # An answer judged: 1 right, 0 wrong, -1 an answer the contract does not allow.
        struct Judged:
            verdict: i64
            calls: i64

        # A case answered by a route's candidate and current versions, where their libraries opened.
        struct CaseReplay:
            candidate: Judged
            current: Judged
            available: bool

        def library_names(paths: view[u8], ends: view[i64]) -> darray[cstr] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for limit in ends |first: mutable i64 = 0, names: mutable darray[cstr] = []| -> names:
                raise EpisodeError.InvalidContract if limit <= first or limit.usize() > paths.len or paths[limit - 1] != 0 or paths[first] == 0
                names.push((&paths[first]).cast[cstr] can Unsafe.PointerCast)
                first <- limit

        def is_library(index: i64, count: usize) -> bool:
            index >= 0 and index.usize() < count

        def check_replay(libraries: usize, routes: view[i64], candidates: view[i64], owners: view[i64], inputs: view[u8], input_ends: view[i64], labels: view[u8], label_ends: view[i64], baseline: view[u8], replaying: Replaying, known: view[u8], outcomes: usize, tallies: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if replaying.capacity <= 0 or replaying.max_losses < 0 or not (replaying.confidence >= 0.0 and replaying.confidence <= 1.0)
            raise EpisodeError.InvalidContract if routes.len % ReplayColumns != 0 or candidates.len != routes.len / ReplayColumns or tallies != candidates.len * TallyColumns
            for route in 0..<candidates.len:
                raise EpisodeError.InvalidContract if not is_library(routes[ReplayColumns * route], libraries)
                raise EpisodeError.InvalidContract if routes[ReplayColumns * route + 1] != -1 and not is_library(routes[ReplayColumns * route + 1], libraries)
                raise EpisodeError.InvalidContract if candidates[route] != -1 and not is_library(candidates[route], libraries)
            try check_packed(inputs, input_ends)
            try check_packed(labels, label_ends)
            raise EpisodeError.InvalidObservation if label_ends.len != input_ends.len or owners.len != input_ends.len or baseline.len != input_ends.len or known.len != input_ends.len or outcomes != input_ends.len
            for owner in owners:
                raise EpisodeError.InvalidObservation if owner < 0 or owner.usize() >= candidates.len
            for bit in baseline:
                raise EpisodeError.InvalidObservation if bit > 1
            for state in known:
                raise EpisodeError.InvalidObservation if state > RightCase

        # The libraries with the expert of `index` opened, if it was not already.
        def with_step(libraries: mutable Libraries, index: i64) -> Libraries can[Memory.Allocate, Abort.Panic]:
            if libraries.steps[index] == null:
                libraries.steps[index] <- load(libraries.names[index])
            libraries

        # The libraries with the judge of `index` opened, if there is one and it was not already.
        def with_judge(libraries: mutable Libraries, index: i64) -> Libraries can[Memory.Allocate, Abort.Panic]:
            if index >= 0 and libraries.judges[index] == null:
                libraries.judges[index] <- load(libraries.names[index], "nca_judge_v1")
            libraries

        def closed_all(loaded: darray[Loaded?]&) -> bool can[Abort.Panic]:
            for entry in loaded |closed: mutable bool = true| -> closed:
                if entry is library:
                    closed <- false if close_library(library.handle) != 0

        def released(libraries: Libraries&) -> bool can[Abort.Panic]:
            steps_closed: bool = closed_all(libraries.steps)
            closed_all(libraries.judges) and steps_closed

        def judge_at(libraries: Libraries&, index: i64) -> Loaded? can[Abort.Panic]:
            return null if index < 0
            libraries.judges[index]

        def same_bytes(left: view[u8], right: view[u8]) -> bool can[Abort.Panic]:
            return false if left.len != right.len
            for index in 0..<left.len |same: mutable bool = true| -> same:
                same <- left[index] == right[index]
                break if not same

        def judged(judge: Loaded?, answer: view[u8], label: view[u8]) -> Judged can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires answer.len > 0 and label.len > 0
            if judge is judging:
                verdict: i64 = judging.step.call_as[fn(u8&, usize, u8&, usize) -> i64](&answer[0], answer.len, &label[0], label.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                Judged{verdict: verdict if verdict == 0 or verdict == 1 else -1, calls: 1}
            else:
                Judged{verdict: 1 if same_bytes(answer, label) else 0, calls: 0}

        # How a version answers a case: asked with no previous output, then judged.
        def answered(expert: Loaded, judge: Loaded?, input: view[u8], label: view[u8], answer: mutable view[u8], confidence: f64) -> Judged can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires input.len > 0 and answer.len > 0
            reply: Reply = invoke(expert, input[0:0], input, answer, 0, answer.len, 0, 0)
            if reply.length < 0:
                Judged{verdict: -1, calls: 1}
            elif reply.length == 0 or not (reply.confidence >= confidence):
                Judged{verdict: 0, calls: 1}
            else:
                judgement: Judged = judged(judge, answer[0:reply.length.usize()], label)
                Judged{verdict: judgement.verdict, calls: judgement.calls + 1}

        # The current version's answer, asked only where it is not yet known.
        def current_answer(installed: Loaded, judge: Loaded?, known: u8, input: view[u8], label: view[u8], answer: mutable view[u8], confidence: f64) -> Judged can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            if known == UnknownCase:
                answered(installed, judge, input, label, answer, confidence)
            else:
                Judged{verdict: 1 if known == RightCase else 0, calls: 0}

        def unavailable_case() -> CaseReplay:
            CaseReplay{candidate: Judged{verdict: 0, calls: 0}, current: Judged{verdict: 0, calls: 0}, available: false}

        def replay_case(libraries: Libraries&, route: view[i64], candidate: i64, known: u8, input: view[u8], label: view[u8], answer: mutable view[u8], confidence: f64) -> CaseReplay can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            judge: Loaded? = judge_at(libraries, route[1])
            if libraries.steps[candidate] is proposed:
                if libraries.steps[route[0]] is installed:
                    if route[1] >= 0 and judge == null:
                        unavailable_case()
                    else:
                        proposed_answer: Judged = answered(proposed, judge, input, label, answer, confidence)
                        CaseReplay{candidate: proposed_answer, current: current_answer(installed, judge, known, input, label, answer, confidence), available: true}
                else:
                    unavailable_case()
            else:
                unavailable_case()

        # The tallies with one case of `route` counted.
        def tallied(counted: mutable darray[i64], route: usize, baseline_right: bool, current_right: bool, candidate_right: bool) -> darray[i64] can[Abort.Panic]:
            changes: i64[4] = [1 if baseline_right and not candidate_right else 0, 1 if candidate_right and not baseline_right else 0, 1 if current_right and not candidate_right else 0, 1 if candidate_right and not current_right else 0]
            for column in 0..<TallyColumns |counted| -> counted:
                counted[TallyColumns * route + column] <- counted[TallyColumns * route + column] + changes[column]

        def within(counted: darray[i64]&, candidates: view[i64], max_losses: i64) -> bool can[Abort.Panic]:
            for route in 0..<candidates.len |within: mutable bool = true| -> within:
                within <- within and (candidates[route] < 0 or (counted[TallyColumns * route] <= max_losses and counted[TallyColumns * route + 2] <= max_losses))

        # Publish the tallies of a replay that succeeded and what became known of the current versions,
        # the candidates' answers where an accepted proposal is installed, and give its verdict.
        def published(verdict: Verdict, install: bool, learned: darray[u8]&, counted: darray[i64]&, candidates: view[i64], owners: view[i64], outcomes: view[u8], known: mutable view[u8], tallies: mutable view[i64]) -> Verdict can[Abort.Panic]:
            for index in 0..<tallies.len |tallies|:
                tallies[index] <- counted[index]
            for case in 0..<known.len |known|:
                known[case] <- (RightCase if outcomes[case] == 1 else WrongCase) if verdict.accepted and install and candidates[owners[case]] >= 0 else learned[case]
            verdict

    public:
        # Replay the retained cases of the routes with candidates, writing each such case's
        # candidate outcome and each route's tallies. What is known of the current versions is
        # updated only when the whole replay succeeds.
        def replay(paths: view[u8], library_ends: view[i64], routes: view[i64], candidates: view[i64], owners: view[i64], inputs: view[u8], input_ends: view[i64], labels: view[u8], label_ends: view[i64], baseline: view[u8], replaying: Replaying, known: mutable view[u8], outcomes: mutable view[u8], tallies: mutable view[i64]) -> Verdict error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            names: darray[cstr] = try library_names(paths, library_ends)
            try check_replay(names.count, routes, candidates, owners, inputs, input_ends, labels, label_ends, baseline, replaying, known, outcomes.len, tallies.len)
            learned: mutable darray[u8] = [state for state in known]
            counted: mutable darray[i64] = [0 for _ in tallies]
            verdict: Verdict = |learned, outcomes, counted|
                libraries: mutable Libraries = Libraries{names: names, steps: [null for _ in library_ends], judges: [null for _ in library_ends]}
                cases, calls, failure =
                    answer: mutable darray[u8] = [0 for _ in 0..<replaying.capacity]
                    for case in 0..<owners.len |libraries, learned, outcomes, counted, answer, cases: mutable i64 = 0, calls: mutable i64 = 0, failure: mutable Failure = Failure.None| -> (cases, calls, failure):
                        route: usize = owners[case].usize()
                        continue if candidates[route] < 0
                        libraries <- with_judge(with_step(with_step(libraries, routes[ReplayColumns * route]), candidates[route]), routes[ReplayColumns * route + 1])
                        replayed: CaseReplay =
                            input_start: usize = input_ends[case - 1].usize() if case > 0 else 0
                            label_start: usize = label_ends[case - 1].usize() if case > 0 else 0
                            replay_case(libraries, routes[ReplayColumns * route:ReplayColumns * (route + 1)], candidates[route], learned[case], inputs[input_start:input_ends[case].usize()], labels[label_start:label_ends[case].usize()], answer[0:answer.count], replaying.confidence)
                        if not replayed.available or replayed.candidate.verdict < 0 or replayed.current.verdict < 0:
                            failure <- Failure.Unavailable if not replayed.available else Failure.InvalidResponse
                            break
                        outcomes[case] <- replayed.candidate.verdict.u8()
                        learned[case] <- RightCase if replayed.current.verdict == 1 else WrongCase
                        cases, calls, counted <- (cases + 1, calls + replayed.candidate.calls + replayed.current.calls, tallied(counted, route, baseline[case] == 1, replayed.current.verdict == 1, replayed.candidate.verdict == 1))
                closed: bool = released(libraries)
                raise EpisodeError.Unavailable if failure == Failure.Unavailable
                raise EpisodeError.InvalidResponse if failure == Failure.InvalidResponse
                if closed:
                    Verdict{accepted: within(counted, candidates, replaying.max_losses), cases: cases, calls: calls}
                else:
                    raise EpisodeError.ReleaseFailed
            published(verdict, replaying.install, learned, counted, candidates, owners, outcomes, known, tallies)
