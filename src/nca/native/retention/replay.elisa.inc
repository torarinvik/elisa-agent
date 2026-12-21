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

# Retained cases: packed inputs and labels, and whether the trusted baseline was right on each.
struct RetainedCases:
    inputs: view[u8]
    input_ends: view[i64]
    labels: view[u8]
    label_ends: view[i64]
    baseline: view[u8]

# The versions routes name: libraries laid end to end as NUL-terminated paths, `ends[v]` the
# end of version v's path. A version a learner fitted answers with the learner's fitted step
# and the parameters it fitted, `parameters[spans[2v]:spans[2v + 1]]`; a plain library's span
# is (-1, -1).
struct Versions:
    paths: view[u8]
    ends: view[i64]
    parameters: view[u8]
    spans: view[i64]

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

# The proposals of one call, replayed in order.
struct ReplayBatch:
    proposals: i64
    accepted: i64
    # The cases replayed and the expert and judge calls made, over all of them.
    cases: i64
    calls: i64

extend Native:
    private:
        # A route's current version and its judge, or -1 for equal bytes.
        const ReplayColumns: usize = 2
        # Losses and wins against the retained baseline, then against the current version.
        const TallyColumns: usize = 4

        # A replayed proposal's acceptance, cases and calls.
        const ReplayVerdictColumns: usize = 3

        # What is known of a current version on a retained case.
        const UnknownCase: u8 = 0
        const WrongCase: u8 = 1
        const RightCase: u8 = 2

        # The versions a replay names, and those it opened as experts and as judges. Without
        # `versions` every one is a plain library.
        struct Libraries:
            names: darray[cstr]
            versions: Versions?
            steps: darray[ExpertStep?]
            judges: darray[Loaded?]

        # A span of fitted parameters, or none.
        const PlainVersion: i64 = -1

        # Every version of `versions` named and none opened yet.
        def unopened(names: darray[cstr], versions: Versions) -> Libraries can[Memory.Allocate, Abort.Panic]:
            Libraries{names: names, versions: versions, steps: [null for _ in versions.ends], judges: [null for _ in versions.ends]}

        # The libraries `names` names, plain and none opened yet.
        def unopened_plain(names: darray[cstr]) -> Libraries can[Memory.Allocate, Abort.Panic]:
            count: usize = names.count
            Libraries{names: names, versions: null, steps: [null for _ in 0..<count], judges: [null for _ in 0..<count]}

        # An answer judged: 1 right, 0 wrong, -1 an answer the contract does not allow.
        struct Judged:
            verdict: i64
            calls: i64

        # A case answered by a route's candidate and current versions, where their libraries opened.
        struct CaseReplay:
            candidate: Judged
            current: Judged
            available: bool

        # One proposal replayed with the libraries opened so far.
        struct Replayed:
            libraries: Libraries
            verdict: Verdict
            failure: Failure

        def library_names(paths: view[u8], ends: view[i64]) -> darray[cstr] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            for limit in ends |first: mutable i64 = 0, names: mutable darray[cstr] = []| -> names:
                raise EpisodeError.InvalidContract if limit <= first or limit.usize() > paths.len or paths[limit - 1] != 0 or paths[first] == 0
                names.push((&paths[first]).cast[cstr] can Unsafe.PointerCast)
                first <- limit

        # The paths of `versions`, each fitted version's parameters checked to lie in the arena.
        def version_names(versions: Versions) -> darray[cstr] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast]:
            raise EpisodeError.InvalidContract if versions.spans.len != 2 * versions.ends.len
            try check_spans(versions.spans, versions.parameters.len)
            try library_names(versions.paths, versions.ends)

        # Every span is plain or lies in an arena of `length` bytes.
        def check_spans(spans: view[i64], length: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                spans.len % 2 != 0
                any version in 0..<spans.len / 2 where not ((spans[2 * version] == PlainVersion and spans[2 * version + 1] == PlainVersion) or (spans[2 * version] >= 0 and spans[2 * version] <= spans[2 * version + 1] and spans[2 * version + 1].usize() <= length))

        def is_library(index: i64, count: usize) -> bool:
            index >= 0 and index.usize() < count

        def check_replay(libraries: usize, routes: view[i64], candidates: view[i64], owners: view[i64], retained: RetainedCases, replaying: Replaying, known: view[u8], outcomes: usize, tallies: usize, verdicts: usize) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if replaying.capacity <= 0 or replaying.max_losses < 0 or not (replaying.confidence >= 0.0 and replaying.confidence <= 1.0)
            # Each route names its current version's library and a judge's or -1, and each proposal a row.
            width: usize = routes.len / ReplayColumns
            raise EpisodeError.InvalidContract if:
                routes.len % ReplayColumns != 0 or width == 0 or candidates.len % width != 0 or tallies != candidates.len * TallyColumns or verdicts != ReplayVerdictColumns * (candidates.len / width)
                any route in 0..<width where not is_library(routes[ReplayColumns * route], libraries) or (routes[ReplayColumns * route + 1] != -1 and not is_library(routes[ReplayColumns * route + 1], libraries))
                any candidate in candidates where candidate != -1 and not is_library(candidate, libraries)
            try check_packed(retained.inputs, retained.input_ends)
            try check_packed(retained.labels, retained.label_ends)
            raise EpisodeError.InvalidObservation if:
                retained.label_ends.len != retained.input_ends.len or owners.len != retained.input_ends.len or retained.baseline.len != retained.input_ends.len or known.len != retained.input_ends.len or outcomes != retained.input_ends.len
                (any bit in retained.baseline where bit > 1) or (any state in known where state > RightCase)
                any owner in owners where owner < 0 or owner.usize() >= width

        # The libraries with the expert of `index` opened, if it was not already.
        def with_step(libraries: mutable Libraries, index: i64) -> Libraries can[Memory.Allocate, Abort.Panic]:
            return libraries if libraries.steps[index] != null
            opened: ExpertStep? =
                if libraries.versions is versions and versions.spans[2 * index] != PlainVersion:
                    load_step(libraries.names[index], versions.parameters[versions.spans[2 * index].usize():versions.spans[2 * index + 1].usize()]) can Global{Read,Write}
                else:
                    load_step(libraries.names[index]) can Global{Read,Write}
            libraries.steps[index] <- opened
            libraries

        # The libraries with the judge of `index` opened, if there is one and it was not already.
        def with_judge(libraries: mutable Libraries, index: i64) -> Libraries can[Memory.Allocate, Abort.Panic]:
            if index >= 0 and libraries.judges[index] == null:
                libraries.judges[index] <- load(libraries.names[index], "nca_judge_v1") can Global{Read,Write}
            libraries

        def judge_at(libraries: Libraries&, index: i64) -> Loaded? can[Abort.Panic]:
            return null if index < 0
            libraries.judges[index]

        def same_bytes(left: view[u8], right: view[u8]) -> bool can[Abort.Panic]:
            return false if left.len != right.len
            for index in 0..<left.len |same: mutable bool = true| -> same:
                same <- left[index] == right[index]
                break if not same

        effect AnswerCheck:
            def compare(answer: view[u8], label: view[u8]) -> Judged

        handler static ExactAnswer() for AnswerCheck:
            def compare(answer: view[u8], label: view[u8]) -> Judged:
                Judged{verdict: 1 if same_bytes(answer, label) else 0, calls: 0}

        handler static LibraryJudge(entry: void&) for AnswerCheck:
            def compare(answer: view[u8], label: view[u8]) -> Judged:
                verdict: i64 = entry.call_as[fn(u8&, usize, u8&, usize) -> i64](&answer[0], answer.len, &label[0], label.len) can[Unsafe.PointerCast, Unsafe.PointerArithmetic]
                Judged{verdict: verdict if verdict == 0 or verdict == 1 else -1, calls: 1}

        def judged(judge: Loaded?, answer: view[u8], label: view[u8]) -> Judged can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            if judge is judging:
                # A library judge reads both spans from their first byte.
                return Judged{verdict: -1, calls: 0} if answer.len == 0 or label.len == 0
                can AnswerCheck with LibraryJudge(judging.step):
                    return AnswerCheck.compare(answer, label)
            can AnswerCheck with ExactAnswer():
                return AnswerCheck.compare(answer, label)

        # How a version answers a case: asked with no previous output, then judged.
        def answered(expert: ExpertStep, judge: Loaded?, input: view[u8], label: view[u8], answer: mutable view[u8], confidence: f64) -> Judged can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            # An expert is asked only with a question and room for its answer.
            return Judged{verdict: -1, calls: 0} if input.len == 0 or answer.len == 0
            reply: Reply = invoke(expert, input[0:0], input, answer, 0, answer.len, 0, 0)
            if reply.length < 0:
                Judged{verdict: -1, calls: 1}
            elif reply.length == 0 or not (reply.confidence >= confidence):
                Judged{verdict: 0, calls: 1}
            else:
                judgement: Judged = judged(judge, answer[0:reply.length.usize()], label)
                Judged{verdict: judgement.verdict, calls: judgement.calls + 1}

        # The current version's answer, asked only where it is not yet known.
        def current_answer(installed: ExpertStep, judge: Loaded?, known: u8, input: view[u8], label: view[u8], answer: mutable view[u8], confidence: f64) -> Judged can[Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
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
        def tallied(counted: mutable view[i64], route: usize, baseline_right: bool, current_right: bool, candidate_right: bool) -> void can[Abort.Panic]:
            changes: i64[4] = [1 if baseline_right and not candidate_right else 0, 1 if candidate_right and not baseline_right else 0, 1 if current_right and not candidate_right else 0, 1 if candidate_right and not current_right else 0]
            for column in 0..<TallyColumns |counted|:
                counted[TallyColumns * route + column] <- counted[TallyColumns * route + column] + changes[column]

        def within(counted: view[i64], candidates: view[i64], max_losses: i64) -> bool can[Abort.Panic]:
            for route in 0..<candidates.len |within: mutable bool = true| -> within:
                within <- within and (candidates[route] < 0 or (counted[TallyColumns * route] <= max_losses and counted[TallyColumns * route + 2] <= max_losses))

        # Publish the tallies of a replay that succeeded and what became known of the current versions,
        # the candidates' answers where an accepted proposal is installed, its candidates then becoming
        # the current versions, and give its verdict.
        def published(verdict: Verdict, install: bool, learned: view[u8], counted: mutable view[i64], candidates: view[i64], owners: view[i64], outcomes: view[u8], routes: mutable view[i64], known: mutable view[u8], tallies: mutable view[i64]) -> Verdict can[Abort.Panic]:
            for index in 0..<tallies.len |tallies, counted|:
                tallies[index] <- counted[index]
                counted[index] <- 0
            for case in 0..<known.len |known|:
                continue if candidates[owners[case]] < 0
                known[case] <- (RightCase if outcomes[case] == 1 else WrongCase) if verdict.accepted and install else learned[case]
            for route in 0..<candidates.len |routes|:
                routes[ReplayColumns * route] <- candidates[route] if verdict.accepted and install and candidates[route] >= 0 else routes[ReplayColumns * route]
            verdict

        # One proposal: every retained case of a changed route answered by its candidate and current
        # version. What it learns and installs is published only if all of it succeeds.
        def replayed(libraries: mutable Libraries, routes: mutable view[i64], candidates: view[i64], owners: view[i64], retained: RetainedCases, replaying: Replaying, answer: mutable view[u8], known: mutable view[u8], outcomes: mutable view[u8], tallies: mutable view[i64], learned: mutable view[u8], counted: mutable view[i64]) -> Replayed can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            cases, calls, failure =
                for case in 0..<owners.len |libraries, learned, outcomes, counted, answer, cases: mutable i64 = 0, calls: mutable i64 = 0, failure: mutable Failure = Failure.None| -> (cases, calls, failure):
                    route: usize = owners[case].usize()
                    continue if candidates[route] < 0
                    can Global{Read,Write}:
                        libraries <- with_judge(with_step(with_step(libraries, routes[ReplayColumns * route]), candidates[route]), routes[ReplayColumns * route + 1])
                    replayed: CaseReplay =
                        input_start: usize = retained.input_ends[case - 1].usize() if case > 0 else 0
                        label_start: usize = retained.label_ends[case - 1].usize() if case > 0 else 0
                        replay_case(libraries, routes[ReplayColumns * route:ReplayColumns * (route + 1)], candidates[route], known[case], retained.inputs[input_start:retained.input_ends[case].usize()], retained.labels[label_start:retained.label_ends[case].usize()], answer, replaying.confidence)
                    if not replayed.available or replayed.candidate.verdict < 0 or replayed.current.verdict < 0:
                        failure <- Failure.Unavailable if not replayed.available else Failure.InvalidResponse
                        break
                    outcomes[case] <- replayed.candidate.verdict.u8()
                    learned[case] <- RightCase if replayed.current.verdict == 1 else WrongCase
                    cases, calls <- (cases + 1, calls + replayed.candidate.calls + replayed.current.calls)
                    tallied(counted, route, retained.baseline[case] == 1, replayed.current.verdict == 1, replayed.candidate.verdict == 1)
            if failure == Failure.None:
                Replayed{libraries: libraries, verdict: published(Verdict{accepted: within(counted, candidates, replaying.max_losses), cases: cases, calls: calls}, replaying.install, learned, counted, candidates, owners, outcomes, routes, known, tallies), failure: failure}
            else:
                Replayed{libraries: libraries, verdict: Verdict{accepted: false, cases: cases, calls: calls}, failure: failure}

        def replay_tallied(batch: ReplayBatch, verdict: Verdict) -> ReplayBatch:
            ReplayBatch{proposals: batch.proposals + 1, accepted: batch.accepted + (1 if verdict.accepted else 0), cases: batch.cases + verdict.cases, calls: batch.calls + verdict.calls}

        def replay_recorded(verdicts: mutable view[i64], proposal: usize, verdict: Verdict) -> void can[Abort.Panic]:
            row: i64[3] = [1 if verdict.accepted else 0, verdict.cases, verdict.calls]
            for column in 0..<ReplayVerdictColumns |verdicts|:
                verdicts[ReplayVerdictColumns * proposal + column] <- row[column]

    private:
        effect RetainedColumn:
            def select(row: view[u8]) -> view[u8]

        handler static WholeColumn() for RetainedColumn:
            def select(row: view[u8]) -> view[u8]:
                row

        handler static ColumnSlice(first: usize, stop: usize) for RetainedColumn:
            def select(row: view[u8]) -> view[u8]:
                row[first:stop]

        # Validate the complete column before publishing any cumulative offsets.
        def pack_column(rows: darray[view[u8]]&, start: i64, ends: mutable view[i64]) -> darray[u8] error[EpisodeError] can[RetainedColumn, Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if start < 0 or rows.count != ends.len
            data: mutable darray[u8] = []
            data <- |data|
                size: usize =
                    for source in rows |total: usize = 0| -> total:
                        row = RetainedColumn.select(source)
                        raise EpisodeError.InvalidContract if row.len == 0 or row.len > (9223372036854775807 - start).usize() - total
                        total += row.len
                data.reserve(size)
            for index, row in rows.enumerate() |ends, data| -> data:
                data <- data.extend(RetainedColumn.select(row))
                ends[index] <- start + data.count.i64()

    public:
        def pack_retained_slice(rows: darray[view[u8]]&, first: usize, stop: usize, start: i64, ends: mutable view[i64]) -> darray[u8] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            raise EpisodeError.InvalidContract if first >= stop
            can RetainedColumn with ColumnSlice(first, stop):
                return try pack_column(rows, start, ends)

        def pack_retained(rows: darray[view[u8]]&, start: i64, ends: mutable view[i64]) -> darray[u8] error[EpisodeError] can[Memory.Allocate, Abort.Panic]:
            can RetainedColumn with WholeColumn():
                return try pack_column(rows, start, ends)

        # Replay proposals in order, the libraries opened once for all of them. `candidates` holds a
        # row for each proposal, each route's candidate library or -1. Each proposal writes a row of
        # `verdicts` (1 if accepted, its cases, its calls), a row of `tallies` (each route's losses and
        # wins against its baseline, then against its current version) and each replayed case's
        # candidate outcome. What is known of the current versions, and the current versions where an
        # accepted proposal is installed, change only when that proposal's whole replay succeeds; a
        # failure leaves the proposals before it in place.
        def replay(versions: Versions, routes: mutable view[i64], candidates: view[i64], owners: view[i64], retained: RetainedCases, replaying: Replaying, known: mutable view[u8], outcomes: mutable view[u8], tallies: mutable view[i64], verdicts: mutable view[i64]) -> ReplayBatch error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            names: darray[cstr] = try version_names(versions)
            try check_replay(names.count, routes, candidates, owners, retained, replaying, known, outcomes.len, tallies.len, verdicts.len)
            batch, failure, libraries =
                width: usize = routes.len / ReplayColumns
                answer: mutable darray[u8] = [0 for _ in 0..<replaying.capacity]
                # Each proposal overwrites every selected case before publication.
                # Publication clears the counters. A failure stops the batch.
                learned: mutable darray[u8] = [0 for _ in known]
                counted: mutable darray[i64] = [0 for _ in 0..<(TallyColumns * width)]
                for proposal in 0..<candidates.len / width |routes, known, outcomes, tallies, verdicts, answer, learned, counted, libraries: mutable Libraries = unopened(names, versions), batch: mutable ReplayBatch = ReplayBatch{proposals: 0, accepted: 0, cases: 0, calls: 0}, failure: mutable Failure = Failure.None| -> (batch, failure, libraries):
                    break if failure != Failure.None
                    step: Replayed = replayed(libraries, routes, candidates[width * proposal:width * (proposal + 1)], owners, retained, replaying, answer[0:answer.count], known, outcomes, tallies[TallyColumns * width * proposal:TallyColumns * width * (proposal + 1)], learned[:], counted[:]) can Global{Read,Write}
                    replay_recorded(verdicts, proposal, step.verdict)
                    libraries, batch, failure <- (step.libraries, replay_tallied(batch, step.verdict), step.failure)
            closed: bool = settled() can Global{Read,Write}
            raise EpisodeError.Unavailable if failure == Failure.Unavailable
            raise EpisodeError.InvalidResponse if failure == Failure.InvalidResponse
            if closed:
                batch
            else:
                raise EpisodeError.ReleaseFailed
