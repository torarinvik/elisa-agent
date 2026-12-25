# Fresh loss tests and scoring of one frozen expert on packed labelled cases (§20.22).
#
# A loss test reads a caller's fresh cases in order, in batches that double from one, and stops
# at the first batch that is short or that takes the errors past the cutoff. It admits exactly
# when a test of all its cases would and never reads a case that test would not
# (`NCA.earlyTest_admits`, `NCA.earlyTest_reads`). A whole batch is charged once it is drawn,
# so a rejection wastes less than the batch that decided it. An abstention, an empty answer or
# one less sure than the confidence asked for, is an error. Scoring answers every case and stops
# at nothing: it measures, and certifies only what its caller's statistics make of the counts.

# Labelled cases: packed inputs and the label of each.
struct LabelledCases:
    inputs: view[u8]
    input_ends: view[i64]
    labels: view[u8]
    label_ends: view[i64]

# How a frozen expert is asked and its answers judged.
struct Examining:
    # The expert's library, and a judge's or none for equal bytes; each path ends in a zero byte.
    expert: view[u8]
    judge: view[u8]
    # The most bytes of one answer.
    capacity: i64
    # The least chance an answer needs to stand.
    confidence: f64

# A test fixed before its first case is drawn.
struct LibraryTest:
    # The cases an admission answers.
    cases: i64
    # The most errors an admission allows.
    max_errors: i64
    # The most cases of one batch, or 0 for no cap.
    batch_limit: i64
    # The first fresh case: those before it were drawn by earlier tests.
    first: i64

module Testing:
    public:
        # A test's verdict, the cases it drew, those in whole batches, its errors and its calls.
        const TestCounters: usize = 5
        # The right, wrong and abstained answers of a scoring, and its calls.
        const ScoreCounters: usize = 4

        const Admitted: i64 = 1
        const Rejected: i64 = 0
        # The fresh cases ran out before the test could decide.
        const Inconclusive: i64 = -1

        # A case's outcome as scoring writes it.
        const Wrong: u8 = 0
        const Right: u8 = 1
        const Abstained: u8 = 2

extend Native:
    private:
        # A frozen expert and its judge, opened for one call.
        struct OpenedLibraries:
            expert: ExpertStep
            judge: Loaded?

        # Answers judged so far: their kinds, the calls made and whether one broke its contract.
        struct JudgedAnswers:
            right: i64
            wrong: i64
            abstained: i64
            calls: i64
            valid: bool

        # Where a loss test stands: its verdict so far, the cases drawn, those in whole batches and
        # their answers.
        struct Examined:
            verdict: i64
            drawn: i64
            whole: i64
            answers: JudgedAnswers

        # A library's path as the loader reads it: not empty, and ended by a zero byte.
        def library_path(path: view[u8]) -> cstr error[EpisodeError] can[Abort.Panic, Unsafe.PointerCast]:
            raise EpisodeError.InvalidContract if path.len < 2 or path[path.len - 1] != 0 or path[0] == 0
            (&path[0]).cast[cstr] can Unsafe.PointerCast

        def check_examining(examining: Examining, cases: LabelledCases) -> void error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if examining.capacity <= 0 or not (examining.confidence >= 0.0 and examining.confidence <= 1.0)
            try check_labelled(cases)

        # The expert and its judge opened: the expert's version 1 step, or the fitted step of the
        # learner at its path with `parameters` (expert_abi.elisa).
        def opened(examining: Examining, parameters: view[u8]?) -> OpenedLibraries error[EpisodeError] can[Abort.Panic, Memory.Allocate, Unsafe.PointerCast]:
            judge: Loaded? = (load(try library_path(examining.judge), "nca_judge_v1") can Global{Read,Write}) if examining.judge.len > 0 else null
            raise EpisodeError.Unavailable if examining.judge.len > 0 and judge == null
            expert: ExpertStep? = load_step(try library_path(examining.expert), parameters) can Global{Read,Write}
            if expert is step:
                OpenedLibraries{expert: step, judge: judge}
            else:
                raise EpisodeError.Unavailable

        # One value of a packing that `check_packed` has let through, which refuses empty ones.
        def packed_piece(payload: view[u8], ends: view[i64], index: usize) -> view[u8] can[Abort.Panic]:
            requires index < ends.len
            ensure result.len > 0
            payload[(ends[index - 1].usize() if index > 0 else 0):ends[index].usize()]

        # The answers with case `index` asked and judged, its outcome written where there is room.
        def with_case(answers: JudgedAnswers, expert: ExpertStep, examining: Examining, cases: LabelledCases, index: usize, answer: mutable view[u8], outcomes: mutable view[u8]) -> JudgedAnswers can[AnswerCheck, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires index < cases.input_ends.len
            requires answer.len > 0
            reply: Reply = invoke(expert, cases.inputs[0:0], packed_piece(cases.inputs, cases.input_ends, index), answer, 0, answer.len, 0, 0)
            if reply.length < 0 or reply.length.usize() > answer.len:
                JudgedAnswers{right: answers.right, wrong: answers.wrong, abstained: answers.abstained, calls: answers.calls + 1, valid: false}
            elif reply.length == 0 or not (reply.confidence >= examining.confidence):
                if index < outcomes.len:
                    outcomes[index] <- Testing::Abstained
                JudgedAnswers{right: answers.right, wrong: answers.wrong, abstained: answers.abstained + 1, calls: answers.calls + 1, valid: answers.valid}
            else:
                judgement: Judged = AnswerCheck.compare(answer[0:reply.length.usize()], packed_piece(cases.labels, cases.label_ends, index))
                if index < outcomes.len and judgement.verdict >= 0:
                    outcomes[index] <- Testing::Right if judgement.verdict == 1 else Testing::Wrong
                JudgedAnswers{right: answers.right + (1 if judgement.verdict == 1 else 0), wrong: answers.wrong + (1 if judgement.verdict == 0 else 0), abstained: answers.abstained, calls: answers.calls + 1 + judgement.calls, valid: answers.valid and judgement.verdict >= 0}

        def errors(answers: JudgedAnswers) -> i64:
            answers.wrong + answers.abstained

        # The cases of the batch after one of `previous` cases, 0 before the first, with `tested` done.
        def batch_size(test: LibraryTest, previous: i64, tested: i64) -> i64:
            requires tested < test.cases
            wanted: i64 =
                doubled: i64 = 2 * previous if previous > 0 else 1
                doubled if doubled < test.cases - tested else test.cases - tested
            test.batch_limit if test.batch_limit > 0 and test.batch_limit < wanted else wanted

        # End a call that asked an expert: its libraries settled and its answers within their contracts.
        def concluded(valid: bool) -> void error[EpisodeError] can[Abort.Panic, Memory.Allocate]:
            closed: bool = settled() can Global{Read,Write}
            raise EpisodeError.InvalidResponse if not valid
            raise EpisodeError.ReleaseFailed if not closed

        # A loss test of an opened expert: its verdict, the cases drawn, those in whole batches, and its
        # answers. The caller concludes the call.
        def tested_opened(asked: OpenedLibraries, examining: Examining, test: LibraryTest, cases: LabelledCases) -> Examined can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires test.cases >= 1 and test.max_errors >= 0 and test.max_errors < test.cases and test.batch_limit >= 0
            requires test.first >= 0 and test.first.usize() <= cases.input_ends.len
            if asked.judge is judging:
                can AnswerCheck with LibraryJudge(judging.step):
                    return test_cases(asked.expert, examining, test, cases)
            can AnswerCheck with ExactAnswer():
                return test_cases(asked.expert, examining, test, cases)

        def test_cases(expert: ExpertStep, examining: Examining, test: LibraryTest, cases: LabelledCases) -> Examined can[AnswerCheck, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires test.cases >= 1 and test.max_errors >= 0 and test.max_errors < test.cases and test.batch_limit >= 0
            requires test.first >= 0 and test.first.usize() <= cases.input_ends.len
            answer: mutable darray[u8] = [0 for _ in 0..<examining.capacity]
            unscored: mutable darray[u8] = []
            available: i64 = cases.input_ends.len.i64() - test.first
            while true |answer, unscored, previous: mutable i64 = 0, progress: mutable Examined = Examined{verdict: Testing::Admitted, drawn: 0, whole: 0, answers: JudgedAnswers{right: 0, wrong: 0, abstained: 0, calls: 0, valid: true}}| -> progress:
                break if progress.whole >= test.cases
                previous <- batch_size(test, previous, progress.whole)
                if previous > available - progress.drawn:
                    progress <- Examined{verdict: Testing::Inconclusive, drawn: available, whole: progress.whole, answers: progress.answers}
                    break
                progress <- |answer, unscored|
                    answers: JudgedAnswers =
                        for index in progress.whole..<progress.drawn + previous |answer, unscored, tally: mutable JudgedAnswers = progress.answers| -> tally:
                            tally <- with_case(tally, expert, examining, cases, (test.first + index).usize(), answer[0:answer.count], unscored[0:0])
                            break if not tally.valid or errors(tally) > test.max_errors
                    Examined{verdict: Testing::Rejected if not answers.valid or errors(answers) > test.max_errors else progress.verdict, drawn: progress.drawn + previous, whole: progress.drawn + previous, answers: answers}
                break if progress.verdict == Testing::Rejected

        # A whole loss test of the expert, fitted with `parameters` if given: its counters as
        # `loss_test` leaves them.
        def tested(examining: Examining, test: LibraryTest, cases: LabelledCases, parameters: view[u8]?) -> i64[5] error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            examined: Examined = tested_opened((try opened(examining, parameters) can Global{Read,Write}), examining, test, cases)
            try concluded(examined.answers.valid) can Global{Read,Write}
            [examined.verdict, examined.drawn, examined.whole, errors(examined.answers), examined.answers.calls]

        def counted(counters: mutable view[i64], row: view[i64]) -> void can[Abort.Panic]:
            requires counters.len == row.len
            counters[0:row.len] <- row

    public:
        # Refuses cases whose packing is broken or that have no label each.
        def check_labelled(cases: LabelledCases) -> void error[EpisodeError] can[Abort.Panic]:
            try check_packed(cases.inputs, cases.input_ends)
            try check_packed(cases.labels, cases.label_ends)
            raise EpisodeError.InvalidObservation if cases.label_ends.len != cases.input_ends.len

        # Test the expert on fresh cases, read in order from `test.first`, and leave in `counters` the
        # verdict, the cases drawn, those of them in whole batches, the errors found and the expert
        # and judge calls made. InvalidResponse when an answer or a judgement breaks its contract.
        def loss_test(examining: Examining, test: LibraryTest, cases: LabelledCases, counters: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if counters.len != Testing::TestCounters or test.cases < 1 or test.batch_limit < 0 or test.max_errors < 0 or test.max_errors >= test.cases
            try check_examining(examining, cases)
            raise EpisodeError.InvalidContract if test.first < 0 or test.first.usize() > cases.input_ends.len
            row: i64[5] = try tested(examining, test, cases, null) can Global{Read,Write}
            counted(counters, row[0:5])

        # One loss test from each of `firsts`, as successive `loss_test` calls with those first
        # cases would; each test's counters follow the previous test's in `counters`.
        def loss_tests(examining: Examining, test: LibraryTest, cases: LabelledCases, firsts: view[i64], counters: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if counters.len != Testing::TestCounters * firsts.len or test.cases < 1 or test.batch_limit < 0 or test.max_errors < 0 or test.max_errors >= test.cases
            try check_examining(examining, cases)
            raise EpisodeError.InvalidContract if any first in firsts where first < 0 or first.usize() > cases.input_ends.len
            for index, first in firsts.enumerate() |counters|:
                row: i64[5] = try tested(examining, LibraryTest{cases: test.cases, max_errors: test.max_errors, batch_limit: test.batch_limit, first: first}, cases, null) can Global{Read,Write}
                counted(counters[Testing::TestCounters * index..<Testing::TestCounters * (index + 1)], row[0:5])

        # Ask the expert every case, write each outcome and leave in `counters` the right, wrong and
        # abstained answers and the expert and judge calls made.
        def score(examining: Examining, cases: LabelledCases, outcomes: mutable view[u8], counters: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if counters.len != Testing::ScoreCounters or outcomes.len != cases.input_ends.len
            try check_examining(examining, cases)
            answers: JudgedAnswers =
                asked: OpenedLibraries = try opened(examining, null) can Global{Read,Write}
                scored_range(examining, asked, cases, 0, outcomes.len, outcomes)
            try concluded(answers.valid) can Global{Read,Write}
            score_counted(counters, answers)

        # `score` for each window of `count` cases from each of `firsts`, in one call: each
        # window's case outcomes are written at the cases' own places, and its four counters
        # follow the previous window's in `counters`.
        def score_windows(examining: Examining, cases: LabelledCases, firsts: view[i64], count: i64, outcomes: mutable view[u8], counters: mutable view[i64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if counters.len != Testing::ScoreCounters * firsts.len or outcomes.len != cases.input_ends.len or count < 1
            try check_examining(examining, cases)
            raise EpisodeError.InvalidContract if any first in firsts where first < 0 or first > cases.input_ends.len.i64() - count
            valid: bool = |counters, outcomes|
                asked: OpenedLibraries = try opened(examining, null) can Global{Read,Write}
                for index, first in firsts.enumerate() |counters, outcomes, valid: bool = true| -> valid:
                    valid <- |counters, outcomes|
                        answers: JudgedAnswers = scored_range(examining, asked, cases, first.usize(), (first + count).usize(), outcomes)
                        score_counted(counters[Testing::ScoreCounters * index..<Testing::ScoreCounters * (index + 1)], answers)
                        answers.valid
                    break if not valid
            try concluded(valid) can Global{Read,Write}

    private:
        def score_counted(counters: mutable view[i64], answers: JudgedAnswers) -> void can[Abort.Panic]:
            row: i64[4] = [answers.right, answers.wrong, answers.abstained, answers.calls]
            counted(counters, row[0:4])

        # Ask the expert cases `first` up to `last`, writing each outcome, and give the right,
        # wrong and abstained answers and the calls made. The caller concludes the call.
        def scored_range(examining: Examining, asked: OpenedLibraries, cases: LabelledCases, first: usize, last: usize, outcomes: mutable view[u8]) -> JudgedAnswers can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires first <= last and last <= cases.input_ends.len
            if asked.judge is judging:
                can AnswerCheck with LibraryJudge(judging.step):
                    return score_cases(asked.expert, examining, cases, first, last, outcomes)
            can AnswerCheck with ExactAnswer():
                return score_cases(asked.expert, examining, cases, first, last, outcomes)

        def score_cases(expert: ExpertStep, examining: Examining, cases: LabelledCases, first: usize, last: usize, outcomes: mutable view[u8]) -> JudgedAnswers can[AnswerCheck, Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            requires first <= last and last <= cases.input_ends.len
            answer: mutable darray[u8] = [0 for _ in 0..<examining.capacity]
            for index in first..<last |answer, outcomes, tally: mutable JudgedAnswers = JudgedAnswers{right: 0, wrong: 0, abstained: 0, calls: 0, valid: true}| -> tally:
                tally <- with_case(tally, expert, examining, cases, index, answer[:], outcomes)
                break if not tally.valid
