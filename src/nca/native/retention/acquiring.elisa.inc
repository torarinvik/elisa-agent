# One acquisition decision with a native learner (§20.22): plan the decision's fresh test, draw
# its training cases, have the learner fit them, and test the fitted version on the fresh cases
# after them, all in one call.
#
# The order is the one an acquirer's guarantee needs. The test is planned before any case is
# drawn, so a plan that certifies nothing spends no labels; the learner sees only the training
# cases; and the test reads only cases after them, which the learner never saw. The learner and
# its fitted version follow the learner ABI of abi/expert_abi.elisa, with the training labels as
# the answers to fit.

# How a decision's test is planned (`decision_plan`): its share of `confidence` among
# `decisions`, shared again among `stages`, for a fixed test of `cases` at `tolerance`.
struct DecisionPlan:
    confidence: f64
    decisions: i64
    stages: i64
    cases: i64
    tolerance: f64

# Which cases a decision draws: `train` from `first` on for the learner, then the test's in
# batches of at most `batch_limit`, or 0 for no cap.
struct Drawing:
    train: i64
    batch_limit: i64
    first: i64

module Acquisition:
    public:
        # A decision's status, the labels it drew, the test's cases in whole batches, its errors and
        # calls, the fitted parameters' bytes (or the room the learner needs) and the test's cutoff.
        const Counters: usize = 7
        # Statuses besides the test's verdicts (Testing): the plan certifies nothing at this level,
        # so nothing was drawn; the learner could not fit the training cases; or the learner needs
        # more room for its parameters, the bytes it needs being in their column.
        const Unplanned: i64 = -2
        const Declined: i64 = -3
        const NeedsRoom: i64 = -4

# Fixed before drawing any cases. Independent streams sharing a plan use the same rule.
struct AcquisitionRule:
    cases: i64
    cutoff: i64
    level: f64

extend Native:
    private:
        def acquisition_rule(plan: DecisionPlan, drawing: Drawing) -> AcquisitionRule error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if drawing.train < 1 or drawing.batch_limit < 0 or drawing.first < 0
            raise EpisodeError.InvalidContract if plan.cases < 1 or plan.decisions < 1 or plan.decisions > LargestExactCount or plan.stages < 1 or plan.stages > LargestExactCount
            raise EpisodeError.InvalidContract if not (plan.confidence >= 1.0e-280 and plan.confidence < 1.0 and plan.tolerance > 0.0 and plan.tolerance < 1.0)

            level: mutable f64[1] = []
            cutoff: i64 = decision_cutoff(plan.confidence, plan.decisions, plan.stages, plan.cases, plan.tolerance, level[0:1])
            raise EpisodeError.ResourceLimit if cutoff == -2 or cutoff >= plan.cases
            AcquisitionRule{cases: plan.cases, cutoff: cutoff, level: level[0]}

        # The ends of `count` packed pieces from `first` on, counted from the first piece's start.
        def rebased(ends: view[i64], first: usize, count: usize) -> darray[i64] can[Memory.Allocate, Abort.Panic]:
            requires first + count <= ends.len
            base: i64 = ends[first - 1] if first > 0 else 0
            [ends[first + index] - base for index in 0..<count]

        # The bytes of `count` packed pieces from `first` on.
        def pieces(payload: view[u8], ends: view[i64], first: usize, count: usize) -> view[u8] can[Abort.Panic]:
            requires count > 0 and first + count <= ends.len
            payload[(ends[first - 1].usize() if first > 0 else 0):ends[first + count - 1].usize()]

        # The learner's fit of the training cases into `parameters`, as `fitted_bytes` gives it.
        def fitted_training(examining: Examining, cases: LabelledCases, first: usize, count: usize, parameters: mutable view[u8]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            fit: i64 = |parameters|
                input_ends: darray[i64] = rebased(cases.input_ends, first, count)
                label_ends: darray[i64] = rebased(cases.label_ends, first, count)
                if (load(try library_path(examining.expert), "nca_fit_v1") can Global{Read,Write}) is learner:
                    fitted_bytes(learner, pieces(cases.inputs, cases.input_ends, first, count), input_ends[0:input_ends.count], pieces(cases.labels, cases.label_ends, first, count), label_ends[0:label_ends.count], parameters)
                else:
                    -2
            closed: bool = settled() can Global{Read,Write}
            raise EpisodeError.Unavailable if fit == -2
            if closed:
                fit
            else:
                raise EpisodeError.ReleaseFailed

        def acquire_planned(examining: Examining, rule: AcquisitionRule, drawing: Drawing, cases: LabelledCases, parameters: mutable view[u8], counters: mutable view[i64], level: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if counters.len != Acquisition::Counters or level.len != 1 or drawing.first.usize() > cases.input_ends.len
            try check_examining(examining, cases)
            level[0] <- rule.level
            row: i64[7] = |parameters|
                available: i64 = cases.input_ends.len.i64() - drawing.first
                if rule.cutoff < 0:
                    [Acquisition::Unplanned, 0, 0, 0, 0, 0, rule.cutoff]
                elif available < drawing.train:
                    [Testing::Inconclusive, available, 0, 0, 0, 0, rule.cutoff]
                else:
                    fit: i64 = try fitted_training(examining, cases, drawing.first.usize(), drawing.train.usize(), parameters) can Global{Read,Write}
                    if fit < 0:
                        [Acquisition::Declined, drawing.train, 0, 0, 0, 0, rule.cutoff]
                    elif fit > parameters.len.i64():
                        [Acquisition::NeedsRoom, drawing.train, 0, 0, 0, fit, rule.cutoff]
                    else:
                        tested: i64[5] = try tested(examining, LossTest{cases: rule.cases, max_errors: rule.cutoff, batch_limit: drawing.batch_limit, first: drawing.first + drawing.train}, cases, parameters[0:fit.usize()]) can Global{Read,Write}
                        [tested[0], drawing.train + tested[1], tested[2], tested[3], tested[4], fit, rule.cutoff]
            counted(counters, row[0:7])

    public:
        # One acquisition decision with the learner at `examining.expert` (see the head of this
        # part). `level` receives the decision's level and `counters` its outcome (Acquisition).
        def acquire_fitted(examining: Examining, plan: DecisionPlan, drawing: Drawing, cases: LabelledCases, parameters: mutable view[u8], counters: mutable view[i64], level: mutable view[f64]) -> void error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            rule: AcquisitionRule = try acquisition_rule(plan, drawing)
            try acquire_planned(examining, rule, drawing, cases, parameters, counters, level) can Global{Read,Write}
