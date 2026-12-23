# One acquisition decision with a native learner (§20.22): plan the decision's fresh test, draw
# its training cases, have the learner fit them, and test the fitted version on the fresh cases
# after them.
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
        # Statuses besides the test's verdicts (Testing): the plan certifies nothing at this level,
        # so nothing was drawn; the learner could not fit the training cases; or it needs more room
        # for its parameters, and the decision is to be taken again.
        const Unplanned: i64 = -2
        const Declined: i64 = -3
        const NeedsRoom: i64 = -4

# Fixed before drawing any cases. Independent streams sharing a plan use the same rule.
struct AcquisitionRule:
    cases: i64
    cutoff: i64
    level: f64

# What came of a decision: a status of `Testing` or `Acquisition`, the labels it drew, the errors and calls of its test, and the
# bytes of what the learner fitted, or that it needs room for.
struct FitDecision:
    status: i64
    labels: i64
    errors: i64 = 0
    calls: i64 = 0
    bytes: usize = 0

extend Native:
    private:
        def acquisition_rule(plan: DecisionPlan, drawing: Drawing) -> AcquisitionRule error[EpisodeError] can[Abort.Panic]:
            raise EpisodeError.InvalidContract if:
                drawing.train < 1 or drawing.batch_limit < 0 or drawing.first < 0
                plan.cases < 1 or plan.decisions < 1 or plan.decisions > LargestExactCount or plan.stages < 1 or plan.stages > LargestExactCount
                not (plan.confidence >= 1.0e-280 and plan.confidence < 1.0 and plan.tolerance > 0.0 and plan.tolerance < 1.0)

            level: mutable f64[1] = []
            cutoff: i64 = decision_cutoff(plan.confidence, plan.decisions, plan.stages, plan.cases, plan.tolerance, level[0:1])
            raise EpisodeError.ResourceLimit if cutoff == -2 or cutoff >= plan.cases
            AcquisitionRule{cases: plan.cases, cutoff: cutoff, level: level[0]}

        # The learner sees offsets relative to the training window. A prefix already
        # has that representation, including every freshly sourced training batch.
        def fitted_training(examining: Examining, cases: LabelledCases, first: usize, count: usize, parameters: mutable view[u8]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidObservation if count == 0 or first > cases.input_ends.len or count > cases.input_ends.len - first or cases.label_ends.len != cases.input_ends.len
            input_ends, label_ends =
                stop: usize = first + count
                (cases.input_ends[first:stop], cases.label_ends[first:stop])
            input_stop: usize = input_ends[count - 1].usize()
            label_stop: usize = label_ends[count - 1].usize()
            if first == 0:
                try fit_packed(examining, cases.inputs[0:input_stop], input_ends, cases.labels[0:label_stop], label_ends, parameters) can Global{Read,Write}
            else:
                input_start: i64 = cases.input_ends[first - 1]
                label_start: i64 = cases.label_ends[first - 1]
                relative_inputs: darray[i64] = [end - input_start for end in input_ends]
                relative_labels: darray[i64] = [end - label_start for end in label_ends]
                try fit_packed(examining, cases.inputs[input_start.usize():input_stop], relative_inputs[:], cases.labels[label_start.usize():label_stop], relative_labels[:], parameters) can Global{Read,Write}

        def fit_packed(examining: Examining, inputs: view[u8], input_ends: view[i64], labels: view[u8], label_ends: view[i64], parameters: mutable view[u8]) -> i64 error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidObservation if inputs.len == 0 or input_ends.len == 0 or label_ends.len != input_ends.len
            try fitted_bytes(try library_path(examining.expert), inputs, input_ends, labels, label_ends, parameters) can Global{Read,Write}

    public:
        # One decision by a rule that was fixed before (see the head of this part). What was fitted stands at the head of `room`.
        def decided(examining: Examining, rule: AcquisitionRule, drawing: Drawing, cases: LabelledCases, room: mutable view[u8]) -> FitDecision error[EpisodeError] can[Memory.Allocate, Abort.Panic, Unsafe.PointerCast, Unsafe.PointerArithmetic]:
            raise EpisodeError.InvalidContract if drawing.first < 0 or drawing.first.usize() > cases.input_ends.len
            return FitDecision{status: Acquisition::Unplanned, labels: 0} if rule.cutoff < 0
            _ =
                available: i64 = cases.input_ends.len.i64() - drawing.first
                return FitDecision{status: Testing::Inconclusive, labels: available} if available < drawing.train
            bytes: i64 = try fitted_training(examining, cases, drawing.first.usize(), drawing.train.usize(), room) can Global{Read,Write}
            return FitDecision{status: Acquisition::Declined, labels: drawing.train} if bytes < 0
            return FitDecision{status: Acquisition::NeedsRoom, labels: 0, bytes: bytes.usize()} if bytes > room.len.i64()
            tested: i64[5] = try tested(examining, LibraryTest{cases: rule.cases, max_errors: rule.cutoff, batch_limit: drawing.batch_limit, first: drawing.first + drawing.train}, cases, room[0:bytes.usize()]) can Global{Read,Write}
            FitDecision{status: tested[0], labels: drawing.train + tested[1], errors: tested[3], calls: tested[4], bytes: bytes.usize()}
