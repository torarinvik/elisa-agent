"""
Admitting what a learner made only after a test on fresh cases (THEORY §20.9, §20.17, §20.18, §20.22, §45.6, §50.8).

A decision is about one contract. It draws training cases from the distribution of use, has the learner make candidates of
them, and tests each on fresh cases that no candidate was made from. All decisions together admit something that goes wrong
more often than the tolerance with at most the chance `confidence`, as long as the cases are independent draws and a candidate
stays as it is while it is tested. What a learner can do is its own affair: the test only measures it.

The learner, the cases and the judgement of an answer are the caller's, asked through the effect `Acquiring`. Cases go by
numbers, from nought for each decision in the order in which they are drawn. A learner may offer several candidates, best
first. Their number is fixed by the training cases alone, and they share the level of their stage. With several stages a
learner that fails gets more cases, among them those of the failed test, which it may see now that the test is over.

A `FeasibilityScreen` may refuse a contract before anything is fitted, and an `AttemptLog` keeps refusals and the levels that
were spent beyond this process (`attempt_logs.elisa.inc`). Without them, use `FeasibilityScreens::none()` with `Unscreened`, and `Unlogged`.
"""
include "./screening.elisa.inc"
include "../../memory/keys.elisa.inc"

effect Acquiring:
    # Draw fresh cases, which get the next numbers, and say how many came.
    def draw(count: i64) -> i64 error[CertificationError]
    # Let go of all cases but the first `count`. The next that are drawn get numbers from there on.
    def keep(count: i64) -> void error[CertificationError]
    # Learn from the first `count` cases, and say how many candidates there are.
    def fit(count: i64) -> i64 error[CertificationError]
    # Make the candidate of this rank ready, the best being nought. False where there is none after all.
    def build(rank: i64) -> bool error[CertificationError]
    # Whether the candidate that was made ready last is right on a case.
    def right(case: i64) -> bool error[CertificationError]
    # For a caller that can test a candidate in one go: draw and test as `LossTests` would, and give the first cases drawn in
    # whole batches, up to `room`, the next numbers. Null to be asked case by case.
    def examine(plan: TestPlan, room: i64) -> CandidateTest? error[CertificationError]
    # The name under which the admitted candidate is certified, or nothing.
    def name() -> darray[u8] error[CertificationError]

effect AttemptLog:
    # Spend a level before any case is drawn for it. `decisions` were made by this acquirer.
    def reserve(decisions: i64) -> Reservation error[CertificationError]
    # Keep that a screen refused the contract.
    def refused(screen: FeasibilityScreen&) -> void error[CertificationError]

# Levels that are counted in this process alone, and refusals that are not kept.
handler static Unlogged() for AttemptLog:
    def reserve(decisions: i64) -> Reservation error[CertificationError]:
        Reservation{decision: decisions, logged: false}

    def refused(screen: FeasibilityScreen&) -> void error[CertificationError]:
        return

struct Reservation:
    decision: i64
    # Whether the decision's number is from a log, and then also that of its screening.
    logged: bool

const enum TestVerdict of i64:
    Rejected = 0
    Admitted = 1
    # Too few cases came to tell.
    Short = 2

struct CandidateTest:
    verdict: TestVerdict
    # The cases drawn, and how many of them became training cases, or could.
    drawn: i64
    kept: i64

const enum RefusalReason of i64:
    # A screen had refused the contract before.
    Known = 0
    # All decisions were made that there were to be.
    Spent = 1
    # At this level not even a test without an error certifies anything.
    Uncertifiable = 2
    # Fewer cases came than were asked for, or more.
    Short = 3
    # The screen refuses the contract.
    Contradicted = 4
    # Nothing that the learner made passed.
    Unlearned = 5
    # The caller had no more to offer.
    Unoffered = 6

enum Acquired:
    # The candidate that was made ready last is certified.
    Admitted(stage: i64, rank: i64)
    Refused(reason: RefusalReason)

struct CertifiedAcquirer:
    terms: CertificationTerms
    # How many training cases there are at each stage, rising.
    stages: darray[i64]
    # New decisions, cases drawn, and refusals that a log already knew.
    decisions: mutable i64
    labels: mutable i64
    known: mutable i64
    # The names of what was admitted.
    certified: mutable KeyTable

module CertifiedAcquirers:
    public:
        def opened(terms: CertificationTerms, stages: view[i64]) -> CertifiedAcquirer error[CertificationError] can[Memory.Allocate, Abort.Panic]:
            raise CertificationError.Setting if not fits(terms, stages)
            raise CertificationError.Exhausted if SampleSizes::required_cases(terms.tolerance, terms.confidence) < 0
            CertifiedAcquirer{terms: terms, stages: stages.clone(), decisions: 0, labels: 0, known: 0, certified: KeyTables::empty()}

        # Decide about one contract. What is counted stands also where an error ends the decision: its level is spent.
        def acquired(acquirer: mutable CertifiedAcquirer&, screen: mutable FeasibilityScreen&) -> Acquired error[CertificationError] can[Acquiring, Screening, AttemptLog, Memory.Allocate, Abort.Panic]:
            reserved: Reservation = try AttemptLog.reserve(acquirer.decisions)
            return Acquired.Refused(RefusalReason.Spent) if acquirer.terms.known_decisions > 0 and reserved.decision >= acquirer.terms.known_decisions
            level: f64 = |acquirer|
                whole: f64 = try Certification::level_of(acquirer.terms, reserved.decision)
                acquirer.decisions <- acquirer.decisions + 1
                try Certification::shared(whole, acquirer.stages.count.i64())
            try decided(acquirer, screen, reserved, level)

        # Count a contract that a log knows to be refused, which takes no decision.
        def refused_before(acquirer: mutable CertifiedAcquirer&) -> Acquired:
            acquirer.known <- acquirer.known + 1
            Acquired.Refused(RefusalReason.Known)

        # The rate of errors certified for a name, or null where nothing of that name was admitted.
        def rate(acquirer: CertifiedAcquirer&, name: view[u8]) -> f64? can[Abort.Panic]:
            acquirer.terms.tolerance if KeyTables::number(&acquirer.certified, 0, name) >= 0 else null

        # Whether the terms are within their ranges and the stages rise from one case on.
        def fits(terms: CertificationTerms, stages: view[i64]) -> bool can[Abort.Panic]:
            return false if not Certification::fits(terms)
            for size in stages |before: i64 = 0| -> before > 0:
                return false if size <= before
                before <- size

    private:
        # How many of so many cases came. They count whether they are enough or not.
        def drawn(acquirer: mutable CertifiedAcquirer&, count: i64) -> i64 error[CertificationError] can[Acquiring]:
            came: i64 = try Acquiring.draw(count)
            raise CertificationError.Setting if came < 0
            acquirer.labels <- acquirer.labels + came
            came

        # Decide at a level for each stage, whose decision is reserved.
        def decided(acquirer: mutable CertifiedAcquirer&, screen: mutable FeasibilityScreen&, reserved: Reservation, level: f64) -> Acquired error[CertificationError] can[Acquiring, Screening, AttemptLog, Memory.Allocate, Abort.Panic]:
            plan: TestPlan = try Certification::planned(acquirer.terms, level)
            return Acquired.Refused(RefusalReason.Uncertifiable) if plan.most < 0
            if (try screen_refusal(acquirer, screen, reserved)) is reason:
                return Acquired.Refused(reason)
            try learned(acquirer, plan, level, screening_size(acquirer, screen))

        # How many of the first training cases are screened before.
        def screening_size(acquirer: CertifiedAcquirer&, screen: FeasibilityScreen&) -> i64 can[Abort.Panic]:
            size: i64 = min(screen.cases, acquirer.stages[0])
            size if size >= 2 else 0

        # Why a screen, if there is one, ends the decision, or null where it goes on.
        def screen_refusal(acquirer: mutable CertifiedAcquirer&, screen: mutable FeasibilityScreen&, reserved: Reservation) -> RefusalReason? error[CertificationError] can[Acquiring, Screening, AttemptLog, Memory.Allocate, Abort.Panic]:
            size: i64 = screening_size(acquirer, screen)
            if size == 0:
                null
            elif (try drawn(acquirer, size)) != size:
                RefusalReason.Short
            elif try FeasibilityScreens::screened(screen, size, acquirer.terms.tolerance, reserved.decision if reserved.logged else screen.decisions):
                try AttemptLog.refused(screen)
                RefusalReason.Contradicted
            else:
                null

        # Go through the stages, with so many training cases already drawn.
        def learned(acquirer: mutable CertifiedAcquirer&, plan: TestPlan, level: f64, screened: i64) -> Acquired error[CertificationError] can[Acquiring, Memory.Allocate, Abort.Panic]:
            for stage in 0..<acquirer.stages.count |acquirer, training: i64 = screened| -> Acquired.Refused(RefusalReason.Unlearned):
                candidates: i64 = |acquirer, training|
                    size: i64 = acquirer.stages[stage]
                    if training < size:
                        return Acquired.Refused(RefusalReason.Short) if (try drawn(acquirer, size - training)) != size - training
                        training <- size
                    try Acquiring.fit(size)
                raise CertificationError.Setting if candidates < 0
                continue if candidates == 0
                share: TestPlan = plan if candidates == 1 else try Certification::planned(acquirer.terms, try Certification::shared(level, candidates))
                return Acquired.Refused(RefusalReason.Uncertifiable) if share.most < 0
                # A later stage may learn from what a failed test drew. After the last there is none.
                most: i64 = acquirer.stages[acquirer.stages.count - 1] if stage + 1 < acquirer.stages.count else 0
                for rank in 0..<candidates |acquirer, training|:
                    continue if not (try Acquiring.build(rank))
                    tested: CandidateTest = try test(acquirer, share, training, max(most - training, 0))
                    return Acquired.Refused(RefusalReason.Short) if tested.verdict == TestVerdict.Short
                    if tested.verdict == TestVerdict.Admitted:
                        try certified(acquirer)
                        return Acquired.Admitted(stage.i64(), rank)
                    training <- training + tested.kept

        def test(acquirer: mutable CertifiedAcquirer&, plan: TestPlan, training: i64, room: i64) -> CandidateTest error[CertificationError] can[Acquiring, Abort.Panic]:
            if (try Acquiring.examine(plan, room)) is whole:
                acquirer.labels <- acquirer.labels + whole.drawn
                return whole
            try asked(acquirer, plan, training, room)

        # The test case by case. Its cases stand behind the training cases, of which there may be `room` more.
        def asked(acquirer: mutable CertifiedAcquirer&, plan: TestPlan, training: i64, room: i64) -> CandidateTest error[CertificationError] can[Acquiring, Abort.Panic]:
            state: mutable LossTest = LossTests::begun(plan.cases, plan.most, acquirer.terms.batch_limit)
            while LossTests::wanted(&state) > 0 |acquirer, state, kept: i64 = 0| -> CandidateTest{verdict: TestVerdict.Admitted, drawn: state.drawn, kept: kept}:
                passes: bool = |acquirer, state|
                    came: i64 = try drawn(acquirer, LossTests::wanted(&state))
                    return CandidateTest{verdict: TestVerdict.Short, drawn: state.drawn, kept: kept} if not LossTests::came(&state, came)
                    try batch_passes(&state, training + kept, came)
                kept <- min(room, state.drawn)
                try Acquiring.keep(training + kept)
                return CandidateTest{verdict: TestVerdict.Rejected, drawn: state.drawn, kept: kept} if not passes

        # Whether the test goes on after the cases of a batch. It ends at the error that is one too many.
        def batch_passes(state: mutable LossTest&, first: i64, count: i64) -> bool error[CertificationError] can[Acquiring]:
            for case in first..<first + count |state|:
                return false if not LossTests::noted(state, try Acquiring.right(case))
            LossTests::finished(state)
            true

        def certified(acquirer: mutable CertifiedAcquirer&) -> void error[CertificationError] can[Acquiring, Memory.Allocate, Abort.Panic]:
            name: darray[u8] = try Acquiring.name()
            if name.count > 0 and KeyTables::number(&acquirer.certified, 0, name[:]) < 0:
                _ = KeyTables::added(&acquirer.certified, 0, name[:])
