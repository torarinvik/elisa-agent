"""
An acquirer and a screen as bytes, to be kept and opened again (THEORY §20.9). They hold which levels are spent, so open the
form that was saved last and only once: a budget that is opened twice, or from an older form, is spent twice. Where that
cannot be ruled out keep an `AcquisitionHistory`.
"""
include "./acquisition.elisa.inc"
include "../../learning/learner_bytes.elisa.inc"

module AcquirerImages:
    public:
        def saved(acquirer: CertifiedAcquirer&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            named: darray[u8] =
                body: darray[u8] =
                    head: i64[9] = [AcquirerFormat, learner_number_bits(acquirer.terms.tolerance).i64(), learner_number_bits(acquirer.terms.confidence).i64(), acquirer.terms.validation_cases, acquirer.terms.batch_limit, acquirer.terms.known_decisions, acquirer.decisions, acquirer.labels, acquirer.known]
                    LearnerBytes::with_numbers(LearnerBytes::with_numbers([], head[:]), acquirer.stages[:])
                for row in 0..<acquirer.certified.rows.count.i64() |named: darray[u8] = LearnerBytes::with_number(body, acquirer.certified.count.i64())| -> named:
                    named <- LearnerBytes::with_flags(named, KeyTables::key(&acquirer.certified, row))
            LearnerBytes::sealed(named)

        def restored(image: view[u8]) -> CertifiedAcquirer error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            acquirer, place = try unnamed(LearnerBytes::body(image))
            try with_names(acquirer, LearnerBytes::body(image), place)

        # A screen without what its last screening found.
        def screen_saved(screen: FeasibilityScreen&) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            head: i64[5] = [ScreenFormat, screen.cases, learner_number_bits(screen.confidence).i64(), screen.decisions, screen.rejections]
            LearnerBytes::sealed(LearnerBytes::with_numbers([], head[:]))

        def screen_restored(image: view[u8]) -> FeasibilityScreen error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            raise SavedLearnerError.Damaged if not LearnerBytes::undamaged(image)
            read: (head: darray[i64], place: usize) = try numbers_from(LearnerBytes::body(image), 0)
            raise SavedLearnerError.Damaged if read.place != LearnerBytes::body(image).len or read.head.count != 5 or read.head[0] != ScreenFormat or read.head[3] < 0 or read.head[4] < 0
            raise SavedLearnerError.Damaged if not FeasibilityScreens::fits(read.head[1], learner_number(read.head[2].u64()))
            FeasibilityScreen{cases: read.head[1], confidence: learner_number(read.head[2].u64()), decisions: read.head[3], rejections: read.head[4], last: FeasibilityScreens::nothing()}

    private:
        # "ACQUIRE" and "SCREENS", each with the format's number.
        const AcquirerFormat: i64 = 0x0145524955514341
        const ScreenFormat: i64 = 0x01534E4545524353

        # A table of numbers, and where what is behind it begins.
        def numbers_from(body: view[u8], first: usize) -> (head: darray[i64], place: usize) error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            place: mutable usize = first
            numbers: darray[i64] = try LearnerBytes::numbers_at(body, &place)
            (numbers, place)

        # An acquirer that has certified nothing yet, and where its names begin.
        def unnamed(body: view[u8]) -> (acquirer: CertifiedAcquirer, place: usize) error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            read: (head: darray[i64], place: usize) = try numbers_from(body, 0)
            raise SavedLearnerError.Damaged if read.head.count != 9 or read.head[0] != AcquirerFormat or any number in read.head[6:9] where number < 0
            terms: CertificationTerms = CertificationTerms{tolerance: learner_number(read.head[1].u64()), confidence: learner_number(read.head[2].u64()), validation_cases: read.head[3], batch_limit: read.head[4], known_decisions: read.head[5]}
            stages: (head: darray[i64], place: usize) = try numbers_from(body, read.place)
            raise SavedLearnerError.Damaged if not CertifiedAcquirers::fits(terms, stages.head[:])
            (CertifiedAcquirer{terms: terms, stages: stages.head, decisions: read.head[6], labels: read.head[7], known: read.head[8], certified: KeyTables::empty()}, stages.place)

        # The acquirer with the names that the rest of the image holds.
        def with_names(acquirer: mutable CertifiedAcquirer, body: view[u8], first: usize) -> CertifiedAcquirer error[SavedLearnerError] can[Memory.Allocate, Abort.Panic]:
            _ = |acquirer|
                place: mutable usize = first
                for _ in 0..<try LearnerBytes::number_at(body, &place) |acquirer, place|:
                    name: darray[u8] = try LearnerBytes::flags_at(body, &place)
                    raise SavedLearnerError.Damaged if name.count == 0 or KeyTables::number(&acquirer.certified, 0, name[:]) >= 0
                    _ = KeyTables::added(&acquirer.certified, 0, name[:])
                raise SavedLearnerError.Damaged if place != body.len
            acquirer
