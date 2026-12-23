"""
At what level a learned candidate is tested, and on how many fresh cases (THEORY §20.9, §20.18, §20.22, §45.6, §50.8).

A budget of confidence is the greatest chance that anything is ever admitted that goes wrong more often than a tolerance. It
is shared among the decisions that spend it, a decision's share among its tests, and nothing is spent twice. The plan of a
test is made before any of its cases is drawn. Every rounding is taken on the side of more cases.
"""
include "../../counting.elisa.inc"
include "../../learning/bounds.elisa.inc"
include "../sample_sizes.elisa.inc"
include "../loss_tests.elisa.inc"

error CertificationError:
    # A share outside nought to one, a size that is not positive, stages that do not rise, or an answer out of range.
    Setting
    # The share of a decision is less than any number above nought, or it needs more cases than can be counted.
    Exhausted
    # A screen was asked to spend the level of a decision again.
    Reused
    # Two cases were said to contradict each other, and then not to.
    Impure
    # The caller stopped the decision.
    Stopped

struct CertificationTerms:
    # The rate of errors that is accepted, and the chance that all decisions together admit a higher one.
    tolerance: f64
    confidence: f64
    # How many cases a test has that allows a certified number of errors, or nought for tests that allow none, whose size
    # follows from the level.
    validation_cases: i64
    # The most cases to draw at once in a test, or nought.
    batch_limit: i64
    # How many decisions there will ever be, which get equal shares, or nought where that is not known.
    known_decisions: i64

struct TestPlan:
    cases: i64
    # The most errors that still certify, or less than nought where not even none does.
    most: i64

module Certification:
    public:
        def fits(terms: CertificationTerms) -> bool:
            terms.tolerance > 0.0 and terms.tolerance < 1.0 and terms.confidence > 0.0 and terms.confidence < 1.0 and terms.validation_cases >= 0 and terms.batch_limit >= 0 and terms.known_decisions >= 0

        # The largest number no greater than an equal share of a level among so many.
        def shared(level: f64, parts: i64) -> f64 error[CertificationError] can[Memory.Allocate, Abort.Panic]:
            raise CertificationError.Setting if parts < 1
            return level if parts == 1
            digits: u8[8] = [(parts.u64() >> (8 * place.u64()) & 255).u8() for place in 0..<8]
            catch Counting::share(level, digits[:]):
                share: share
                error reason:
                    match reason:
                        CountingError.Range: raise CertificationError.Setting
                        CountingError.Underflow: raise CertificationError.Exhausted

        # What decision `index` may spend: δ / ((index + 1)(index + 2)), or an equal share where the decisions are known.
        def level_of(terms: CertificationTerms, index: i64) -> f64 error[CertificationError] can[Memory.Allocate, Abort.Panic]:
            raise CertificationError.Setting if index < 0
            return try shared(terms.confidence, terms.known_decisions) if terms.known_decisions > 0
            raise CertificationError.Exhausted if index > LastDecision
            try shared(terms.confidence, (index + 1) * (index + 2))

        # The test at a level, fixed before any case of it is drawn.
        def planned(terms: CertificationTerms, level: f64) -> TestPlan error[CertificationError] can[Abort.Panic]:
            raise CertificationError.Setting if not fits(terms) or not (level > 0.0 and level < 1.0)
            if terms.validation_cases > 0:
                TestPlan{cases: terms.validation_cases, most: certified_cutoff(terms.validation_cases, level, terms.tolerance)}
            else:
                cases: i64 = SampleSizes::required_cases(terms.tolerance, level)
                raise CertificationError.Exhausted if cases < 0
                TestPlan{cases: cases, most: 0}

    private:
        # The largest decision index whose share has a divisor below 2^63.
        const LastDecision: i64 = 3037000497
