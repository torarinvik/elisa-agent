"""
Decisions from the outcomes of experts: whether a challenger replaces an
incumbent (THEORY §30), whether reported risks are refuted (§35), and what a
verifier makes of an answer's risk (§41). Outcomes are flags, one byte a case.
"""
include "../learning/bounds.elisa.inc"
include "./sign_test.elisa.inc"

error EvidenceError:
    # The arrays do not belong together.
    Shape
    # A level or a risk is not a probability.
    Setting

# The challenger to promote, if any.
struct Promoted:
    challenger: usize?
    counts: PairedCounts
    chance: f64
    # The level each challenger was tested at: its share of the family's.
    level: f64

struct RiskAudit:
    failures: u64
    # The sum of the reported risks.
    reported: f64
    # A bound on the chance of at least as many failures if the reports hold.
    chance: f64

struct VerifierRates:
    # Upper bounds on accepting a wrong answer, and on rejecting a right one.
    miss: f64
    false_reject: f64

module EvidenceDecisions:
    private:
        # Below this a level's share of a family is not divided exactly.
        const LeastLevel: f64 = 1.0e-280

        def finite(value: f64) -> bool:
            value - value == 0.0

        def probability(value: f64) -> bool:
            value >= 0.0 and value <= 1.0

        def set(flags: view[u8]) -> u64:
            (count + 1 for flag in flags if flag != 0 with count: u64 = 0)

        # The sum as Python's `sum` gives it: what rounding drops is kept and added last.
        def total(values: view[f64]) -> f64:
            sum = (step(sum, value) for value in values with sum: (whole: f64, dropped: f64) = (0.0, 0.0))
            sum.whole + sum.dropped if finite(sum.dropped) else sum.whole

        def step(sum: (whole: f64, dropped: f64), value: f64) -> (whole: f64, dropped: f64):
            next = sum.whole + value
            larger = sum.whole if fabs(sum.whole) >= fabs(value) else value
            smaller = value if fabs(sum.whole) >= fabs(value) else sum.whole
            (next, sum.dropped + ((larger - next) + smaller))

        # The chance of COUNT failures or more if each report bounds its own case's risk, independently of the others.
        def independent_chance(reports: view[f64], count: u64) -> f64 can[Memory.Allocate, Abort.Panic]:
            kept: darray[f64] = [0.0 if report == 1.0 else nextafter(1.0 - report, 1.0) for report in reports]
            poisson_binomial_upper(reports, kept[:], count.i64())

        # The same without independence, by Markov's inequality.
        def dependent_chance(reported: f64, count: u64) -> f64:
            return 1.0 if count == 0 or reported >= count.f64()
            reported / count.f64()

        def failure_rate(failures: u64, cases: u64, level: f64) -> f64:
            1.0 if failures >= cases else clopper_upper(failures.i64(), cases.i64(), level)

    public:
        # Whether paired outcomes favour the candidate at this level.
        def sign_test(current: view[u8], candidate: view[u8], level: f64) -> (counts: PairedCounts, test: SignTest) error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if current.len != candidate.len
            raise EvidenceError.Setting if not (level > 0.0 and level < 1.0)
            counts = SignTests::counted(current, candidate)
            (counts, SignTests::decided(counts, level))

        # The challenger with the smallest chance among those the evidence supports, each tested at its share of
        # LEVEL. FOUND holds one challenger's outcomes after another's. The first of equals wins.
        def promotion(incumbent: view[u8], found: view[u8], level: f64) -> Promoted error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if incumbent.len == 0 or found.len == 0 or found.len % incumbent.len != 0
            raise EvidenceError.Setting if not (level >= LeastLevel and level < 1.0)
            share = audit_share(level, (found.len / incumbent.len).i64())
            for index in 0..<found.len / incumbent.len |best: mutable Promoted = Promoted{challenger: null, counts: PairedCounts{wins: 0, losses: 0}, chance: 1.0, level: share}| -> best:
                tested = try sign_test(incumbent, found[index * incumbent.len:(index + 1) * incumbent.len], share)
                if tested.test.accepted and (best.challenger == null or tested.test.chance < best.chance):
                    best <- Promoted{challenger: index, counts: tested.counts, chance: tested.test.chance, level: share}

        # The promoted challenger's place, or -1 for none, for callers without optional values.
        def place_of(best: Promoted) -> i64:
            challenger = get best.challenger else return -1
            challenger.i64()

        # Compare reported risks with the failures that followed.
        def audit(reports: view[f64], failures: view[u8], independent: bool) -> RiskAudit error[EvidenceError] can[Memory.Allocate, Abort.Panic]:
            raise EvidenceError.Shape if reports.len != failures.len
            raise EvidenceError.Setting if any report in reports where not probability(report)
            count = set(failures)
            reported = total(reports)
            RiskAudit{failures: count, reported: reported, chance: independent_chance(reports, count) if independent else dependent_chance(reported, count)}

        # An upper bound on an expert's failure rate, wrong with at most this chance.
        def failure_bound(outcomes: view[u8], level: f64) -> f64 error[EvidenceError]:
            raise EvidenceError.Setting if not (level > 0.0 and level < 1.0)
            failure_rate(outcomes.len.u64() - set(outcomes), outcomes.len.u64(), level)

        # How often a verifier errs, from its verdicts on answers known to be right or wrong. Both bounds hold
        # together but for a chance of LEVEL.
        def verifier_rates(accepted: view[u8], correct: view[u8], level: f64) -> VerifierRates error[EvidenceError]:
            raise EvidenceError.Shape if accepted.len != correct.len
            raise EvidenceError.Setting if not (level / 2.0 > 0.0 and level / 2.0 < 1.0)
            missed = (count + 1 for index in 0..<correct.len if correct[index] == 0 and accepted[index] != 0 with count: u64 = 0)
            refused = (count + 1 for index in 0..<correct.len if correct[index] != 0 and accepted[index] == 0 with count: u64 = 0)
            VerifierRates{
                miss: failure_rate(missed, correct.len.u64() - set(correct), level / 2.0),
                false_reject: failure_rate(refused, set(correct), level / 2.0)
            }

        # A bound on an accepted answer's risk, given the risk it had before (Theorem 41.1).
        def verified_risk(risk: f64, rates: VerifierRates) -> f64:
            return 0.0 if rates.miss == 0.0
            return 1.0 if risk >= 1.0 or rates.false_reject >= 1.0
            bound = rates.miss * risk / ((1.0 - risk) * (1.0 - rates.false_reject))
            bound if bound < 1.0 else 1.0
