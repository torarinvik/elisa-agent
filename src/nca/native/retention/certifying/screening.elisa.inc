"""
Whether any fixed rule can answer a contract at all, told from a few fresh cases before anything is fitted (THEORY §20.16,
§43.8). Two cases with the same input whose labels no single answer can serve are a contradiction, and every rule errs on one
of them. Where there are more of them, no case counted twice, than chance allows a rule that is good enough, the contract is
refused. A screen has a budget of its own for refusing wrongly. That it refuses nothing does not say that anything can be
learned.
"""
include "./certification.elisa.inc"
include "../pairing.elisa.inc"
include "../../evidence/contradictions.elisa.inc"

effect Screening:
    # The number of a case's input: alike for equal inputs, apart for others, and none above the number of the case. The
    # number of the first case with that input is one.
    def kind(case: i64) -> i64 error[CertificationError]
    # Whether no single answer is right for the labels of both cases.
    def apart(earlier: i64, later: i64) -> bool error[CertificationError]

# Without a screen.
handler static Unscreened() for Screening:
    def kind(case: i64) -> i64 error[CertificationError]:
        case

    def apart(earlier: i64, later: i64) -> bool error[CertificationError]:
        false

struct FeasibilityScreen:
    # The most cases of a screening, or nought for none.
    cases: i64
    # The chance that any screening ever refuses a contract that a good enough rule serves.
    confidence: f64
    # The index of the next decision, and how many contracts were refused.
    decisions: mutable i64
    rejections: mutable i64
    last: mutable ScreenResult

struct ScreenResult:
    # How many cases were screened, for which decision, and how many contradictions refuse, or -1 where none can.
    cases: mutable i64
    decision: mutable i64
    threshold: mutable i64
    # The two cases of each contradiction, one after another.
    pairs: mutable darray[i64]

module FeasibilityScreens:
    public:
        def none() -> FeasibilityScreen:
            FeasibilityScreen{cases: 0, confidence: 0.5, decisions: 0, rejections: 0, last: nothing()}

        # The result of no screening.
        def nothing() -> ScreenResult:
            ScreenResult{cases: 0, decision: 0, threshold: -1, pairs: []}

        def opened(cases: i64, confidence: f64) -> FeasibilityScreen error[CertificationError]:
            raise CertificationError.Setting if not fits(cases, confidence)
            FeasibilityScreen{cases: cases, confidence: confidence, decisions: 0, rejections: 0, last: nothing()}

        def fits(cases: i64, confidence: f64) -> bool:
            cases >= 2 and confidence > 0.0 and confidence < 1.0

        def refuses(result: ScreenResult&) -> bool:
            result.threshold >= 0 and (result.pairs.count / 2).i64() >= result.threshold

        # Whether the first cases of the caller refuse what they are cases of. Their number is chosen before any is seen, and
        # `decision` was not screened for before; it may skip some.
        def screened(screen: mutable FeasibilityScreen&, cases: i64, tolerance: f64, decision: i64) -> bool error[CertificationError] can[Screening, Memory.Allocate, Abort.Panic]:
            raise CertificationError.Setting if cases < 2 or cases > screen.cases or not (tolerance > 0.0 and tolerance < 1.0)
            raise CertificationError.Reused if decision < screen.decisions
            screen.decisions <- decision + 1
            screen.last.cases <- cases
            screen.last.decision <- decision
            screen.last.threshold <- SignTests::contradictions_needed(cases.u64(), tolerance, screen.confidence, decision.u64())
            screen.last.pairs.resize(0)
            screen.last.pairs.extend((try contradictions(cases))[:])
            refused: bool = refuses(&screen.last)
            screen.rejections <- screen.rejections + (1 if refused else 0)
            refused

        # What a screening may spend, δ / ((decision + 1)(decision + 2)), as an exact fraction in lowest terms such as `1/40`.
        def level_text(confidence: f64, decision: i64) -> darray[u8] can[Memory.Allocate, Abort.Panic]:
            requires confidence > 0.0 and confidence < 1.0 and decision >= 0
            above, below =
                digits, parts =
                    part: Dyadic = Dyadics::taken_apart(confidence)
                    # A chance below one has an exponent below nought.
                    (BigInt(part.digits), (BigInt(decision.u64() + 1) * (decision.u64() + 2)) << (-part.exponent).u64())
                divisor: BigInt = gcd(digits, parts)
                (digits / divisor, parts / divisor)
            text(above).push('/').extend(text(below)[:])

    private:
        # Pairs of the first cases that contradict each other, no case in two of them, and none left that could be paired.
        def contradictions(cases: i64) -> darray[i64] error[CertificationError] can[Screening, Memory.Allocate, Abort.Panic]:
            pairing: mutable Pairing =
                kinds: darray[i64] = [try Screening.kind(case) for case in 0..<cases]
                raise CertificationError.Setting if any case, kind in kinds.enumerate() where kind < 0 or kind > case.i64()
                Pairings::begun(kinds[:])
            Pairings::told(&pairing, false)
            while not Pairings::finished(&pairing) |pairing|:
                contradicts: bool = try Screening.apart(pairing.other, pairing.case)
                Pairings::told(&pairing, contradicts)
            # The pairs are what a refusal rests on, so each is asked about again.
            for pair in 0..<pairing.pairs.count / 2:
                raise CertificationError.Impure if not (try Screening.apart(pairing.pairs[2 * pair], pairing.pairs[2 * pair + 1]))
            pairing.pairs.clone()
