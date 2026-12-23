# How many contradictions among fresh cases refute every fixed rule (THEORY §20.16).
include "./sign_test.elisa.inc"

extend SignTests:
    public:
        # The least r with C(cases, r) × tolerance^r at most confidence / ((index + 1)(index + 2)), decided
        # exactly, or -1 where no r up to half the cases has it (THEORY §20.16).
        def contradictions_needed(cases: u64, tolerance: f64, confidence: f64, index: u64) -> i64 can[Abort.Panic, Memory.Allocate]:
            requires tolerance > 0.0 and tolerance < 1.0 and confidence > 0.0 and confidence < 1.0
            for count in 1.u64()..<cases / 2 + 1 |term: BigInt = BigInt(1), needed: i64 = -1| -> needed:
                term *= cases - count + 1
                term /= count
                scaled: BigInt = pow(BigInt(Dyadics::taken_apart(tolerance).digits), count) * term
                if not (level_above(Dyadics::taken_apart(confidence), Dyadics::taken_apart(tolerance).exponent * count.i64()) < shared(scaled, Dyadics::taken_apart(tolerance).exponent * count.i64() - Dyadics::taken_apart(confidence).exponent, index)):
                    needed <- count.i64()
                    break

    private:
        # The two sides of the comparison, both times the same power of two.
        def level_above(level: Dyadic, exponent: i64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            BigInt(level.digits) << above_zero(level.exponent - exponent)

        def shared(term: BigInt, exponent: i64, index: u64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            (term * (index + 1) * (index + 2)) << above_zero(exponent)
