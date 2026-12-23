"""
How many fresh cases show, by going wrong nowhere, that a loss rate is not above a tolerance, and how a budget of risk is
shared among the decisions that spend it (THEORY §43.7). Every rounding is taken on the side of more cases.
"""
include "std:elisacore_math.elisa"

module SampleSizes:
    private:
        # The largest finite binary64, the direction of upward steps from finite values.
        const LargestFinite: f64 = 1.7976931348623157e308

        # The largest decision index whose budget share has a divisor below 2^63.
        const LastDecision: i64 = 3037000497

    public:
        # The largest count that binary64 holds with all counts below it.
        const LargestCount: i64 = 9007199254740991

        # The largest positive binary64 no greater than total / parts, or -1 where there is none.
        def share(total: f64, parts: i64) -> f64:
            return -1.0 if parts < 1 or parts > LargestCount
            level: f64 =
                divisor: f64 = parts.f64()
                rounded: f64 = total / divisor
                nextafter(rounded, 0.0) if fma(rounded, divisor, -total) > 0.0 else rounded
            level if level > 0.0 else -1.0

        # Decision `index`'s budget: δ / ((index + 1)(index + 2)), rounded down, or -1.
        def decision_level(risk: f64, index: i64) -> f64:
            -1.0 if index < 0 or index > LastDecision else share(risk, (index + 1) * (index + 2))

        # The fewest cases, at least one, whose zero losses leave at most `level` chance of missing a
        # loss rate above `tolerance`: the least m with m · rate ≥ need, exactly, or -1 above the largest count.
        def required_cases(tolerance: f64, level: f64) -> i64:
            requires tolerance > 0.0 and tolerance < 1.0 and level > 0.0 and level < 1.0
            need: f64 = nextafter(-log(level), LargestFinite)
            rate: f64 = fmax(tolerance, nextafter(-log1p(-tolerance), 0.0))
            lowered: f64 =
                estimate: f64 = ceil(need / rate)
                return -1 if not (estimate < LargestCount.f64())
                estimate - 1.0 if estimate > 1.0 and fma(estimate - 1.0, rate, -need) >= 0.0 else estimate
            fmax(lowered + 1.0 if fma(lowered, rate, -need) < 0.0 else lowered, 1.0).i64()
