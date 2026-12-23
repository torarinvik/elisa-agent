"""
How likely a vote over routes is to be wrong or to abstain (THEORY §31.7): it does where at least half of them fail. The
sums are exact, and the result is the least double that is not below them.
"""
include "std:collections.elisa"
include "./dyadics.elisa.inc"

module VoteRisks:
    private:
        const Smallest: i64 = -1074

        # The lowest exponent among the risks, no higher than that of one.
        def base(risks: view[f64]) -> i64:
            for risk in risks |lowest: i64 = -52| -> lowest:
                if risk > 0.0:
                    exponent: i64 = Dyadics::taken_apart(risk).exponent
                    lowest <- exponent if exponent < lowest else lowest

        # A risk as a whole number of steps of two to the power of EXPONENT.
        def steps(risk: f64, exponent: i64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            return BigInt(0) if risk == 0.0
            parts: Dyadic = Dyadics::taken_apart(risk)
            BigInt(parts.digits) << (parts.exponent - exponent).u64()

        def later(left: f64, right: f64) -> bool:
            left > right

        # The least double no lower than NUMBER / DIVISOR times two to the power of EXPONENT, or one where that is less.
        def rounded_up(number: BigInt, divisor: u64, exponent: i64) -> f64 can[Abort.Panic, Memory.Allocate]:
            requires divisor > 0
            return 0.0 if number == 0.u64()
            # Behind the point stand more digits than a double has, so what is dropped decides the rounding alone.
            digits, power =
                scaled: BigInt = number << 128.u64()
                dropped: i64 =
                    length: i64 = bit_length(scaled / divisor).i64() - 53
                    length if exponent - 128 + length >= Smallest else Smallest - exponent + 128
                head: BigInt = scaled / divisor >> dropped.u64()
                (head.u64() + (0 if (head << dropped.u64()) * divisor == scaled else 1), exponent - 128 + dropped)
            value: f64 = powered(digits, power)
            value if value < 1.0 else 1.0

        # DIGITS times two to the power of POWER, which a double holds exactly.
        def powered(digits: u64, power: i64) -> f64:
            for _ in 0..<(power if power >= 0 else -power) |value: f64 = digits.f64()| -> value:
                value <- value * 2.0 if power >= 0 else value / 2.0

    public:
        # The fewest failing routes that spoil a vote.
        def threshold(routes: usize) -> usize:
            (routes + 1) / 2

        def fit(risks: view[f64]) -> bool:
            all risk in risks where risk >= 0.0 and risk <= 1.0

        # Where the routes fail independently: the sum over all choices of that many routes of their risks' product.
        def independent(risks: view[f64]) -> f64 can[Abort.Panic, Memory.Allocate]:
            requires fit(risks)
            failing: usize = threshold(risks.len)
            return 1.0 if failing == 0
            lowest: i64 = base(risks)
            whole: BigInt =
                sums: darray[BigInt] =
                    for risk in risks |sums: mutable darray[BigInt] = [BigInt(1 if size == 0 else 0) for size in 0..<(failing + 1)]| -> sums:
                        share: BigInt = steps(risk, lowest)
                        for back in 0..<failing |sums|:
                            sums[failing - back] <- sums[failing - back] + sums[failing - back - 1] * share
                sums[failing]
            rounded_up(whole, 1, failing.i64() * lowest)

        # However the routes depend on each other. With the largest risks left out, one fewer failing for each, the rest
        # must still fail so often, and Markov's inequality bounds that.
        def dependent(risks: view[f64]) -> f64 can[Abort.Panic, Memory.Allocate]:
            requires fit(risks)
            failing: usize = threshold(risks.len)
            return 1.0 if failing == 0
            lowest: i64 = base(risks)
            ordered: mutable darray[f64] = darray[f64](risks)
            sort[f64](ordered, later)
            total: BigInt = (sum + steps(risk, lowest) for risk in risks with sum: BigInt = BigInt(0))
            for left_out in 0..<failing |remaining: BigInt = total, best: BigInt = BigInt(1) << (-lowest).u64(), divisor: u64 = 1| -> rounded_up(best, divisor, lowest):
                if remaining * divisor < best * (failing - left_out).u64():
                    best <- remaining
                    divisor <- (failing - left_out).u64()
                remaining <- remaining - steps(ordered[left_out], lowest)
