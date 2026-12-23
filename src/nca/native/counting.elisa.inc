"""
Shares of a chance of error, and chances of counts of independent events, over the whole range of their arguments. Bounds
are rounded towards safety: a share is never above its quotient, a bound on a chance never below the chance.
"""
include "./evidence/decisions.elisa.inc"

extern ldexp(value: f64, exponent: i32) -> f64
extern ilogb(value: f64) -> i32
extern lgamma(value: f64) -> f64
extern log1p(value: f64) -> f64

error CountingError:
    # A number of cases, events or parts, a level or a rate is out of its range.
    Range
    # The share is less than any number above nought.
    Underflow

module Counting:
    private:
        const LeastExponent: i32 = -1074

        # The integer `total * 2 ** -exponent`, and the exponent.
        def parts(total: f64) -> (integer: u64, exponent: i32):
            exponent: i32 = LeastExponent if ilogb(total) - 52 < LeastExponent else ilogb(total) - 52
            (integer: ldexp(total, -exponent).u64(), exponent: exponent)

        def small(digits: view[u8]) -> i64:
            (number * 256 + digits[digits.len - 1 - place].i64() for place in 0..<digits.len with number: i64 = 0)

        # Twice a number and a bit more, in digits to the base 256.
        def doubled(digits: mutable darray[u64]&, bit: u64) -> void can[Abort.Panic]:
            for place in 0..<digits.count |digits, carried: u64 = bit|:
                carried <- |digits|
                    number: u64 = digits[place] * 2 + carried
                    digits[place] <- number % 256
                    number / 256

        # Takes a number away where it is not the greater one, and answers whether it did.
        def reduced(digits: mutable darray[u64]&, less: view[u8]) -> bool can[Abort.Panic]:
            for back in 1..=digits.count:
                own: u64 = digits[digits.count - back]
                other: u64 = less[digits.count - back].u64() if digits.count - back < less.len else 0
                break if own > other
                return false if own < other
            for place in 0..<digits.count |digits, borrowed: u64 = 0| -> true:
                other: u64 = borrowed + (less[place].u64() if place < less.len else 0)
                borrowed <- 1 if digits[place] < other else 0
                digits[place] <- digits[place] + borrowed * 256 - other

        def clipped(chances: view[f64]) -> darray[f64] can[Memory.Allocate]:
            [0.0 if chance < 0.0 else (1.0 if chance > 1.0 else chance) for chance in chances]

        def unknown(chances: view[f64]) -> bool:
            any chance in chances where chance != chance

    public:
        # The largest number no greater than an equal share of a total below one among so many. The count has no greatest:
        # it comes as its digits to the base 256, the lowest first.
        def share(total: f64, audits: view[u8]) -> f64 error[CountingError] can[Memory.Allocate, Abort.Panic]:
            raise CountingError.Range if not (total > 0.0 and total < 1.0) or not (any digit in audits where digit != 0)
            return audit_share(total, small(audits)) if total >= 1.0e-280 and audits.len <= 6
            quotient, scale =
                whole = parts(total)
                # The division goes bit by bit through the integer, and on while there is room in a number.
                while place >= 0 or (quotient < 4503599627370496 and scale > LeastExponent) |quotient: u64 = 0, scale: i32 = whole.exponent, place: i64 = 52, rest: darray[u64] = [0 for _ in 0..<(audits.len + 1)]| -> (quotient, scale):
                    doubled(rest, (whole.integer >> place.u64()) & 1 if place >= 0 else 0)
                    scale <- scale - 1 if place < 0 else scale
                    place <- place - 1
                    quotient <- quotient * 2 + (1 if reduced(rest, audits) else 0)
            raise CountingError.Underflow if quotient == 0
            ldexp(quotient.f64(), scale)

        # The chance of at most COUNT among CASES events of one chance, to rounding.
        def most(count: i64, cases: i64, chance: f64) -> f64 error[CountingError] can[Memory.Allocate, Abort.Panic]:
            raise CountingError.Range if cases < 0
            return 0.0 if count < 0
            return 1.0 if count >= cases or chance <= 0.0
            return 0.0 if chance >= 1.0
            terms: darray[f64] =
                all_cases: f64 = lgamma((cases + 1).f64())
                [exp(all_cases - lgamma((happened + 1).f64()) - lgamma((cases - happened + 1).f64()) + happened.f64() * log(chance) + (cases - happened).f64() * log1p(-chance)) for happened in 0..<(count + 1)]
            CompensatedSums::total(terms[:])

        # How likely OBSERVED or more, and OBSERVED or fewer, of independent events are, each chance held within 0 and 1.
        def tails(observed: i64, chances: view[f64]) -> CountTails can[Memory.Allocate, Abort.Panic]:
            if observed >= 0 and observed <= chances.len.i64() and unknown(chances):
                return CountTails{least: 0.0 / 0.0, most: 0.0 / 0.0, bound: 0.0 / 0.0}
            held: darray[f64] = clipped(chances)
            Statistics::tails(observed, held[:])

        # A bound from above on the chance of OBSERVED or more events, whose chances lie between LOW and HIGH.
        def above(observed: i64, low: view[f64], high: view[f64]) -> f64 error[CountingError] can[Memory.Allocate, Abort.Panic]:
            raise CountingError.Range if low.len != high.len
            return 0.0 / 0.0 if unknown(low) or unknown(high)
            return 1.0 if observed <= 0
            return 0.0 if observed > low.len.i64()
            others: darray[f64] = [0.0 if chance >= 1.0 else (1.0 if chance <= 0.0 else nextafter(1.0 - chance, 1.0)) for chance in low]
            held: darray[f64] = clipped(high)
            poisson_binomial_upper(held[:], others[:], observed)

        # Whether the most failures that a level allows for, given COUNT among CASES, is proved to lie above a rate.
        def exceeds(count: i64, cases: i64, level: f64, threshold: f64) -> bool error[CountingError]:
            raise CountingError.Range if count < 0 or count > cases or not (level > 0.0 and level < 1.0)
            return threshold < 1.0 if threshold < 0.0 or (count == cases and threshold < 1.0)
            return false if not (threshold < 1.0)
            # More than COUNT failures are as likely as less than the rest of successes, whose rate is rounded down.
            more: f64 = binomial_cdf_upper(cases - count - 1, cases, nextafter(1.0 - threshold, 0.0))
            more < 1.0 and nextafter(1.0 - more, 0.0) > level

        # Whether it is proved to lie at or below a rate.
        def within(count: i64, cases: i64, level: f64, threshold: f64) -> bool error[CountingError]:
            raise CountingError.Range if count < 0 or count > cases or not (level > 0.0 and level < 1.0)
            return threshold >= 1.0 if not (threshold > 0.0 and threshold < 1.0) or count == cases
            binomial_cdf_upper(count, cases, threshold) < level
