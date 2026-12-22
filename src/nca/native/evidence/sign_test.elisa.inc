"""
The exact one-sided sign test on paired outcomes (THEORY §8). Among the cases
where two experts differ, the ones only the candidate gets right follow a
Binomial(n, 1/2) if neither is better. The chance of at least as many is a
whole number of 2^-n, so it is compared with the level without rounding.
"""
include "std:elisacore_bigint.elisa"

struct PairedCounts:
    # Cases only the candidate got right, and only the current one.
    wins: u64
    losses: u64

struct SignTest:
    accepted: bool
    # The chance as the nearest binary64 number. It may be zero where the exact one is not.
    chance: f64

module SignTests:
    private:
        # An integer times a power of two: a binary64 number, or a chance.
        struct Dyadic:
            digits: u64
            exponent: i64

        # A positive finite number, taken apart exactly.
        def taken_apart(value: f64) -> Dyadic:
            for _ in 0..<1200 |scaled: mutable f64 = value, exponent: mutable i64 = 0| -> Dyadic{digits: scaled.u64(), exponent: exponent}:
                break if scaled >= 4503599627370496.0 and scaled < 9007199254740992.0
                scaled, exponent <- (scaled * 2.0, exponent - 1) if scaled < 4503599627370496.0 else (scaled / 2.0, exponent + 1)

        # value × 2^shift.
        def raised(value: BigInt, shift: u64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            limb_size: BigInt = bigint_from_u64(1 << 32.u64()) * bigint_from_u64(1 << 32.u64())
            (raised * limb_size for _ in 0..<shift / 64 with raised: BigInt = value * bigint_from_u64(1 << (shift % 64)))

        def bit_length(value: BigInt&) -> u64 can[Abort.Panic]:
            return 0 if bigint_is_zero(value)
            64 * value.limbs.count.u64() - bigint_leading_zero_bits(value.limbs[value.limbs.count - 1])

        def limb_of(value: BigInt&, index: u64) -> u64 can[Abort.Panic]:
            value.limbs[index.usize()] if index < value.limbs.count.u64() else 0

        # value / 2^shift without what falls below one. The result fits 64 bits.
        def lowered(value: BigInt&, shift: u64) -> u64 can[Abort.Panic]:
            return limb_of(value, shift / 64) if shift % 64 == 0
            (limb_of(value, shift / 64) >> (shift % 64)) | (limb_of(value, shift / 64 + 1) << (64 - shift % 64))

        # Whether any of the lowest PLACES bits is set.
        def any_below(value: BigInt&, places: u64) -> bool can[Abort.Panic]:
            return true if limb_of(value, places / 64) & ((1 << (places % 64)) - 1) != 0
            any index in 0..<places / 64 where limb_of(value, index) != 0

        # value / 2^shift rounded to the nearest integer, a tie to the even one.
        def rounded(value: BigInt&, shift: u64) -> u64 can[Abort.Panic]:
            requires shift > 0
            whole = lowered(value, shift)
            return whole if lowered(value, shift - 1) & 1 == 0
            whole + 1 if any_below(value, shift - 1) else whole + (whole & 1)

        # digits × 2^exponent for an exponent of at most zero, which binary64 holds exactly.
        def assembled(digits: u64, exponent: i64) -> f64:
            (value * 0.5 for _ in 0..<(0 - exponent) with value: f64 = digits.f64())

        # The last place of a binary64 number just below 2^(bits - cases), never below 2^-1074.
        def unit_of(bits: u64, cases: u64) -> i64:
            unit = bits.i64() - 53 - cases.i64()
            unit if unit > -1074 else -1074

        # outcomes / 2^cases as the nearest binary64 number, a tie to the even one.
        def nearest(outcomes: BigInt&, cases: u64) -> f64 can[Abort.Panic]:
            unit = unit_of(bit_length(outcomes), cases)
            return assembled(bigint_low_u64(outcomes), -cases.i64()) if unit + cases.i64() <= 0
            assembled(rounded(outcomes, (unit + cases.i64()).u64()), unit)

        # The sum of C(cases, k) for k below COUNT, each from the one before. It works in place, where operators
        # would keep every number on the way until it returns.
        def fewest(cases: u64, count: u64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            for index in 0..<count |sum: mutable BigInt = bigint_zero(), next: mutable BigInt = bigint_from_u64(1)| -> sum:
                _ = |sum, next|
                    bigint_add_assign(&sum, &next)
                    bigint_mul_small_assign(&next, cases - index)
                    _ = bigint_divmod_small_assign(&next, index + 1)

        # How many of the 2^cases outcomes have at least WINS wins, summed over the shorter side.
        def favourable(wins: u64, cases: u64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            return fewest(cases, cases - wins + 1) if 2 * wins > cases
            raised(bigint_from_u64(1), cases) - fewest(cases, wins)

        def above_zero(value: i64) -> u64:
            value.u64() if value > 0 else 0

        # Whether outcomes / 2^cases lies strictly below digits × 2^exponent.
        def below(outcomes: BigInt, cases: u64, level: Dyadic) -> bool can[Abort.Panic, Memory.Allocate]:
            raised(outcomes, above_zero(0 - level.exponent - cases.i64())) < raised(bigint_from_u64(level.digits), above_zero(level.exponent + cases.i64()))

    public:
        def counted(current: view[u8], candidate: view[u8]) -> PairedCounts can[Abort.Panic]:
            requires current.len == candidate.len
            PairedCounts{
                wins: (count + 1 for index in 0..<current.len if current[index] == 0 and candidate[index] != 0 with count: u64 = 0),
                losses: (count + 1 for index in 0..<current.len if current[index] != 0 and candidate[index] == 0 with count: u64 = 0)
            }

        # Whether the counts favour the candidate at a level in (0, 1).
        def decided(counts: PairedCounts, level: f64) -> SignTest can[Abort.Panic, Memory.Allocate]:
            requires level > 0.0 and level < 1.0
            cases = counts.wins + counts.losses
            outcomes: BigInt = favourable(counts.wins, cases)
            chance = nearest(&outcomes, cases)
            SignTest{accepted: below(outcomes, cases, taken_apart(level)), chance: chance}
