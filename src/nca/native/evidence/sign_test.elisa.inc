"""
The exact one-sided sign test on paired outcomes (THEORY §8). Among the cases
where two experts differ, the ones only the candidate gets right follow a
Binomial(n, 1/2) if neither is better. The chance of at least as many is a
whole number of 2^-n, so it is compared with the level without rounding.
"""
include "./dyadics.elisa.inc"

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
        # value / 2^shift rounded to the nearest integer, a tie to the even one.
        def rounded(value: BigInt&, shift: u64) -> u64 can[Abort.Panic, Memory.Allocate]:
            requires shift > 0
            whole = (value >> shift).u64()
            return whole if not value.bit(shift - 1)
            whole + (whole & 1 if value.trailing_zeros() == shift - 1 else 1)

        # digits × 2^exponent for an exponent of at most zero, which binary64 holds exactly.
        def assembled(digits: u64, exponent: i64) -> f64:
            (value * 0.5 for _ in 0..<(0 - exponent) with value: f64 = digits.f64())

        # The last place of a binary64 number just below 2^(bits - cases), never below 2^-1074.
        def unit_of(bits: u64, cases: u64) -> i64:
            unit = bits.i64() - 53 - cases.i64()
            unit if unit > -1074 else -1074

        # outcomes / 2^cases as the nearest binary64 number, a tie to the even one.
        def nearest(outcomes: BigInt&, cases: u64) -> f64 can[Abort.Panic, Memory.Allocate]:
            unit = unit_of(outcomes.bit_length(), cases)
            return assembled(outcomes.u64(), -cases.i64()) if unit + cases.i64() <= 0
            assembled(rounded(outcomes, (unit + cases.i64()).u64()), unit)

        # The sum of C(cases, k) for k below COUNT, each from the one before.
        def fewest(cases: u64, count: u64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            for index in 0..<count |sum: BigInt = BigInt(0), next: BigInt = BigInt(1)| -> sum:
                sum += next
                next *= cases - index
                next /= index + 1

        # How many of the 2^cases outcomes have at least WINS wins, summed over the shorter side.
        def favourable(wins: u64, cases: u64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            return fewest(cases, cases - wins + 1) if 2 * wins > cases
            (BigInt(1) << cases) - fewest(cases, wins)

        def above_zero(value: i64) -> u64:
            value.u64() if value > 0 else 0

        # Whether outcomes / 2^cases lies strictly below digits × 2^exponent.
        def below(outcomes: BigInt, cases: u64, level: Dyadic) -> bool can[Abort.Panic, Memory.Allocate]:
            (outcomes << above_zero(0 - level.exponent - cases.i64())) < (BigInt(level.digits) << above_zero(level.exponent + cases.i64()))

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
            SignTest{accepted: below(outcomes, cases, Dyadics::taken_apart(level)), chance: chance}
