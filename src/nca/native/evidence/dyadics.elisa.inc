# Exact arithmetic on binary64 numbers, each an integer times a power of two.
include "std:elisacore_bigint.elisa"

struct Dyadic:
    digits: u64
    exponent: i64

module Dyadics:
    private:
        # The digits of left × right, and its exponent.
        def product(left: Dyadic, right: Dyadic) -> (digits: BigInt, exponent: i64) can[Abort.Panic, Memory.Allocate]:
            (bigint_from_u64(left.digits) * bigint_from_u64(right.digits), left.exponent + right.exponent)

        def above_zero(value: i64) -> u64:
            value.u64() if value > 0 else 0

    public:
        # A positive finite number, taken apart exactly.
        def taken_apart(value: f64) -> Dyadic:
            requires value > 0.0 and value - value == 0.0
            for _ in 0..<1200 |scaled: mutable f64 = value, exponent: mutable i64 = 0| -> Dyadic{digits: scaled.u64(), exponent: exponent}:
                break if scaled >= 4503599627370496.0 and scaled < 9007199254740992.0
                scaled, exponent <- (scaled * 2.0, exponent - 1) if scaled < 4503599627370496.0 else (scaled / 2.0, exponent + 1)

        # value × 2^shift.
        def raised(value: BigInt, shift: u64) -> BigInt can[Abort.Panic, Memory.Allocate]:
            limb_size: BigInt = bigint_from_u64(1 << 32.u64()) * bigint_from_u64(1 << 32.u64())
            (raised * limb_size for _ in 0..<shift / 64 with raised: BigInt = value * bigint_from_u64(1 << (shift % 64)))

        # Whether first/second is above third/fourth, exactly. First and third are finite and not negative, second and
        # fourth finite and positive.
        def ratio_above(first: f64, second: f64, third: f64, fourth: f64) -> bool can[Abort.Panic, Memory.Allocate]:
            requires first >= 0.0 and second > 0.0 and third >= 0.0 and fourth > 0.0
            return first > third if second == fourth or first == 0.0 or third == 0.0
            left = product(taken_apart(first), taken_apart(fourth))
            right = product(taken_apart(third), taken_apart(second))
            raised(right.digits, above_zero(right.exponent - left.exponent)) < raised(left.digits, above_zero(left.exponent - right.exponent))
