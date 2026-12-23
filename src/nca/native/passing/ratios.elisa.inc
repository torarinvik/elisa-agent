"""Exact ratios of integers."""
error RatioError:
    # A number is outside what it may be.
    Outside
    # A ratio in its lowest terms does not fit 64-bit integers.
    Large

# In its lowest terms, `under` above 0.
struct Ratio:
    over: i64
    under: i64

module Ratios:
    private:
        const Most: i64 = 9223372036854775807

        def common(first: i64, second: i64) -> i64:
            while rest != 0 |held: i64 = first, rest: i64 = second| -> held:
                next: i64 = held % rest
                held <- rest
                rest <- next

        # The product of two integers from 0 on.
        def product(first: i64, second: i64) -> i64 error[RatioError]:
            raise RatioError.Large if second > 0 and first > Most / second
            first * second

        def size(value: i64) -> i64 error[RatioError]:
            raise RatioError.Large if value < -Most
            value if value >= 0 else -value

    public:
        def reduced(over: i64, under: i64) -> Ratio error[RatioError]:
            raise RatioError.Outside if under <= 0
            shared: i64 = common(try size(over), under)
            Ratio{over: over / shared, under: under / shared}

        # One ratio over another above 0, both in their lowest terms.
        def divided(ratio: Ratio, by: Ratio) -> Ratio error[RatioError]:
            raise RatioError.Outside if by.over <= 0
            overs: i64 = common(try size(ratio.over), by.over)
            unders: i64 = common(ratio.under, by.under)
            over: i64 = try product((try size(ratio.over)) / overs, by.under / unders)
            Ratio{over: over if ratio.over >= 0 else -over, under: try product(ratio.under / unders, by.over / overs)}
