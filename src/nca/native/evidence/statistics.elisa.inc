# Intervals for reported rates and for paired differences, and the tails of counts under predicted chances.
struct Interval:
    low: f64
    high: f64

struct PairedDifference:
    mean: f64
    interval: Interval

# The chances of at least and of at most so many events, and an upper bound on the first that rounding cannot undercut.
struct CountTails:
    least: f64
    most: f64
    bound: f64

module CompensatedSums:
    private:
        def finite(value: f64) -> bool:
            value - value == 0.0

        def step(sum: (whole: f64, dropped: f64), value: f64) -> (whole: f64, dropped: f64):
            next = sum.whole + value
            larger = sum.whole if fabs(sum.whole) >= fabs(value) else value
            smaller = value if fabs(sum.whole) >= fabs(value) else sum.whole
            (next, sum.dropped + ((larger - next) + smaller))

    public:
        # The sum as Python's `sum` gives it: what rounding drops is kept and added last.
        def total(values: view[f64]) -> f64:
            sum = (step(sum, value) for value in values with sum: (whole: f64, dropped: f64) = (0.0, 0.0))
            sum.whole + sum.dropped if finite(sum.dropped) else sum.whole

module Statistics:
    private:
        # The difference of one pair of flags, the second less the first.
        def difference(first: u8, second: u8) -> f64:
            (1.0 if second != 0 else 0.0) - (1.0 if first != 0 else 0.0)

        def capped(chance: f64) -> f64:
            1.0 if chance > 1.0 else chance

        def variance(first: view[u8], second: view[u8], mean: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
            squares: darray[f64] = [(difference(value, second[place]) - mean) * (difference(value, second[place]) - mean) for place, value in first.enumerate()]
            CompensatedSums::total(squares[:]) / (first.len - 1).f64()

        # A chance's complement, rounded up.
        def complement(chance: f64) -> f64:
            0.0 if chance == 1.0 else nextafter(1.0 - chance, 1.0)

    public:
        # Wilson's score interval for SUCCESSES among COUNT cases, DEVIATIONS standard deviations to each side.
        def wilson(successes: u64, count: u64, deviations: f64) -> Interval:
            requires successes <= count and deviations >= 0.0
            return Interval{low: 0.0, high: 1.0} if count == 0
            center, half =
                rate: f64 = successes.f64() / count.f64()
                square: f64 = deviations * deviations
                denominator: f64 = 1.0 + square / count.f64()
                (
                    (rate + square / (2.0 * count.f64())) / denominator,
                    deviations * sqrt(rate * (1.0 - rate) / count.f64() + square / (4.0 * count.f64() * count.f64())) / denominator
                )
            Interval{low: center - half if center > half else 0.0, high: center + half if center + half < 1.0 else 1.0}

        # The mean of the second outcomes less the first of the same cases, with a normal approximation's interval.
        def paired(first: view[u8], second: view[u8], deviations: f64) -> PairedDifference can[Memory.Allocate, Abort.Panic]:
            requires first.len == second.len and first.len >= 2 and deviations >= 0.0
            mean: f64 =
                gained: i64 = (sum + difference(value, second[place]).i64() for place, value in first.enumerate() with sum: i64 = 0)
                gained.f64() / first.len.f64()
            half: f64 = deviations * sqrt(variance(first, second, mean) / first.len.f64())
            PairedDifference{mean: mean, interval: Interval{low: mean - half, high: mean + half}}

        # How likely it is that OBSERVED or more, and OBSERVED or fewer, of independent events happen.
        def tails(observed: i64, chances: view[f64]) -> CountTails can[Memory.Allocate, Abort.Panic]:
            requires all chance in chances where chance >= 0.0 and chance <= 1.0
            return CountTails{least: 1.0, most: 0.0, bound: 1.0} if observed < 0
            return CountTails{least: 0.0, most: 1.0, bound: 0.0} if observed > chances.len.i64()
            least, most =
                masses: darray[f64] =
                    others: darray[f64] = [1.0 - chance for chance in chances]
                    poisson_binomial_pmf(chances, others[:])
                (
                    1.0 if observed == 0 else capped(CompensatedSums::total(masses[observed:])),
                    1.0 if observed == chances.len.i64() else capped(CompensatedSums::total(masses[:observed + 1]))
                )
            bound: f64 =
                others: darray[f64] = [complement(chance) for chance in chances]
                poisson_binomial_upper(chances, others[:], observed)
            CountTails{least: least, most: most, bound: bound}
