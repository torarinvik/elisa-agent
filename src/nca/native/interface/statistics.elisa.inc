"""
The C interface of the statistics for reports.

`rates_interval` gives Wilson's interval, its lower and its upper end, for a rate of `successes` among `cases`, so many
`deviations` wide to each side: 1.96 for 95 percent. `rates_difference` compares two experts on the same cases, whose
outcomes are flags of one byte: `numbers` receives how much more often the second is right, and the ends of a normal
approximation's interval, which needs many discordant pairs. `rates_upper` gives the exact limit of Clopper and Pearson on
the rate of `failures`, wrong with at most the chance `level`, and `rates_cutoff` the most failures among `cases` that
still prove a rate of at most `tolerance` at that level, or -1 where not even none does.

`counts_tails` takes the chances of independent events. `tails` receives how likely it is that `observed` or more happen, that
`observed` or fewer do, and a bound on the first that holds in spite of rounding.
"""
module StatisticsInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Setting: i32 = 23

        def probability(value: f64) -> bool:
            value > 0.0 and value < 1.0

        def width(deviations: f64) -> bool:
            deviations >= 0.0 and deviations - deviations == 0.0

        def ends(found: Interval, interval: mutable view[f64]) -> i32 can[Abort.Panic]:
            interval[0] <- found.low
            interval[1] <- found.high
            Success

    public:
        def interval(successes: u64, cases: u64, deviations: f64, interval: mutable view[f64]) -> i32 can[Abort.Panic]:
            return Shape if interval.len != 2
            return Setting if successes > cases or not width(deviations)
            ends(Statistics::wilson(successes, cases, deviations), interval)

        def difference(first: view[u8], second: view[u8], deviations: f64, numbers: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if numbers.len != 3 or first.len != second.len or first.len < 2
            return Setting if not width(deviations)
            found: PairedDifference = Statistics::paired(first, second, deviations)
            numbers[0] <- found.mean
            ends(found.interval, numbers[1:])

        def upper(failures: u64, cases: u64, level: f64, rate: mutable view[f64]) -> i32 can[Abort.Panic]:
            return Shape if rate.len != 1
            return Setting if failures > cases or not probability(level)
            rate[0] <- 1.0 if failures == cases else clopper_upper(failures.i64(), cases.i64(), level)
            Success

        def cutoff(cases: u64, level: f64, tolerance: f64, failures: mutable view[i64]) -> i32 can[Abort.Panic]:
            return Shape if failures.len != 1
            return Setting if cases == 0 or not probability(level) or not probability(tolerance)
            failures[0] <- certified_cutoff(cases.i64(), level, tolerance)
            Success

        def tails(observed: i64, chances: view[f64], tails: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if tails.len != 3
            return Setting if any chance in chances where not (chance >= 0.0 and chance <= 1.0)
            found: CountTails = Statistics::tails(observed, chances)
            tails[0] <- found.least
            tails[1] <- found.most
            tails[2] <- found.bound
            Success

export fn elisa_agent_rates_interval(successes: u64, cases: u64, deviations: f64, interval: mutable view[f64]) -> i32 = StatisticsInterface::interval
export fn elisa_agent_rates_difference(first: view[u8], second: view[u8], deviations: f64, numbers: mutable view[f64]) -> i32 = StatisticsInterface::difference
export fn elisa_agent_rates_upper(failures: u64, cases: u64, level: f64, rate: mutable view[f64]) -> i32 = StatisticsInterface::upper
export fn elisa_agent_rates_cutoff(cases: u64, level: f64, tolerance: f64, failures: mutable view[i64]) -> i32 = StatisticsInterface::cutoff
export fn elisa_agent_counts_tails(observed: i64, chances: view[f64], tails: mutable view[f64]) -> i32 = StatisticsInterface::tails
