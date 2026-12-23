"""
The C interface of the statistics for reports.

`rates_interval` gives Wilson's interval, its lower and its upper end, for a rate of `successes` among `cases`, so many
`deviations` wide to each side: 1.96 for 95 percent. `rates_difference` compares two experts on the same cases, whose
outcomes are flags of one byte: `numbers` receives how much more often the second is right, and the ends of a normal
approximation's interval, which needs many discordant pairs. `rates_upper` gives the exact limit of Clopper and Pearson on
the rate of `failures`, wrong with at most the chance `level`, and `rates_cutoff` the most failures among `cases` that
still prove a rate of at most `tolerance` at that level, or -1 where not even none does.

`counts_tails` takes the chances of independent events. `tails` receives how likely it is that `observed` or more happen, that
`observed` or fewer do, and a bound on the first that holds in spite of rounding. `counts_above` bounds the first
where each chance is only known to lie between two numbers, and `counts_most` gives the chance of at most `count` among
`cases` events of one chance, to rounding.

`rates_exceeds` and `rates_within` answer whether the limit that `rates_upper` gives is proved to lie above a rate, or at or
below it, which holds in spite of rounding. `audits_share` gives the greatest number that is no more than an equal share of a
total chance of error among so many audits.
"""
include "../../counting.elisa.inc"

module StatisticsInterface:
    private:
        const Success: i32 = 0
        const Shape: i32 = 20
        const Setting: i32 = 23

        def probability(value: f64) -> bool:
            value > 0.0 and value < 1.0

        def width(deviations: f64) -> bool:
            deviations >= 0.0 and deviations - deviations == 0.0

        def told(verdict: bool, proved: mutable view[u32]) -> i32 can[Abort.Panic]:
            proved[0] <- 1 if verdict else 0
            Success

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

        def most(count: i64, cases: i64, chance: f64, probability: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if probability.len != 1
            return Setting if chance != chance
            probability[0] <- try Counting::most(count, cases, chance) else return Setting
            Success

        def above(observed: i64, low: view[f64], high: view[f64], bound: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if bound.len != 1 or low.len != high.len
            return Setting if any place in 0..<low.len where not (low[place] >= 0.0 and low[place] <= high[place] and high[place] <= 1.0)
            bound[0] <- try Counting::above(observed, low, high) else return Setting
            Success

        def exceeds(failures: i64, cases: i64, level: f64, rate: f64, proved: mutable view[u32]) -> i32 can[Abort.Panic]:
            return Shape if proved.len != 1
            return Setting if rate != rate
            catch Counting::exceeds(failures, cases, level, rate):
                verdict: told(verdict, proved)
                error _: Setting

        def within(failures: i64, cases: i64, level: f64, rate: f64, proved: mutable view[u32]) -> i32 can[Abort.Panic]:
            return Shape if proved.len != 1
            return Setting if rate != rate
            catch Counting::within(failures, cases, level, rate):
                verdict: told(verdict, proved)
                error _: Setting

        def audit_share(total: f64, audits: u64, share: mutable view[f64]) -> i32 can[Memory.Allocate, Abort.Panic]:
            return Shape if share.len != 1
            digits: darray[u8] = [((audits >> (8 * place)) & 255).u8() for place in 0..<8]
            share[0] <- try Counting::share(total, digits[:]) else return Setting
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
export fn elisa_agent_counts_most(count: i64, cases: i64, chance: f64, probability: mutable view[f64]) -> i32 = StatisticsInterface::most
export fn elisa_agent_counts_above(observed: i64, low: view[f64], high: view[f64], bound: mutable view[f64]) -> i32 = StatisticsInterface::above
export fn elisa_agent_rates_exceeds(failures: i64, cases: i64, level: f64, rate: f64, proved: mutable view[u32]) -> i32 = StatisticsInterface::exceeds
export fn elisa_agent_rates_within(failures: i64, cases: i64, level: f64, rate: f64, proved: mutable view[u32]) -> i32 = StatisticsInterface::within
export fn elisa_agent_audits_share(total: f64, audits: u64, share: mutable view[f64]) -> i32 = StatisticsInterface::audit_share
