"""
How sure to be, learned from one's own askings with no word on what was right
(§76.16). A right chance does not drift while more is learned. Read as
σ(logit(chance) / power), the chances of the answers held drift over an asking
by some mean with some standard error, and the power is the one nearest one
that the askings do not contradict.
"""
include "./worth.elisa.inc"
extern pow(x: f64, y: f64) -> f64
extern log10(x: f64) -> f64

struct Drift:
    mean: f64
    # The standard error of the mean.
    deviation: f64

module Sureness:
    private:
        # The powers tried lie evenly apart in their logarithms between one and two, or their inverses.
        const Steps: usize = 40
        const Least: f64 = 1.0e-9

        def kept_within(value: f64, low: f64, high: f64) -> f64:
            low if value < low else high if value > high else value

        def drift(before: view[f64], after: view[f64], power: f64) -> Drift can[Abort.Panic]:
            requires before.len == after.len and before.len > 0
            count = before.len.f64()
            mean = (sum + (read(after[index], power) - read(before[index], power)) for index in 0..<before.len with sum: f64 = 0.0) / count
            spread = (sum + squared(read(after[index], power) - read(before[index], power) - mean) for index in 0..<before.len with sum: f64 = 0.0)
            Drift{mean: mean, deviation: sqrt(spread / count) / sqrt(count)}

        def squared(value: f64) -> f64:
            value * value

        def tried(step: usize) -> f64:
            2.0 if step == Steps else pow(10.0, step.f64() * (log10(2.0) / Steps.f64()))

    public:
        # A stated chance read, as that of one answer against the rest, through a power.
        def read(stated: f64, power: f64) -> f64:
            odds = log(kept_within(stated, Least, 1.0 - Least) / kept_within(1.0 - stated, Least, 1.0))
            1.0 / (1.0 + exp(-odds / power))

        def read_all(stated: view[f64], power: f64, output: mutable view[f64]) -> void error[AskingError] can[Abort.Panic]:
            raise AskingError.Shape if stated.len != output.len
            raise AskingError.Setting if not (power > 0.0)
            for index, chance in stated.enumerate() |output|:
                output[index] <- read(chance, power)

        # How the chances of the answers held changed over the askings, read through POWER.
        def drifted(before: view[f64], after: view[f64], power: f64) -> Drift error[AskingError] can[Abort.Panic]:
            raise AskingError.Shape if before.len != after.len or before.len == 0
            raise AskingError.Setting if not (power > 0.0)
            drift(before, after, power)

        # One while the drift lies within ERRORS standard errors of nought or fewer than two askings are kept, then
        # only as far out as they force, and at most the root of the drift itself.
        def fitted_power(before: view[f64], after: view[f64], errors: f64) -> f64 error[AskingError] can[Abort.Panic]:
            raise AskingError.Shape if before.len != after.len
            raise AskingError.Setting if not (errors >= 0.0) or (any chance in before where not (chance >= 0.0 and chance <= 1.0)) or (any chance in after where not (chance >= 0.0 and chance <= 1.0))
            return 1.0 if before.len < 2
            first = drift(before, after, 1.0)
            return 1.0 if fabs(first.mean) <= errors * first.deviation
            for step in 1..<Steps + 1 |last: mutable f64 = first.mean, held: mutable f64 = 1.0| -> held:
                next = 1.0 / tried(step) if first.mean > 0.0 else tried(step)
                now = drift(before, after, next)
                return held * pow(next / held, last / (last - now.mean)) if now.mean * first.mean <= 0.0
                return next if fabs(now.mean) <= errors * now.deviation
                last, held <- (now.mean, next)
