"""
Competing explanations, weighed by the evidence (THEORY §88). They stand in the order they came, the open one, "none of
these", first. What an observation is, and how likely each explanation finds it, is the host's.
"""
include "std:elisacore_math.elisa"
include "estimation/exact_sum.elisa"

error ExplanationError:
    # A share outside its bounds, or not one number for each explanation.
    Setting
    # No explanation allows the observation.
    Impossible

struct WeighedExplanations:
    # The share of each weight that is spread over the others before an observation.
    share: f64
    # The log of each weight.
    logs: mutable darray[f64]
    # The place of the greatest weight.
    best: mutable i64

# What an observation did: the log of how unlikely it was, and the places of the greatest weight before and after.
struct WeighedObservation:
    surprise: f64
    before: i64
    after: i64

module ExplanationBooks:
    private:
        const Open: usize = 0

        # The place of the greatest weight, the first of equals.
        def greatest(logs: view[f64]) -> i64 can[Abort.Panic]:
            for place, value in logs.enumerate() |best: i64 = 0| -> best:
                best <- place.i64() if value > logs[best] else best

        # The log of the sum of numbers given by their logs.
        def log_sum(logs: view[f64]) -> f64 can[Memory.Allocate, Abort.Panic]:
            top: f64 = logs[greatest(logs)]
            return top if top - top != 0.0
            terms: darray[f64] = [exp(value - top) for value in logs]
            top + log(ExactSum::of(terms[:]))

        def revised(held: mutable WeighedExplanations&, joint: view[f64], whole: f64) -> WeighedObservation error[ExplanationError] can[Abort.Panic]:
            raise ExplanationError.Impossible if whole - whole != 0.0
            for place, value in joint.enumerate() |held|:
                held.logs[place] <- value - whole
            before: i64 = held.best
            held.best <- greatest(held.logs[:])
            WeighedObservation{surprise: -whole, before: before, after: held.best}

    public:
        # LOGS starts with the open explanation's.
        def weighed(share: f64, logs: view[f64]) -> WeighedExplanations can[Memory.Allocate, Abort.Panic]:
            requires share >= 0.0 and share < 1.0 and logs.len > 0
            WeighedExplanations{share: share, logs: [value for value in logs], best: greatest(logs)}

        def weights(held: WeighedExplanations&) -> darray[f64] can[Memory.Allocate]:
            [exp(value) for value in held.logs]

        # Spread the share, so that an explanation the evidence turned against can be taken up again.
        def spread(held: mutable WeighedExplanations&) -> void can[Memory.Allocate, Abort.Panic]:
            return if held.share <= 0.0 or held.logs.count < 2
            for place in 0..<held.logs.count |held|:
                held.logs[place] <-
                    weight: f64 = exp(held.logs[place])
                    log((1.0 - held.share) * weight + held.share * (1.0 - weight) / (held.logs.count - 1).f64())

        # Revise the weights by the log of how likely each explanation finds an observation. Nothing changes where none
        # allows it or a likelihood is not a number.
        def observed(held: mutable WeighedExplanations&, likely: view[f64]) -> WeighedObservation error[ExplanationError] can[Memory.Allocate, Abort.Panic]:
            requires likely.len == held.logs.count
            joint: darray[f64] = [value + likely[place] for place, value in held.logs.enumerate()]
            try revised(held, joint[:], log_sum(joint[:]))

        # Let a newcomer in with a share of the open explanation's weight, behind the others.
        def proposed(held: mutable WeighedExplanations&, share: f64) -> void can[Memory.Allocate, Abort.Panic]:
            requires share > 0.0 and share < 1.0
            held.logs.push(held.logs[Open] + log(share))
            held.logs[Open] <- held.logs[Open] + log1p(-share)

        # The place of the greatest weight now, which after a change may not be the one last observed.
        def greatest_of(held: WeighedExplanations&) -> i64 can[Abort.Panic]:
            greatest(held.logs[:])

        # The named explanation of least weight, the first of equals, or -1.
        def lightest(held: WeighedExplanations&) -> i64 can[Abort.Panic]:
            for place in 1..<held.logs.count |least: i64 = -1| -> least:
                least <- place.i64() if least < 0 or held.logs[place] < held.logs[least] else least

        # Let a named explanation go. Its weight goes to the open one, and those behind it move up.
        def dropped(held: mutable WeighedExplanations&, place: usize) -> void can[Memory.Allocate, Abort.Panic]:
            requires place > 0 and place < held.logs.count
            held.logs[Open] <-
                both: f64[2] = [held.logs[Open], held.logs[place]]
                log_sum(both[:])
            for later in place + 1..<held.logs.count |held|:
                held.logs[later - 1] <- held.logs[later]
            _ = held.logs.pop()
            held.best <- greatest(held.logs[:]) if held.best == place.i64() else (held.best - 1 if held.best > place.i64() else held.best)
