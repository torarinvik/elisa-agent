"""
The weights of the goals another may have, narrowed by each move it is seen to make (THEORY §92.1). Under each goal it
is taken to act nearly best: the chance of a move grows as the exponential of `sureness` times its worth.
"""
include "./prospects.elisa.inc"
include "estimation/softmax.elisa"

struct WatchedGoals:
    memory: owned region
    prospects: mutable Prospects @memory
    sureness: f64
    priors: darray[f64] @memory
    # The log weight of each goal, the greatest of them 0 after a move was seen.
    logs: mutable darray[f64] @memory
    # Room for a number of each move and of each goal.
    scores: mutable darray[f64] @memory
    shares: mutable darray[f64] @memory

module Watchers:
    private:
        extern exp(value: f64) -> f64
        extern log(value: f64) -> f64

        def finite(value: f64) -> bool:
            value - value == 0.0

        def greatest(values: view[f64]) -> f64 can[Abort.Panic]:
            requires values.len > 0
            for value in values |top: f64 = values[0]| -> top:
                top <- value if value > top else top

        # The chance of each score: the softmax of the scores.
        def softened(scores: mutable view[f64]) -> void can[Abort.Panic]:
            _ = |scores|
                _ = |scores|
                    top: f64 = greatest(scores)
                    for place in 0..<scores.len |scores|:
                        scores[place] <- exp(scores[place] - top)
                total: f64 = ExactSum::of(scores)
                for place in 0..<scores.len |scores|:
                    scores[place] <- scores[place] / total

        # Writes what each move counts for under a goal: the greatest is 0, so that no scale loses it.
        def score(watched: mutable WatchedGoals&, goal: i64, state: i64, left: i64) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            try Prospecting::moves(&watched.prospects, goal, state, left, watched.scores[:])
            raise ActingError.Unbounded if any worth in watched.scores where not finite(worth)
            top: f64 = greatest(watched.scores[:])
            for action in 0..<watched.scores.count |watched|:
                watched.scores[action] <- Softmax::centered(watched.scores[action], top, watched.sureness)

        # The log of the chance that the scores give a move.
        def log_chance(scores: mutable view[f64], action: i64) -> f64 can[Abort.Panic]:
            requires action >= 0 and action < scores.len.i64()
            taken: f64 = |scores|
                top: f64 = greatest(scores)
                for place in 0..<scores.len |scores, taken: f64 = scores[action] - top| -> taken:
                    scores[place] <- exp(scores[place] - top)
            taken - log(ExactSum::of(scores))

        def weighed(weights: view[f64]) -> bool can[Abort.Panic]:
            (not any weight in weights where weight < 0.0 or not finite(weight)) and any weight in weights where weight > 0.0

        def logged(weights: view[f64]) -> darray[f64] can[Memory.Allocate]:
            [log(weight) if weight > 0.0 else -1.0 / 0.0 for weight in weights]

    public:
        def opened(priors: view[f64], moves: i64, sureness: f64, along: bool) -> WatchedGoals error[ActingError] can[Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if not weighed(priors) or not finite(sureness) or sureness < 0.0
            region memory(4096)
            prospects: Prospects = try Prospecting::opened(priors.len.i64(), 0, moves, along)
            WatchedGoals{memory: move memory, prospects: prospects, sureness: sureness, priors: priors.clone(), logs: logged(priors), scores: [0.0 for _ in 0..<moves], shares: [0.0 for _ in priors]}

        # Weighs anew from given weights, or from the first ones if none are given, and keeps what was worked out.
        def afresh(watched: mutable WatchedGoals&, weights: view[f64]) -> void error[ActingError] can[Abort.Panic]:
            given: view[f64] = weights if weights.len > 0 else watched.priors[:]
            raise ActingError.Malformed if given.len != watched.priors.count or not weighed(given)
            for goal, weight in given.enumerate() |watched|:
                watched.logs[goal] <- log(weight) if weight > 0.0 else -1.0 / 0.0

        # The chance of each move from a state with some steps to go, if a goal is the other's.
        def chances(watched: mutable WatchedGoals&, goal: i64, state: i64, left: i64, output: mutable view[f64]) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if output.len != watched.scores.count
            try score(watched, goal, state, left)
            softened(watched.scores[:])
            for action in 0..<output.len |output|:
                output[action] <- watched.scores[action]

        # Weighs the goals by a move seen. A refused move leaves the weights as they were.
        def seen(watched: mutable WatchedGoals&, state: i64, action: i64, left: i64) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if action < 0 or action >= watched.scores.count.i64()
            for goal in 0..<watched.logs.count |watched|:
                watched.shares[goal] <- watched.logs[goal]
                continue if not finite(watched.logs[goal])
                try score(watched, goal.i64(), state, left)
                watched.shares[goal] <- watched.logs[goal] + log_chance(watched.scores[:], action)
            top: f64 = greatest(watched.shares[:])
            raise ActingError.Impossible if not finite(top)
            for goal in 0..<watched.logs.count |watched|:
                watched.logs[goal] <- watched.shares[goal] - top

        def weights(watched: WatchedGoals&, output: mutable view[f64]) -> void error[ActingError] can[Abort.Panic]:
            raise ActingError.Malformed if output.len != watched.logs.count
            for goal in 0..<output.len |output|:
                output[goal] <- watched.logs[goal]
            softened(output)

        # The chance of each next move, over the goals as weighed.
        def expected(watched: mutable WatchedGoals&, state: i64, left: i64, output: mutable view[f64]) -> void error[ActingError] can[ActingCaller, Memory.Allocate, Abort.Panic]:
            raise ActingError.Malformed if output.len != watched.scores.count
            for action in 0..<output.len |output|:
                output[action] <- 0.0
            for goal in 0..<watched.shares.count |watched|:
                watched.shares[goal] <- watched.logs[goal]
            softened(watched.shares[:])
            for goal in 0..<watched.shares.count |watched, output|:
                continue if not (watched.shares[goal] > 0.0)
                try score(watched, goal.i64(), state, left)
                softened(watched.scores[:])
                for action in 0..<output.len |output|:
                    output[action] <- output[action] + watched.shares[goal] * watched.scores[action]
