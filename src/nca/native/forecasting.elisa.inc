include "estimation/softmax.elisa"
extern log(x: f64) -> f64
extern exp(x: f64) -> f64

error ForecastError:
    InvalidModel
    InvalidEpisode
    ImpossibleObservation

# Fixed-share filtering of a stationary table of sealed forecasts.
# Index zero of the beliefs is reserved for the open explanation.
module Forecasting:
    private:
        def finite(value: f64) -> bool:
            value - value == 0.0

        def top(values: view[f64]) -> f64:
            for value in values |peak: mutable f64 = log(0.0)| -> peak:
                peak <- value if value > peak

        def spread(weights: mutable view[f64], share: f64) -> void can[Abort.Panic]:
            if share > 0.0 and weights.len > 1:
                other: f64 = share / (weights.len.i64() - 1).f64()
                for index in 0..<weights.len.i64() |weights|:
                    weights[index] <-
                        mass: f64 = exp(weights[index])
                        log((1.0 - share) * mass + other * (1.0 - mass))

        def observe(scores: view[f64], base: i64, outcomes: i64, seen: i64, broad: f64, weights: mutable view[f64]) -> f64 error[ForecastError] can[Abort.Panic]:
            weights[0] += broad
            for model in 1..<weights.len.i64() |weights|:
                weights[model] += scores[base + (model - 1) * outcomes + seen]
            peak: f64 = top(weights)
            raise ForecastError.ImpossibleObservation if not finite(peak)
            assert(weights.len > 0)
            normalizer: f64 = Softmax::log_normalizer(weights, peak, 1.0) can Abort.Panic
            for model in 0..<weights.len.i64() |weights|:
                weights[model] <- (weights[model] - peak) - normalizer
            -peak - normalizer

    public:
        def seal(probabilities: view[f64], least: f64) -> darray[f64] error[ForecastError] can[Memory.Allocate, Abort.Panic]:
            raise ForecastError.InvalidModel if:
                not (least > 0.0 and least <= 1.0)
                any chance in probabilities where not (chance >= 0.0 and chance <= 1.0)
            [log(chance if chance > least else least) for chance in probabilities]

        # Rows are (action, outcome) pairs, using -1 for a missing outcome.
        # The log score table is action-major, then model-major, then outcome-major.
        # The complete batch is validated before publishing new beliefs.
        def score(actions: i64, outcomes: i64, scores: view[f64], rows: view[i64], broad: f64, share: f64, weights: mutable view[f64]) -> f64 error[ForecastError] can[Abort.Panic, Memory.Allocate]:
            work: mutable darray[f64] = [weight for weight in weights]
            try evaluate(actions, outcomes, scores, rows, broad, share, weights, work[:]) can Abort.Panic

        # Workspace is scratch and may change on failure. Only a successful
        # episode replaces the caller's beliefs.
        def score_with_workspace(actions: i64, outcomes: i64, scores: view[f64], rows: view[i64], broad: f64, share: f64, weights: mutable view[f64], work: mutable view[f64]) -> f64 error[ForecastError] can[Abort.Panic]:
            raise ForecastError.InvalidModel if work.len != weights.len
            for index, weight in weights.enumerate() |work|:
                work[index] <- weight
            try evaluate(actions, outcomes, scores, rows, broad, share, weights, work) can Abort.Panic

    private:
        def evaluate(actions: i64, outcomes: i64, scores: view[f64], rows: view[i64], broad: f64, share: f64, weights: mutable view[f64], work: mutable view[f64]) -> f64 error[ForecastError] can[Abort.Panic]:
            raise ForecastError.InvalidModel if:
                actions < 1 or outcomes < 1 or weights.len == 0
                not (share >= 0.0 and share < 1.0)
                not (broad <= 0.0 and (finite(broad) or broad == log(0.0)))
            surprise = |work|
                models: i64 = weights.len.i64() - 1
                raise ForecastError.InvalidModel if:
                    models > scores.len.i64() / actions / outcomes or scores.len.i64() != models * outcomes * actions
                    any score in scores where not (score <= 0.0 and finite(score))
                    any weight in weights where not (weight <= 0.0 and (finite(weight) or weight == log(0.0)))
                    not (any weight in weights where finite(weight))
                _ =
                    total: f64 =
                        for weight in weights |mass: mutable f64 = 0.0| -> mass:
                            mass += exp(weight)
                    if total < 0.999999999 or total > 1.000000001:
                        raise ForecastError.InvalidModel
                    else:
                        total
                raise ForecastError.InvalidEpisode if rows.len.i64() % 2 != 0
                for step in 0..<(rows.len.i64() / 2):
                    raise ForecastError.InvalidEpisode if rows[2 * step] < 0 or rows[2 * step] >= actions or rows[2 * step + 1] < -1 or rows[2 * step + 1] >= outcomes
                for step in 0..<(rows.len.i64() / 2) |surprise: mutable f64 = 0.0, work| -> surprise:
                    spread(work, share) can Abort.Panic
                    if rows[2 * step + 1] >= 0:
                        surprise += try observe(scores, rows[2 * step] * models * outcomes, outcomes, rows[2 * step + 1], broad, work) can Abort.Panic
            raise ForecastError.InvalidEpisode if not finite(surprise)
            for index, weight in work.enumerate() |weights|:
                weights[index] <- weight
            surprise
