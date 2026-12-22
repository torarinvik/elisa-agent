"""
The chances that follow from what each source says, each at the weight it is
believed with (§76.17), and the fit of those weights to answers that were named
as right.
"""
include "estimation/temperature.elisa"
include "./trust.elisa.inc"

module Sources:
    private:
        # Each answer's sum of WORDS, one row a source, at the sources' WEIGHTS.
        def scores(weights: view[f64], words: view[f64], answers: usize) -> darray[f64] can[Abort.Panic, Memory.Allocate]:
            [(score + weight * words[source * answers + answer] for source, weight in weights.enumerate() with score: f64 = 0.0) for answer in 0..<answers]

    public:
        # The weight of a source whose word is right with the chance BELIEVED, and else names any other answer alike.
        def weight_of(believed: f64, answers: usize) -> f64:
            log(believed * (answers.f64() - 1.0 if answers > 2 else 1.0) / (1.0 - believed))

        # The softmax of the scores. Infinite weights or words have none.
        def chances(weights: view[f64], words: view[f64], output: mutable view[f64]) -> void error[TrustError] can[Abort.Panic, Memory.Allocate]:
            raise TrustError.Shape if output.len == 0 or words.len != weights.len * output.len
            sums: darray[f64] = scores(weights, words, output.len)
            alone: darray[i64] = [answer.i64() for answer in 0..<output.len]
            catch Temperature::grouped_into(sums[:], alone[:], output, output.len.i64(), 1.0, false):
                _: return
                error _: raise TrustError.Observation

        # Fit the weights in place to the answers named, and give the Newton steps taken.
        def fit(names: KeptNames, answers: usize, pulled: TrustPull, weights: mutable view[f64]) -> i64 error[TrustError] can[Abort.Panic, Memory.Allocate]:
            before: mutable darray[f64] = [0.0 for _ in 0..<weights.len]
            spread: mutable darray[f64] = [0.0 for _ in 0..<weights.len * weights.len]
            slope: mutable darray[f64] = [0.0 for _ in 0..<weights.len]
            means: mutable darray[f64] = [0.0 for _ in 0..<weights.len]
            chance: mutable darray[f64] = [0.0 for _ in 0..<answers]
            try TrustFitting::fit(names, answers.i64(), pulled, weights, before[:], spread[:], slope[:], chance[:], means[:])
