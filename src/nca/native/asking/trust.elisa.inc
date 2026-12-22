# Fitting how far each source's word is believed (§76.17) by penalised Newton steps.
#
# A kept name holds the entries of the sources that spoke at that standing: each entry is a
# source's column and its word, one number for each answer. A source that did not speak adds
# nothing, as a word of noughts would. The chance of an answer is the softmax of the words
# weighted by their sources, and the weights are fitted to the names by likelihood, pulled
# toward `start` with the strength `pull`. Each Newton step solves a system whose matrix, the
# spread of the words under the chances plus `pull` times the identity, is positive definite,
# with Elisa Learn's Cholesky factor and solve.
include "estimation/linear.elisa"
include "estimation/softmax.elisa"

error TrustError:
    # The arrays or the settings do not belong together.
    Shape
    # A name is malformed, or a number among the words is not finite enough to fit.
    Observation

# The names kept: the source column and word of each entry, where each name's entries end, and
# the answer each name named right.
struct KeptNames:
    columns: view[i64]
    words: view[f64]
    ends: view[i64]
    named: view[i64]

# The pull toward `start`, of strength `pull`, and when the fit stops: after `steps` Newton
# steps, or at the first step that moves no weight by `tolerance` or more.
struct TrustPull:
    start: f64
    pull: f64
    steps: i64
    tolerance: f64

module TrustFitting:
    public:
        # Fits `weights`, one per source column, to the names in place and returns the Newton
        # steps taken. A fit that fails leaves `weights` as they were, kept meanwhile in
        # `before`. `spread` holds sources × sources numbers, `before`, `slope` and `means` one
        # per source and `chance` one per answer; all five are working space.
        def fit(names: KeptNames, answers: i64, pulled: TrustPull, weights: mutable view[f64], before: mutable view[f64], spread: mutable view[f64], slope: mutable view[f64], chance: mutable view[f64], means: mutable view[f64]) -> i64 error[TrustError] can[Abort.Panic]:
            raise TrustError.Shape if:
                not settled_pull(pulled) or answers < 1 or weights.len == 0
                before.len != weights.len or spread.len != weights.len * weights.len or slope.len != weights.len or means.len != weights.len or chance.len != answers.usize()
            raise TrustError.Observation if not kept(names, answers.usize(), weights.len)
            for column in 0..<weights.len |before|:
                before[column] <- weights[column]
            taken: i64 = for step in 0..<pulled.steps |steps: i64 = 0, weights, spread, slope, chance, means| -> steps:
                largest: f64 = newton_step(names, answers.usize(), pulled, weights, spread, slope, chance, means)
                steps <- step + 1 if largest == largest else -1
                break if not (largest >= pulled.tolerance)
            for column in 0..<weights.len |weights|:
                weights[column] <- before[column] if taken < 0 else weights[column]
            raise TrustError.Observation if taken < 0
            taken

    private:
        def settled_pull(pulled: TrustPull) -> bool:
            pulled.pull > 0.0 and pulled.pull - pulled.pull == 0.0 and pulled.start - pulled.start == 0.0 and pulled.steps >= 0 and pulled.tolerance >= 0.0

        # Whether the names are well formed: entries name known columns, each name ends after
        # the one before and holds at most one entry per source, and names name known answers.
        def kept(names: KeptNames, answers: usize, sources: usize) -> bool can[Abort.Panic]:
            return false if:
                names.ends.len != names.named.len or names.words.len != names.columns.len * answers
                any column in names.columns where column < 0 or column >= sources.i64()
                any right in names.named where right < 0 or right >= answers.i64()
            last: i64 = for end in names.ends |previous: i64 = 0| -> previous:
                previous <- -1 if previous < 0 or end < previous or end - previous > sources.i64() else end
            last == names.columns.len.i64()

        # One Newton step: gathers the slope and spread over the names, solves the pulled system
        # and moves the weights. Returns the largest move, NaN where the system has no factor.
        def newton_step(names: KeptNames, answers: usize, pulled: TrustPull, weights: mutable view[f64], spread: mutable view[f64], slope: mutable view[f64], chance: mutable view[f64], means: mutable view[f64]) -> f64 can[Abort.Panic]:
            sources: usize = weights.len
            for place in 0..<spread.len |spread|:
                spread[place] <- 0.0
            for column in 0..<sources |slope|:
                slope[column] <- 0.0
            for name in 0..<names.named.len |spread, slope, chance, means|:
                return 0.0 / 0.0 if not gather(names, name, answers, weights, spread, slope, chance, means)
            for column in 0..<sources |spread, slope|:
                slope[column] <- slope[column] - pulled.pull * (weights[column] - pulled.start)
                spread[column * sources + column] <- spread[column * sources + column] + pulled.pull
            return 0.0 / 0.0 if not Linear::factors(spread, sources)
            Linear::solve(spread, sources, slope)
            for column in 0..<sources |largest: f64 = 0.0, weights| -> largest:
                weights[column] <- weights[column] + slope[column]
                moved: f64 = slope[column] if slope[column] >= 0.0 else -slope[column]
                largest <- moved if moved > largest or moved != moved else largest

        # Adds one name's share of the slope and of the spread.
        def gather(names: KeptNames, name: usize, answers: usize, weights: view[f64], spread: mutable view[f64], slope: mutable view[f64], chance: mutable view[f64], means: mutable view[f64]) -> bool can[Abort.Panic]:
            _ = |means, slope, spread, chance|
                first: usize = 0.usize() if name == 0 else names.ends[name - 1].usize()
                last: usize = names.ends[name].usize()
                sources: usize = weights.len
                return false if not chances(names, first, last, answers, weights, chance)
                for entry in first..<last |means, slope|:
                    mean: f64 = for answer in 0..<answers |total: f64 = 0.0| -> total:
                        total <- total + chance[answer] * names.words[entry * answers + answer]
                    means[entry - first] <- mean
                    column: usize = names.columns[entry].usize()
                    slope[column] <- slope[column] + names.words[entry * answers + names.named[name].usize()] - mean
                for entry in first..<last |spread|:
                    row: usize = names.columns[entry].usize() * sources
                    for other in first..<last:
                        shared: f64 = for answer in 0..<answers |total: f64 = 0.0| -> total:
                            total <- total + chance[answer] * names.words[entry * answers + answer] * names.words[other * answers + answer]
                        place: usize = row + names.columns[other].usize()
                        spread[place] <- spread[place] + shared - means[entry - first] * means[other - first]
            true

        # The chance of each answer under the weights: the softmax of the weighted words.
        def chances(names: KeptNames, first: usize, last: usize, answers: usize, weights: view[f64], chance: mutable view[f64]) -> bool can[Abort.Panic]:
            _ = |chance|
                total: f64 = |chance|
                    peak: f64 = |chance|
                        for answer in 0..<answers |chance, largest: mutable f64 = 0.0| -> largest:
                            score: f64 =
                                for entry in first..<last |value: mutable f64 = 0.0| -> value:
                                    value += weights[names.columns[entry].usize()] * names.words[entry * answers + answer]
                            chance[answer] <- score
                            largest <- score if answer == 0 or score > largest
                    return false if peak - peak != 0.0
                    for answer in 0..<answers |chance, mass: mutable f64 = 0.0| -> mass:
                        chance[answer] <- Softmax::weight(chance[answer], peak, 1.0)
                        mass += chance[answer]
                for answer in 0..<answers |chance|:
                    chance[answer] <- chance[answer] / total
            true
