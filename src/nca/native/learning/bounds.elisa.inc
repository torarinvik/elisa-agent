# Certification policy and Python entry points for Learn's count distributions.
include "estimation/confidence/binomial.elisa"
include "estimation/confidence/poisson_binomial.elisa"
include "estimation/confidence/probability.elisa"

def clopper_zero_upper(n: i64, alpha: f64) -> f64:
    BinomialBound::clopper_upper(0, n, alpha)

def clopper_upper(k: i64, n: i64, alpha: f64) -> f64:
    BinomialBound::clopper_upper(k, n, alpha)

def poisson_binomial_upper(probabilities: view[f64], complements: view[f64], observed: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
    PoissonBinomial::tail_above(probabilities, complements, observed) can[Memory.Allocate, Abort.Panic]

def poisson_binomial_pmf(probabilities: view[f64], complements: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
    PoissonBinomial::mass(probabilities, complements) can[Memory.Allocate, Abort.Panic]

def pair_risk_upper(risks: view[f64]) -> f64:
    ProbabilityBound::pair_sum_above(risks)

def pair_gap_sum(risks: view[f64], gap: i64) -> f64:
    ProbabilityBound::separated_pair_sum(risks, gap)

def binomial_cdf_upper(k: i64, n: i64, rate: f64) -> f64:
    BinomialBound::cdf_above(k, n, rate)

# Skip only leading bisection steps where every level must fail. Strict
# comparison remains safe if converting a large midpoint to f64 rounds up.
def initial_cutoff_high(cases: i64, level: f64, tolerance: f64) -> i64:
    threshold = BinomialBound::markov_threshold(cases, tolerance, level)
    while true |high: mutable i64 = cases| -> high:
        middle = high / 2
        break if middle.f64() <= threshold
        high <- middle

# The most errors among `cases` for which the bound proves the Clopper–Pearson limit at `level`
# is at most `tolerance`, or -1 when not even none does. Found by bisection, so a returned
# cutoff is verified; if the bound is not monotone in the count it may be lower than need be.
def certified_cutoff(cases: i64, level: f64, tolerance: f64) -> i64:
    return -1 if cases < 1 or not (BinomialBound::cdf_above(0, cases, tolerance) < level)
    while true |low: mutable i64 = 0, high: mutable i64 = initial_cutoff_high(cases, level, tolerance)| -> low:
        break if low + 1 >= high
        middle = low + (high - low) / 2
        if BinomialBound::cdf_above(middle, cases, tolerance) < level:
            low <- middle
        else:
            high <- middle

def nonnegative_add_upper(a: f64, b: f64) -> f64:
    ProbabilityBound::add_above(a, b)

def negative_log_upper(level: f64) -> f64:
    ProbabilityBound::negative_log_above(level)

def audit_share(total: f64, audits: i64) -> f64:
    requires audits >= 1 and audits <= 9007199254740992
    requires total >= 1.0e-280 and total < 1.0
    ProbabilityBound::divide_below(total, audits)

def stage_level(confidence: f64, decisions: i64, stages: i64) -> f64:
    requires decisions >= 1 and decisions <= 9007199254740992 and stages >= 1 and stages <= 9007199254740992
    requires confidence >= 1.0e-280 and confidence < 1.0
    assert(confidence >= 1.0e-280 and confidence < 1.0)
    share: f64 = audit_share(confidence, decisions)
    return 0.0 if share < 1.0e-280
    assert(share >= 1.0e-280 and share < 1.0)
    audit_share(share, stages)

# A decision's test planned in one call: its share of `confidence` among `decisions`, shared again
# among `stages`, is written to `level`, and the most errors among `cases` that still certify at
# that level and `tolerance` is returned, -1 if not even none does. -2 where a share is too near
# underflow for the fused remainder, which the caller's exact arithmetic then settles.
def decision_cutoff(confidence: f64, decisions: i64, stages: i64, cases: i64, tolerance: f64, level: mutable view[f64]) -> i64 can[Abort.Panic]:
    requires level.len == 1 and cases >= 1
    requires decisions >= 1 and decisions <= 9007199254740992 and stages >= 1 and stages <= 9007199254740992
    requires confidence >= 1.0e-280 and confidence < 1.0 and tolerance > 0.0 and tolerance < 1.0
    assert(confidence >= 1.0e-280 and confidence < 1.0)
    level[0] <- stage_level(confidence, decisions, stages)
    certified_cutoff(cases, level[0], tolerance) if level[0] > 0.0 else -2

# `decision_cutoff` for the decisions `first`, `first + 1` and on, one for each place of `cutoffs`:
# decision `index` shares `confidence` among (index + 1)(index + 2). Levels go to `levels`.
def decision_cutoffs(confidence: f64, first: i64, stages: i64, cases: i64, tolerance: f64, levels: mutable view[f64], cutoffs: mutable view[i64]) -> void can[Abort.Panic]:
    requires levels.len == cutoffs.len and cases >= 1 and first >= 0 and first + cutoffs.len.i64() <= 67108864
    requires stages >= 1 and stages <= 9007199254740992
    requires confidence >= 1.0e-280 and confidence < 1.0 and tolerance > 0.0 and tolerance < 1.0
    return if cutoffs.len == 0
    for place in 0..<levels.len |levels|:
        decisions: i64 = (first + place.i64() + 1) * (first + place.i64() + 2)
        assert(decisions >= 1 and decisions <= 9007199254740992 and stages >= 1 and stages <= 9007199254740992)
        assert(confidence >= 1.0e-280 and confidence < 1.0)
        levels[place] <- stage_level(confidence, decisions, stages)
    CutoffSearch::batch(levels[:], cutoffs, cases, tolerance)

module CutoffSearch:
    public:
        def batch(levels: view[f64], cutoffs: mutable view[i64], cases: i64, tolerance: f64) -> void can[Abort.Panic]:
            assert(levels.len == cutoffs.len and cases > 0)
            assert(all index in 1..<levels.len where levels[index] <= levels[index - 1])
            # Downward-rounded levels decrease with the decision index. Only the
            # prefix passing the zero-error test enters the bisection.
            viable: usize = passing(levels, BinomialBound::cdf_above(0, cases, tolerance))
            for place in viable..<cutoffs.len |cutoffs|:
                cutoffs[place] <- -2 if levels[place] == 0.0 else -1
            return if viable == 0
            high = initial_cutoff_high(cases, levels[0], tolerance)
            settle(levels[:viable], cutoffs[:viable], cases, tolerance, 0, high)

    private:
        def passing(levels: view[f64], bound: f64) -> usize can[Abort.Panic]:
            for level in levels |count: mutable usize = 0| -> count:
                break if not (bound < level)
                count += 1

        # All members reached the same scalar interval. Split only on
        # their actual midpoint comparison. No CDF monotonicity is needed.
        def settle(levels: view[f64], cutoffs: mutable view[i64], cases: i64, tolerance: f64, low: i64, high: i64) -> void can[Abort.Panic]:
            return if levels.len == 0
            if high - low == 1:
                for place in 0..<cutoffs.len |cutoffs|:
                    cutoffs[place] <- low
                return
            middle: i64 = low + (high - low) / 2
            split: usize = passing(levels, BinomialBound::cdf_above(middle, cases, tolerance))
            if split > 0:
                settle(levels[:split], cutoffs[:split], cases, tolerance, middle, high)
            if split < levels.len:
                settle(levels[split:], cutoffs[split:], cases, tolerance, low, middle)
