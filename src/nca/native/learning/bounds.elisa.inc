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

def nonnegative(risks: view[f64]) -> bool:
    all risk in risks where risk >= 0.0 and risk < 1.0 / 0.0

# NaN where a risk is no finite nonnegative number.
def pair_risk_upper(risks: view[f64]) -> f64:
    return 0.0 / 0.0 if not nonnegative(risks)
    ProbabilityBound::pair_sum_above(risks)

# NaN where a risk is no finite nonnegative number.
def pair_gap_sum(risks: view[f64], gap: i64) -> f64:
    return 0.0 / 0.0 if not nonnegative(risks)
    ProbabilityBound::separated_pair_sum(risks, gap)

def binomial_cdf_upper(k: i64, n: i64, rate: f64) -> f64:
    BinomialBound::cdf_above(k, n, rate)

# The most errors among `cases` for which the bound proves the Clopper–Pearson limit at `level`
# is at most `tolerance`, or -1 when not even none does. Found by bisection, so a returned
# cutoff is verified; if the bound is not monotone in the count it may be lower than need be.
def certified_cutoff(cases: i64, level: f64, tolerance: f64) -> i64:
    BinomialBound::lower_cutoff(cases, level, tolerance)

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
    # Zero marks a share requiring exact arithmetic. These form a suffix.
    planned = while true |count: mutable usize = levels.len, cutoffs| -> count:
        break if count == 0 or levels[count - 1] > 0.0
        count -= 1
        cutoffs[count] <- -2
    BinomialBound::lower_cutoffs(levels[:planned], cutoffs[:planned], cases, tolerance) can Abort.Panic
