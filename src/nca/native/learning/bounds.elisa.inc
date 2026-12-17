# Count tails, confidence limits and the sizing of certification tests (§20.22, §43.7), shared
# by the kernels that plan and decide tests. Every bound rounds outward. Distributions of a sum of
# independent Bernoulli variables update descending, which preserves the preceding row in place.
include "std:elisacore_math.elisa"

def upper_product(a: f64, b: f64) -> f64:
    return 0.0 if a == 0.0 or b == 0.0
    product: f64 = a * b
    return 1.0 if product >= 1.0
    return nextafter(product, 1.0)

def upper_add(a: f64, b: f64) -> f64:
    return b if a == 0.0
    return a if b == 0.0
    total: f64 = a + b
    return 1.0 if total >= 1.0
    return nextafter(total, 1.0)

def upper_power(base: f64, n: i64) -> f64:
    return
        for _ in 0..<63 |value: f64 = 1.0, factor: f64 = base, remaining: i64 = n| -> value:
            break if remaining == 0
            value <- upper_product(value, factor) if remaining % 2 == 1 else value
            remaining <- remaining / 2
            factor <- upper_product(factor, factor) if remaining > 0 else factor

# Upper bisection endpoint for the zero-error Clopper–Pearson limit.
def clopper_zero_upper(n: i64, alpha: f64) -> f64:
    return 1.0 if n <= 0
    return
        for _ in 0..<60 |low: f64 = 0.0, high: f64 = 1.0| -> high:
            mid: f64 = (low + high) / 2.0
            cdf: f64 = 0.0 if mid >= 1.0 else upper_power(nextafter(1.0 - mid, 1.0), n)
            if cdf >= alpha:
                low <- mid
            else:
                high <- mid

# Upper bound on min(1, sum of unordered products) without subtraction.
def pair_risk_upper(risks: view[f64]) -> f64:
    total: f64 =
        for value in risks |total: f64 = 0.0, prefix: f64 = 0.0| -> total:
            total <- upper_add(total, upper_product(prefix, value))
            sum: f64 = prefix + value
            prefix <-
                if prefix == 0.0 or value == 0.0 or sum == -log(0.0):
                    sum
                else:
                    nextafter(sum, -log(0.0))
    total

# Sum products whose indices are separated by at least gap, without subtraction.
def pair_gap_sum(risks: view[f64], gap: i64) -> f64:
    n: i64 = risks.len.i64()
    return 0.0 if gap <= 0 or gap >= n
    return
        for step in 0..<(n - gap) |total: f64 = 0.0, suffix: f64 = 0.0| -> total:
            i: i64 = n - gap - 1 - step
            suffix += risks[i + gap]
            total += risks[i] * suffix

def fixed_event(p: f64, q: f64) -> bool:
    return (p == 0.0 and q == 1.0) or (p == 1.0 and q == 0.0)

# Track the tail directly while retaining only counts below the threshold.
def upper_success_tail(probabilities: view[f64], complements: view[f64], threshold: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
    result: f64 =
        for i in 0..<probabilities.len.i64() |pmf: darray[f64] = [1.0 if j == 0 else 0.0 for j in 0..<threshold], result: f64 = 0.0, active: i64 = 0| -> result:
            p: f64 = probabilities[i]
            q: f64 = complements[i]
            continue if fixed_event(p, q)
            active <- active + 1
            result <- upper_add(result, upper_product(p, pmf[threshold - 1]))
            high: i64 = active if active < threshold else threshold - 1
            for step in 0..<(high + 1):
                k: i64 = high - step
                pmf[k] <- upper_add(upper_product(q, pmf[k]), upper_product(p, pmf[k - 1])) if k > 0 else upper_product(q, pmf[0])
    return result

# Upper bound on P(successes >= observed), using a short count range.
def poisson_binomial_upper(probabilities: view[f64], complements: view[f64], observed: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
    return 1.0 if complements.len != probabilities.len or observed <= 0
    return 0.0 if observed > probabilities.len.i64()
    certain, active =
        for i in 0..<probabilities.len |certain: i64 = 0, active: i64 = 0| -> (certain, active):
            p: f64 = probabilities[i]
            q: f64 = complements[i]
            certain <- certain + 1 if p == 1.0 and q == 0.0 else certain
            active <- active + 1 if not fixed_event(p, q) else active
    return 1.0 if observed <= certain
    return 0.0 if observed - certain > active
    return upper_success_tail(probabilities, complements, observed - certain) if observed - certain < active - (observed - certain)
    assert(active - (observed - certain) >= 0 and complements.len == probabilities.len)
    upper_failure_head(probabilities, complements, active - (observed - certain))

# The chance of at most `width` failures among the events that are not fixed, tracked directly.
def upper_failure_head(probabilities: view[f64], complements: view[f64], width: i64) -> f64 can[Memory.Allocate, Abort.Panic]:
    requires width >= 0 and complements.len == probabilities.len
    pmf: darray[f64] =
        for i in 0..<probabilities.len |pmf: darray[f64] = [1.0 if j == 0 else 0.0 for j in 0..<(width + 1)], active: i64 = 0| -> pmf:
            p: f64 = probabilities[i]
            q: f64 = complements[i]
            continue if fixed_event(p, q)
            active <- active + 1
            high: i64 = active if active < width else width
            for step in 0..<(high + 1):
                k: i64 = high - step
                pmf[k] <- upper_add(upper_product(p, pmf[k]), upper_product(q, pmf[k - 1])) if k > 0 else upper_product(p, pmf[0])
    (upper_add(total, chance) for chance in pmf with total: f64 = 0.0)

# A positive number as mantissa × 2^(-256 × steps), its mantissa kept clear of overflow and underflow.
struct Scaled:
    mantissa: f64
    steps: i64

module BinomialBound:
    private:
        # 2^256, by exact squarings; multiplying or dividing a normal number by it is exact.
        def large() -> f64:
            (value * value for _ in 0..<8 with value: f64 = 2.0)

        # A product of positive finite numbers, rounded up.
        def product_above(left: f64, right: f64) -> f64:
            nextafter(left * right, -log(0.0))

        # The mantissa brought back between 2^-256 and 2^256.
        def settled(value: Scaled) -> Scaled:
            if value.mantissa > large():
                Scaled{mantissa: value.mantissa / large(), steps: value.steps - 1}
            elif value.mantissa < 1.0 / large():
                Scaled{mantissa: value.mantissa * large(), steps: value.steps + 1}
            else:
                value

        # An upper bound on base^n for a base in (0, 1], by squaring.
        def power_above(base: f64, n: i64) -> Scaled:
            requires n >= 0
            for _ in 0..<63 |value: mutable Scaled = Scaled{mantissa: 1.0, steps: 0}, factor: mutable Scaled = Scaled{mantissa: base, steps: 0}, remaining: mutable i64 = n| -> value:
                break if remaining == 0
                value <- settled(Scaled{mantissa: product_above(value.mantissa, factor.mantissa), steps: value.steps + factor.steps}) if remaining % 2 == 1 else value
                remaining <- remaining / 2
                factor <- settled(Scaled{mantissa: product_above(factor.mantissa, factor.mantissa), steps: 2 * factor.steps})

        # An upper bound on the sum over j ≤ k of C(n, j) × odds^j, each term from the one before.
        def odds_sum_above(k: i64, n: i64, odds: f64) -> Scaled:
            requires k >= 0 and k < n
            infinity: f64 = -log(0.0)
            for j in 0..<k |term: mutable f64 = 1.0, total: mutable f64 = 1.0, steps: mutable i64 = 0| -> Scaled{mantissa: total, steps: steps}:
                term <-
                    # Counts past 2^53 need not convert exactly, so they are rounded up too.
                    remaining: f64 = nextafter((n - j).f64(), infinity) if n > 9007199254740992 else (n - j).f64()
                    product_above(term, product_above(nextafter(remaining / (j + 1).f64(), infinity), odds))
                total <- nextafter(total + term, infinity)
                if total > large():
                    term, total, steps <- (nextafter(term / large(), infinity), total / large(), steps - 1)

        # mantissa × 2^(-256 × steps) as a chance: rounded up, and never above one.
        def chance_above(value: Scaled) -> f64:
            for _ in 0..<(value.steps if value.steps > 0 else -value.steps) |chance: mutable f64 = value.mantissa| -> (1.0 if chance >= 1.0 else chance):
                break if (value.steps < 0 and chance >= 1.0) or chance == 0.0
                chance <- nextafter(chance / large(), 1.0) if value.steps > 0 else chance * large()

        # The bound for a chance `success` of no failure in one trial, at least the true one.
        def scaled_cdf_above(k: i64, n: i64, success: f64) -> Scaled:
            requires k >= 0 and k < n and success > 0.0 and success < 1.0
            assert(n >= 0)
            assert(k >= 0 and k < n)
            none: Scaled = power_above(success, n)
            sum: Scaled = odds_sum_above(k, n, nextafter(nextafter(1.0 - success, 1.0) / success, -log(0.0)))
            settled(Scaled{mantissa: product_above(none.mantissa, sum.mantissa), steps: none.steps + sum.steps})

    public:
        # An upper bound on P(Binomial(n, rate) ≤ k): the chance of no failure times the sum, over
        # at most k failures, of the ways to place them times the odds of each. Every operation
        # rounds up, with the failure chance and the no-failure chance both rounded up first, so
        # the bound holds for every rate at least the one given. It takes k steps.
        def cdf_above(k: i64, n: i64, rate: f64) -> f64:
            return 1.0 if rate <= 0.0 or k >= n
            return 0.0 if rate >= 1.0 or k < 0
            success: f64 = nextafter(1.0 - rate, 1.0)
            return 1.0 if not (success > 0.0 and success < 1.0)
            assert(k >= 0 and k < n and success > 0.0 and success < 1.0)
            chance_above(scaled_cdf_above(k, n, success))

def binomial_cdf_upper(k: i64, n: i64, rate: f64) -> f64:
    BinomialBound::cdf_above(k, n, rate)

# The most errors among `cases` for which the bound proves the Clopper–Pearson limit at `level`
# is at most `tolerance`, or -1 when not even none does. Found by bisection, so a returned
# cutoff is verified; if the bound is not monotone in the count it may be lower than need be.
def certified_cutoff(cases: i64, level: f64, tolerance: f64) -> i64:
    return -1 if cases < 1 or not (BinomialBound::cdf_above(0, cases, tolerance) < level)
    while true |low: mutable i64 = 0, high: mutable i64 = cases| -> low:
        break if low + 1 >= high
        if BinomialBound::cdf_above((low + high) / 2, cases, tolerance) < level:
            low <- (low + high) / 2
        else:
            high <- (low + high) / 2

def clopper_upper(k: i64, n: i64, alpha: f64) -> f64 can[Memory.Allocate, Abort.Panic]:
    return 1.0 if n <= 0 or k >= n
    return clopper_zero_upper(n, alpha) if k == 0
    return
        for _ in 0..<60 |low: f64 = 0.0, high: f64 = 1.0| -> high:
            mid: f64 = (low + high) / 2.0
            if binomial_cdf_upper(k, n, mid) >= alpha:
                low <- mid
            else:
                high <- mid

# Shift once for all certain events, descending to preserve the source.
def shifted_by_certain(pmf: mutable darray[f64], certain: i64) -> darray[f64] can[Abort.Panic]:
    return pmf if certain == 0
    for j in 0..<pmf.count |pmf| -> pmf:
        k: i64 = pmf.count.i64() - 1 - j.i64()
        pmf[k] <- 0.0 if k < certain else pmf[k - certain]

def poisson_binomial_pmf(probabilities: view[f64], complements: view[f64]) -> darray[f64] can[Memory.Allocate, Abort.Panic]:
    return [] if complements.len != probabilities.len
    pmf, certain =
        bounded: bool =
            for i in 0..<probabilities.len |valid: bool = true| -> valid:
                p: f64 = probabilities[i]
                q: f64 = complements[i]
                valid <- valid and p >= 0.0 and p <= 1.0 and q >= 0.0 and q <= 1.0
        for i in 0..<probabilities.len |pmf: mutable darray[f64] = [1.0 if j == 0 else 0.0 for j in 0..<(probabilities.len + 1)], active: i64 = 0, certain: i64 = 0| -> (pmf, certain):
            p: f64 = probabilities[i]
            q: f64 = complements[i]
            continue if bounded and p == 0.0 and q == 1.0
            if bounded and p == 1.0 and q == 0.0:
                certain <- certain + 1
                continue
            active <- active + 1
            for j in 0..<(active + 1):
                k: i64 = active - j
                pmf[k] <- pmf[k] * q + pmf[k - 1] * p if k > 0 else pmf[0] * q
    shifted_by_certain(pmf, certain)

# Uncapped upward addition for nonnegative risk-account contributions.
# FastTwoSum detects only downward rounding; exact sums retain their value.
def nonnegative_add_upper(a: f64, b: f64) -> f64:
    infinity: f64 = -log(0.0)
    return log(-1.0) if a != a or b != b or a < 0.0 or b < 0.0
    return b if a == 0.0
    return a if b == 0.0
    return infinity if a == infinity or b == infinity
    larger: f64 = a if a >= b else b
    smaller: f64 = b if a >= b else a
    total: f64 = larger + smaller
    nextafter(total, infinity) if total != infinity and smaller - (total - larger) > 0.0 else total

def negative_log_upper(level: f64) -> f64:
    return log(-1.0) if level != level or level <= 0.0 or level >= 1.0
    # No reciprocal: every positive binary64 input has a finite logarithm.
    # Outward rounding assumes libm's error is within the adjacent value.
    return nextafter(-log(level), -log(0.0))

# The largest binary64 no greater than total / audits, for a count that binary64 holds exactly
# and a total far enough from underflow that the fused remainder keeps its sign.
def audit_share(total: f64, audits: i64) -> f64:
    requires audits >= 1 and audits <= 9007199254740992
    requires total >= 1.0e-280 and total < 1.0
    level: f64 = total / audits.f64()
    nextafter(level, 0.0) if fma(level, audits.f64(), -total) > 0.0 else level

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
            settle(levels[:viable], cutoffs[:viable], cases, tolerance, 0, cases)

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
