from random import Random
from typing import Any
import pytest

from nca.stats import DecisionPlans, decision_plan, paired_difference, wilson


def test_wilson_contains_estimate_and_shrinks_with_n() -> None:
    import numpy as np

    low, high = wilson(95, 100)
    assert low < 0.95 < high
    assert high - low > (lambda b: b[1] - b[0])(wilson(950, 1000))
    assert wilson(0, 10)[0] == 0.0 and wilson(10, 10)[1] == pytest.approx(1.0)
    assert wilson(50, 100) == pytest.approx((0.4038, 0.5962), abs=1e-4)
    assert wilson(np.int64(2**39), np.int64(2**40)) == pytest.approx(wilson(2**39, 2**40))


def test_paired_difference() -> None:
    first = [True] * 90 + [False] * 10
    second = [True] * 90 + [True] * 5 + [False] * 5
    mean, low, high = paired_difference(first, second)
    assert mean == pytest.approx(0.05)
    assert 0 < low < mean < high
    assert paired_difference(first, first) == (0.0, 0.0, 0.0)


@pytest.mark.parametrize("first, second", [([], []), ([False], [True]),
                                           ([False, False, False], [True]),
                                           ([False, False], [True, False, True])])
def test_paired_difference_requires_matched_sample_pairs(first: Any, second: Any) -> None:
    with pytest.raises(ValueError, match="equal lengths of at least two"):
        paired_difference(first, second)


@pytest.mark.parametrize("successes, n", [(1, -1), (2, 1), (-1, 2), (1.5, 3), (1, 2.5)])
def test_wilson_rejects_invalid_counts(successes: Any, n: Any) -> None:
    with pytest.raises(ValueError, match="integer counts"):
        wilson(successes, n)


@pytest.mark.parametrize("z", [-1, float("nan"), float("inf")])
def test_intervals_reject_invalid_normal_quantiles(z: Any) -> None:
    with pytest.raises(ValueError, match="z must"):
        wilson(1, 2, z)
    with pytest.raises(ValueError, match="z must"):
        paired_difference([False, True], [True, True], z)


def test_poisson_binomial_matches_enumeration_and_fallback(monkeypatch: pytest.MonkeyPatch) -> None:
    import itertools
    import math

    import numpy as np
    import nca.stats as stats

    rng = np.random.default_rng(412)
    cases = [[], [0, 1], [0.0, 1.0], [-1.0, 0.2, 2.0],
             np.array([0.1, 0.2, 0.3], dtype=np.float16),
             np.array([0.1, 0.2, 0.3], dtype=np.float32)]
    cases += [rng.random(n).tolist() for n in range(1, 9)]
    native = stats._NATIVE
    for probabilities in cases:
        clipped = np.clip(probabilities, 0.0, 1.0).astype(np.float64)
        for observed in range(len(probabilities) + 1):
            outcomes = [(sum(bits), math.prod(p if bit else 1 - p
                         for p, bit in zip(clipped, bits)))
                        for bits in itertools.product((0, 1), repeat=len(clipped))]
            expected = (sum(p for count, p in outcomes if count >= observed),
                        sum(p for count, p in outcomes if count <= observed))
            monkeypatch.setattr(stats, "_NATIVE", None)
            fallback = stats.poisson_binomial_tails(observed, probabilities)
            monkeypatch.setattr(stats, "_NATIVE", native)
            accelerated = stats.poisson_binomial_tails(observed, probabilities)
            assert fallback == pytest.approx(expected, rel=0, abs=2e-15)
            assert accelerated == pytest.approx(fallback, rel=0, abs=2e-15)


def test_native_poisson_binomial_matches_reference() -> None:
    import numpy as np
    import nca.stats as stats

    if stats._NATIVE is None:
        pytest.skip("Elisa statistics kernel is not built")
    assert stats._NATIVE.poisson_binomial_pmf([0.5], []) == []
    rng = np.random.default_rng(413)
    for n in (0, 1, 2, 31, 256, 1000):
        probabilities = rng.random(n)
        expected = stats._poisson_binomial_pmf_reference(probabilities)
        actual = np.asarray(stats._NATIVE.poisson_binomial_pmf(probabilities, 1 - probabilities))
        np.testing.assert_allclose(actual, expected, rtol=1e-14, atol=1e-300)


def test_poisson_binomial_preserves_input_precision(monkeypatch: pytest.MonkeyPatch) -> None:
    import numpy as np
    import nca.stats as stats

    native = stats._NATIVE
    if native is None:
        pytest.skip("Elisa statistics kernel is not built")
    rng = np.random.default_rng(72)
    for dtype in (np.float16, np.float32, np.float64):
        for n in (1, 10, 100):
            probabilities = rng.random(n).astype(dtype)
            monkeypatch.setattr(stats, "_NATIVE", None)
            reference = stats.poisson_binomial_tails(n // 3, probabilities)
            monkeypatch.setattr(stats, "_NATIVE", native)
            assert stats.poisson_binomial_tails(n // 3, probabilities) == reference


def test_poisson_binomial_promotes_reduced_precision_probabilities(monkeypatch: pytest.MonkeyPatch) -> None:
    import numpy as np
    import nca.stats as stats

    native = stats._NATIVE
    for dtype in (np.float16, np.float32):
        probabilities = np.full(1000, 0.1, dtype=dtype)
        promoted = probabilities.astype(np.float64)
        for implementation in (None, native):
            monkeypatch.setattr(stats, "_NATIVE", implementation)
            upper, lower = stats.poisson_binomial_tails(0, probabilities)
            assert upper == 1.0
            assert lower == pytest.approx((1.0 - promoted[0]) ** len(promoted), rel=1e-12)
            assert stats.poisson_binomial_tails(100, probabilities) == \
                stats.poisson_binomial_tails(100, promoted)
        assert stats.poisson_binomial_tails(len(probabilities), probabilities)[1] == 1.0


def test_poisson_binomial_nan_propagates_at_support_edges() -> None:
    import math
    from nca.stats import poisson_binomial_tails

    for observed in (0, 1):
        assert all(math.isnan(p) for p in poisson_binomial_tails(observed, [float("nan")]))


def test_poisson_binomial_upper_bound_against_exact_fractions(monkeypatch: pytest.MonkeyPatch) -> None:
    import math
    from fractions import Fraction

    import numpy as np
    import nca.stats as stats

    rng = np.random.default_rng(894)
    cases = [[], [0.0, 1.0], [1e-200, 1e-200], [0.1, 0.3, 0.7]]
    cases += [np.array([0.1, 0.3, 0.7], dtype=dtype)
              for dtype in (np.float16, np.float32, np.longdouble)]
    cases += [rng.random(int(rng.integers(1, 9))).tolist() for _ in range(100)]
    native = stats._NATIVE
    for probabilities in cases:
        pmf = [Fraction(1)]
        for value in probabilities:
            p = Fraction(*value.as_integer_ratio())
            old = pmf
            pmf = [Fraction(0)] * (len(old) + 1)
            for i, mass in enumerate(old):
                pmf[i] += (1 - p) * mass
                pmf[i + 1] += p * mass
        for observed in range(len(probabilities) + 1):
            exact = sum(pmf[observed:])
            answers = []
            for implementation in (None, native):
                monkeypatch.setattr(stats, "_NATIVE", implementation)
                bound = stats.poisson_binomial_upper_bound(observed, probabilities)
                assert Fraction.from_float(bound) >= exact
                assert bound <= 1.0
                answers.append(bound)
            assert answers[0] == answers[1]
    assert stats.poisson_binomial_upper_bound(2, [1e-200, 1e-200]) > 0.0
    sparse = [1e-200, 1e-200] + [0.0] * 8
    for implementation in (None, native):
        monkeypatch.setattr(stats, "_NATIVE", implementation)
        assert stats.poisson_binomial_upper_bound(2, sparse) > 0.0
        assert stats.poisson_binomial_upper_bound(8, sparse) == 0.0
    assert math.isnan(stats.poisson_binomial_upper_bound(0, [float("nan")]))
    assert stats.poisson_binomial_upper_bound(-1, []) == 1.0
    assert stats.poisson_binomial_upper_bound(1, []) == 0.0
    for implementation in (None, native):
        monkeypatch.setattr(stats, "_NATIVE", implementation)
        with np.errstate(under="raise"):
            assert stats.poisson_binomial_upper_bound(1, [1.0]) == 1.0
            assert stats.poisson_binomial_upper_bound(2, [1e-200, 1e-200]) > 0.0


def test_upper_bound_with_many_deterministic_events(monkeypatch: pytest.MonkeyPatch) -> None:
    from fractions import Fraction
    import nca.stats as stats

    probabilities = [0.0] * 1000 + [1.0] * 3 + [0.25, 0.75]
    native = stats._NATIVE
    for implementation in (None, native):
        monkeypatch.setattr(stats, "_NATIVE", implementation)
        assert stats.poisson_binomial_upper_bound(3, probabilities) == 1.0
        assert stats.poisson_binomial_upper_bound(6, probabilities) == 0.0
        assert Fraction.from_float(stats.poisson_binomial_upper_bound(4, probabilities)) >= Fraction(13, 16)
        assert Fraction.from_float(stats.poisson_binomial_upper_bound(5, probabilities)) >= Fraction(3, 16)


def test_format_upper_bound_never_rounds_down() -> None:
    import math
    import random
    from decimal import Decimal, Inexact, localcontext
    from nca.stats import format_upper_bound

    rng = random.Random(3519)
    values = [0.0, 1.0, 0.515417709566158, 1e-5, math.ulp(0.0)]
    values += [rng.random() * 10 ** rng.randrange(-300, 1) for _ in range(100)]
    for digits in (1, 3, 8):
        for value in values:
            assert Decimal(format_upper_bound(value, digits)) >= Decimal.from_float(value)
    assert format_upper_bound(0.515417709566158) == "0.516"
    assert format_upper_bound(math.nan) == "nan"
    with localcontext() as context:
        context.traps[Inexact] = True
        assert format_upper_bound(0.515417709566158) == "0.516"
    with pytest.raises(ValueError, match="digits"):
        format_upper_bound(0.5, 0)


@pytest.mark.parametrize("reference", [False, True])
def test_pair_gap_sum_avoids_cancellation(reference: bool, monkeypatch: pytest.MonkeyPatch) -> None:
    import numpy as np
    import nca.stats as stats

    if reference:
        monkeypatch.setattr(stats, "_NATIVE", None)
    risks = [1.0] + [0.0] * 8 + [1e-18]
    assert stats.pair_gap_sum(risks, 9) == pytest.approx(1e-18, rel=1e-15, abs=0)
    assert stats.pair_gap_sum(risks, 10) == 0.0
    assert stats.pair_gap_sum([], 1) == 0.0
    rng = np.random.default_rng(141)
    for n in (1, 2, 10, 100):
        values = rng.random(n)
        for gap in (1, 3, 10):
            expected = sum(values[i] * values[j] for i in range(n) for j in range(i + gap, n))
            assert stats.pair_gap_sum(values, gap) == pytest.approx(expected, rel=1e-14, abs=1e-300)
    for values, gap in (([0.1], 0), ([-0.1], 1), ([float("nan")], 1), ([[0.1]], 1)):
        with pytest.raises(ValueError):
            stats.pair_gap_sum(values, gap)


def test_native_poisson_binomial_handles_sparse_and_nonfinite_inputs() -> None:
    import numpy as np
    import nca.stats as stats

    if stats._NATIVE is None:
        pytest.skip("Elisa statistics kernel is not built")
    rng = np.random.default_rng(19)
    for n in (0, 1, 10, 100):
        for _ in range(30):
            probabilities = rng.choice([0.0, 0.0, 0.0, 0.1, 0.5, 1.0, float("nan")], n)
            expected = stats._poisson_binomial_pmf_reference(probabilities)
            actual = stats._NATIVE.poisson_binomial_pmf(probabilities, 1 - probabilities)
            np.testing.assert_array_equal(actual, expected)


def test_native_poisson_binomial_certain_events_shift_distribution() -> None:
    import numpy as np
    import nca.stats as stats

    if stats._NATIVE is None:
        pytest.skip("Elisa statistics kernel is not built")
    for probabilities in ([1.0] * 100, [0.0, 1.0, 0.1, 1.0, 0.2, 0.0],
                          [1.0, 1e-320, 0.5, 1.0], [1.0, float("nan"), 0.0, 1.0]):
        values = np.asarray(probabilities)
        expected = stats._poisson_binomial_pmf_reference(values)
        actual = stats._NATIVE.poisson_binomial_pmf(values, 1 - values)
        np.testing.assert_array_equal(actual, expected)


def test_clopper_pearson_upper_matches_closed_form_and_sample_sizes() -> None:
    from nca.stats import binomial_cdf, clopper_pearson_upper

    # With no errors the bound is 1 - alpha^(1/n) (section 17.6).
    for n in (14, 59, 299):
        assert clopper_pearson_upper(0, n, 0.05) == pytest.approx(1 - 0.05 ** (1 / n), abs=1e-6)
    upper = clopper_pearson_upper(3, 100, 0.1)
    assert binomial_cdf(3, 100, upper) == pytest.approx(0.1, abs=1e-6)
    assert clopper_pearson_upper(0, 0, 0.1) == 1.0


@pytest.mark.parametrize("reference", [False, True])
def test_clopper_pearson_numerically_bounds_exact_limit(
        reference: bool, monkeypatch: pytest.MonkeyPatch) -> None:
    import math
    from fractions import Fraction
    import nca.stats as stats

    if reference:
        monkeypatch.setattr(stats, "_NATIVE", None)
    for n in range(1, 13):
        for k in range(n):
            for alpha in (0.01, 0.05, 0.1, 0.5, 0.9):
                bound = stats.clopper_pearson_upper(k, n, alpha)
                p = Fraction.from_float(bound)
                exact_cdf = sum((Fraction(math.comb(n, i)) * p**i * (1 - p)**(n - i)
                                 for i in range(k + 1)), Fraction())
                assert exact_cdf <= Fraction.from_float(alpha)
    # The previous result, float(0.95), lies below the exact one-trial limit.
    bound = stats.clopper_pearson_upper(0, 1, 0.05)
    assert Fraction.from_float(bound) >= 1 - Fraction.from_float(0.05)
    assert stats.clopper_pearson_upper(3, 100, 0.9) < 0.03
    for k, n, alpha in ((-1, 2, 0.1), (3, 2, 0.1), (0, -1, 0.1), (0, 2, 0.0)):
        with pytest.raises(ValueError):
            stats.clopper_pearson_upper(k, n, alpha)


def test_zero_error_native_bound_matches_fallback(monkeypatch: pytest.MonkeyPatch) -> None:
    import nca.stats as stats

    native = stats._NATIVE
    if getattr(native, "clopper_zero_upper", None) is None:
        pytest.skip("Elisa zero-error bound is not built")
    for n in (1, 100, 1000, 100_000):
        for alpha in (0.01, 0.1, 0.9):
            monkeypatch.setattr(stats, "_NATIVE", None)
            expected = stats.clopper_pearson_upper(0, n, alpha)
            monkeypatch.setattr(stats, "_NATIVE", native)
            assert stats.clopper_pearson_upper(0, n, alpha) == expected


def test_nonzero_native_bound_matches_fallback(monkeypatch: pytest.MonkeyPatch) -> None:
    """Both bounds round every operation up, in different orders, so they agree to rounding, not to the bit."""
    import math

    import nca.stats as stats

    native = stats._NATIVE
    if getattr(native, "clopper_upper", None) is None:
        pytest.skip("Elisa confidence bound is not built")
    for n, k in ((2, 1), (10, 1), (10, 5), (10, 9), (50, 3), (50, 49)):
        for alpha in (0.01, 0.1, 0.9):
            monkeypatch.setattr(stats, "_NATIVE", None)
            expected = stats.clopper_pearson_upper(k, n, alpha)
            monkeypatch.setattr(stats, "_NATIVE", native)
            assert math.isclose(stats.clopper_pearson_upper(k, n, alpha), expected, rel_tol=1e-12, abs_tol=0.0)


@pytest.mark.parametrize("reference", [False, True])
def test_clopper_pearson_high_precision_inputs_are_conservative(
        reference: bool, monkeypatch: pytest.MonkeyPatch) -> None:
    import math
    from fractions import Fraction
    import nca.stats as stats

    if reference:
        monkeypatch.setattr(stats, "_NATIVE", None)
    alphas = (Fraction(1, 10), Fraction(1, 3), Fraction(1, 2) - Fraction(1, 2**60))
    thresholds = (Fraction(1, 2) - Fraction(1, 2**60),
                  Fraction(1, 2) + Fraction(1, 2**60), Fraction(9, 10))
    for n, k in ((1, 0), (2, 1), (10, 3)):
        for alpha in alphas:
            bound = stats.clopper_pearson_upper(k, n, alpha)
            p = Fraction.from_float(bound)
            cdf = sum((Fraction(math.comb(n, i)) * p**i * (1 - p)**(n - i)
                       for i in range(k + 1)), Fraction())
            assert cdf <= alpha
            for threshold in thresholds:
                exact = sum((Fraction(math.comb(n, i)) * threshold**i *
                             (1 - threshold)**(n - i) for i in range(k + 1)), Fraction())
                if stats.clopper_pearson_within(k, n, alpha, threshold):
                    assert exact < alpha
                if stats.clopper_pearson_exceeds(k, n, alpha, threshold):
                    assert exact > alpha


@pytest.mark.parametrize("reference", [False, True])
def test_clopper_pearson_early_rejection_is_sound(
        reference: bool, monkeypatch: pytest.MonkeyPatch) -> None:
    import math
    from fractions import Fraction
    import nca.stats as stats

    if reference:
        monkeypatch.setattr(stats, "_NATIVE", None)
    for n in range(1, 10):
        for k in range(n + 1):
            for delta in (0.0, 0.05, 0.25, 0.5, 0.9):
                alpha = 0.1
                if stats.clopper_pearson_exceeds(k, n, alpha, delta):
                    p = Fraction.from_float(delta)
                    exact_cdf = sum((Fraction(math.comb(n, i)) * p**i * (1 - p)**(n - i)
                                     for i in range(k + 1)), Fraction())
                    assert exact_cdf > Fraction.from_float(alpha)


@pytest.mark.parametrize("reference", [False, True])
def test_clopper_pearson_direct_acceptance_is_sound(
        reference: bool, monkeypatch: pytest.MonkeyPatch) -> None:
    import math
    from fractions import Fraction
    import nca.stats as stats

    if reference:
        monkeypatch.setattr(stats, "_NATIVE", None)
    for n in range(1, 10):
        for k in range(n + 1):
            for delta in (0.05, 0.25, 0.5, 0.9, 0.95):
                alpha = 0.1
                if stats.clopper_pearson_within(k, n, alpha, delta):
                    p = Fraction.from_float(delta)
                    exact_cdf = sum((Fraction(math.comb(n, i)) * p**i * (1 - p)**(n - i)
                                     for i in range(k + 1)), Fraction())
                    assert exact_cdf < Fraction.from_float(alpha)
    assert not stats.clopper_pearson_within(0, 1, 0.05, float("nan"))


def test_binomial_cdf_outside_count_support() -> None:
    from nca.stats import binomial_cdf

    for n in (0, 1, 10):
        for rate in (0.0, 0.25, 1.0):
            assert binomial_cdf(-1, n, rate) == 0.0
            assert binomial_cdf(n, n, rate) == 1.0
            assert binomial_cdf(n + 10, n, rate) == 1.0
    with pytest.raises(ValueError, match="trial count"):
        binomial_cdf(0, -1, 0.5)


def test_poisson_binomial_tails_outside_count_support() -> None:
    from nca.stats import poisson_binomial_tails

    for probabilities in ([], [0.1, 0.2, 0.3]):
        assert poisson_binomial_tails(-1, probabilities) == (1.0, 0.0)
        assert poisson_binomial_tails(-10, probabilities) == (1.0, 0.0)
        assert poisson_binomial_tails(len(probabilities) + 1, probabilities) == (0.0, 1.0)


def test_certify_stops_at_first_failure() -> None:
    from nca.ladder import certify

    # (answered, wrong), most cautious first; the third fails, so the fourth
    # is never reached even though it would pass.
    assert certify([(100, 0), (150, 1), (200, 30), (300, 0)], 0.05, 0.1) == [0, 1]
    assert certify([(10, 0)], 0.05, 0.1) == []
    assert certify([(10, 0), (300, 0)], 0.05, 0.1, order=[1, 0]) == [1]
    assert certify([(1, 0)], 0.95, 0.05) == []


def test_certification_order_puts_certifiable_candidates_first() -> None:
    from nca.ladder import certification_order

    assert certification_order([(10, 0), (300, 3), (300, 30)], 0.1) == [1, 2, 0]


def test_finite_audit_family_budget_is_not_overspent() -> None:
    import math
    from nca.stats import family_audit_alpha

    for count in (1, 2, 3, 6, 100):
        level = family_audit_alpha(0.1, count)
        assert 0 < level <= 0.1 / count
        assert math.fsum([level] * count) <= 0.1
    assert family_audit_alpha(0.1, 1) == 0.1
    for total, count in ((0, 2), (1, 2), (float("nan"), 2), (0.1, 0), (0.1, 1.5),
                          (float.fromhex("0x0.0000000000001p-1022"), 2)):
        with pytest.raises(ValueError):
            family_audit_alpha(total, count)


def test_family_shares_are_maximal_exact_lower_bounds() -> None:
    import math
    from fractions import Fraction
    from nca.stats import family_audit_alpha

    tiny = math.ulp(0.0)
    pairs = [(units * tiny, count) for units in range(1, 21) for count in range(1, 21)]
    pairs += [(total, count) for total in (0.05, 0.1, math.nextafter(1.0, 0.0), 1e-300)
              for count in (1, 2, 3, 10, 2**53 + 1, 10**200, 10**500)]
    for total, count in pairs:
        target = Fraction(total) / count
        if target < Fraction(tiny):
            with pytest.raises(ValueError, match="underflow"):
                family_audit_alpha(total, count)
        else:
            level = family_audit_alpha(total, count)
            assert 0 < Fraction(level) <= target
            assert Fraction(math.nextafter(level, math.inf)) > target
            assert Fraction(level) * count <= Fraction(total)  # rounded_family_budget
    assert family_audit_alpha(2 * tiny, 2) == tiny
    with pytest.raises(ValueError):
        family_audit_alpha(0.05, True)


def test_native_binomial_bound_is_above_and_near_the_exact_cdf() -> None:
    import math
    import random
    from fractions import Fraction

    import nca.stats as stats

    bound = getattr(stats._NATIVE, "binomial_cdf_upper", None)
    if bound is None:
        pytest.skip("Elisa binomial bound is not built")
    generator = random.Random(0)
    for _ in range(600):
        n = generator.choice([1, 2, 3, 7, 30, 120])
        k = generator.randrange(n + 1)
        rate = generator.choice([generator.random(), generator.random() ** 6, 1 - generator.random() ** 6,
                                 5e-324, 1e-300, 1 - 2 ** -53, 0.5])
        chance, miss = Fraction(rate), 1 - Fraction(rate)
        exact = sum(math.comb(n, j) * chance ** j * miss ** (n - j) for j in range(k + 1))
        found = Fraction(bound(k, n, rate))
        assert exact <= found <= 1
        if exact > Fraction(1, 10 ** 300) and found < 1:
            assert found <= exact * (1 + Fraction(1, 10 ** 9))
    assert bound(-1, 0, 0.0) == 0.0
    assert bound(0, 10**12, 0.5) == math.nextafter(0.0, 1.0)
    # Many trials stay within k steps and within the range of a double.
    assert 0.5 < bound(10 ** 6, 10 ** 9, 1e-3) < 0.5006
    assert 0.0 < bound(300, 16384, 0.05) < 1e-99


def test_cutoff_pruning_matches_unpruned_search_at_split_boundaries() -> None:
    from math import nextafter

    from nca import stats

    native = stats._NATIVE
    if not hasattr(native, "certified_cutoff"):
        pytest.skip("the statistics kernel is not built")

    def unpruned(cases: int, level: float, rate: float) -> int:
        if native.binomial_cdf_upper(0, cases, rate) >= level:
            return -1
        low, high = 0, cases
        while high - low > 1:
            middle = (low + high) // 2
            if native.binomial_cdf_upper(middle, cases, rate) < level:
                low = middle
            else:
                high = middle
        return low

    for cases in (1, 31, 128, 1025):
        for level in (0.001, 0.125, 0.5, 0.875):
            for split in (2, 4, 8, 16):
                boundary = (1 - level) / split
                for rate in (nextafter(boundary, 0.0), boundary, nextafter(boundary, 1.0)):
                    assert stats.certified_cutoff(cases, level, rate) == unpruned(cases, level, rate)

    cases, rate = 1_000_000, 0.0001
    plans = DecisionPlans(ahead=8)
    for index in range(8):
        planned = plans.plan(0.5, index, 1, cases, rate)
        assert planned is not None
        level, cutoff = planned
        assert cutoff == stats.certified_cutoff(cases, level, rate) == unpruned(cases, level, rate)


def test_native_cutoff_is_the_bisection_of_the_bound(monkeypatch: pytest.MonkeyPatch) -> None:
    import random

    import nca.stats as stats

    native = stats._NATIVE
    if getattr(native, "certified_cutoff", None) is None:
        pytest.skip("Elisa cutoff search is not built")
    generator = random.Random(1)
    certified = 0
    for _ in range(120):
        cases = generator.choice([1, 2, 9, 64, 300, 1000])
        alpha, threshold = generator.choice([0.3, 0.05, 1e-4]), generator.choice([0.5, 0.1, 0.02])
        found = stats.certified_cutoff(cases, alpha, threshold)
        assert -1 <= found < cases
        # The cutoff is certified, and one more error is not.
        assert found < 0 or stats.clopper_pearson_within(found, cases, alpha, threshold)
        assert found + 1 >= cases or not stats.clopper_pearson_within(found + 1, cases, alpha, threshold)
        monkeypatch.setattr(stats, "_NATIVE", None)
        reference = stats.certified_cutoff(cases, alpha, threshold)
        monkeypatch.setattr(stats, "_NATIVE", native)
        # The reference rounds in another order, so a borderline count may fall either way.
        assert abs(found - reference) <= 1
        certified += found >= 0
    assert 20 < certified < 120


def test_native_family_share_is_the_exact_rounded_down_quotient() -> None:
    import math
    import random
    from fractions import Fraction
    from nca import stats

    share = getattr(stats._NATIVE, "audit_share", None)
    if share is None:
        pytest.skip("the statistics kernel is not built")
    draw = random.Random(7)
    pairs = [(draw.random() * 10.0 ** -draw.randrange(0, 270) or 0.5, draw.randrange(1, 2**53)) for _ in range(4000)]
    pairs += [(total, count) for total in (1e-280, 0.1, math.nextafter(1.0, 0.0)) for count in (1, 3, 2**53)]
    for total, count in pairs:
        level = share(total, count)
        assert Fraction(level) * count <= Fraction(total) < Fraction(math.nextafter(level, 1.0)) * count


def test_a_planned_decision_is_its_steps_taken_one_at_a_time() -> None:
    import random
    from nca import stats
    from nca.retention.sampled import decision_level

    if getattr(stats._NATIVE, "decision_cutoff", None) is None:
        pytest.skip("the statistics kernel is not built")
    draw = random.Random(11)
    for _ in range(400):
        confidence, tolerance = draw.uniform(1e-6, 0.5), draw.uniform(1e-3, 0.3)
        index, stages, cases = draw.randrange(0, 5000), draw.randint(1, 4), draw.choice([1, 30, 500, 16384])
        planned = stats.decision_plan(confidence, index, stages, cases, tolerance)
        level = stats.family_audit_alpha(decision_level(confidence, index), stages)
        assert planned == (level, stats.certified_cutoff(cases, level, tolerance))
    # Outside what the kernel settles exactly, the caller is told to take the steps itself.
    for arguments in ((0.05, 2**26, 1, 100, 0.01), (0.05, 0, 1, None, 0.01), (1e-300, 0, 1, 100, 0.01),
                      (0.05, 0, 1, 100, 1.0)):
        assert stats.decision_plan(*arguments) is None


@pytest.mark.parametrize("seed", range(6))
def test_decisions_planned_ahead_are_those_planned_one_at_a_time(seed: int) -> None:
    """A ``DecisionPlans`` table answers each decision, in order, out of order and after its terms change, as
    ``decision_plan`` does."""
    drawn = Random(seed)
    plans = DecisionPlans(ahead=drawn.randint(1, 9))
    terms = (drawn.choice([0.05, 0.01, 1e-6]), drawn.randint(1, 3), drawn.choice([1, 50, 16384]), drawn.choice([0.01, 0.2]))
    for index in [*range(40), *drawn.sample(range(200), 20)]:
        if drawn.random() < 0.1:
            terms = (drawn.choice([0.05, 0.01, 1e-6]), drawn.randint(1, 3), drawn.choice([1, 50, 16384]),
                     drawn.choice([0.01, 0.2]))
        confidence, stages, cases, tolerance = terms
        assert plans.plan(confidence, index, stages, cases, tolerance) == decision_plan(
            confidence, index, stages, cases, tolerance)


@pytest.mark.parametrize("confidence, first", [(0.05, 0), (1e-278, 0), (0.99, 2**26 - 64)])
def test_cutoff_table_preserves_split_boundaries_and_underflow(confidence: float, first: int) -> None:
    from nca import stats
    if not hasattr(stats._NATIVE, "decision_cutoffs"):
        pytest.skip("the statistics kernel is not built")
    plans = DecisionPlans(ahead=64)
    for index in range(first, first + 64):
        assert plans.plan(confidence, index, 3, 600, 0.02) == decision_plan(confidence, index, 3, 600, 0.02)
