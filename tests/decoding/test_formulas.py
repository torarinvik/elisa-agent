import itertools
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from random import Random
from typing import Any

import numpy as np
import pytest
from reference import formats
import shares_reference

torch = pytest.importorskip("torch")

from nca.abi import Contract, Manifest
from nca import native
from nca import shares as nca_shares
from nca.ladder import Decision, _lower_values, ladder, refine
from nca.ladder.engine import _above

KERNEL: Any = native.load("decoding")


def no_distribution(k: int, decision: Decision) -> torch.Tensor:
    raise AssertionError("not needed by this account")


@dataclass
class Constant:
    manifest: Manifest
    output: tuple[float, ...]

    def invoke(self, value: Any) -> tuple[float, ...]:
        return self.output


def test_refine_climbs_only_demanded_items() -> None:
    contract = Contract(("x",), "dist")
    rungs = ladder([Constant(Manifest("unsure", "1.0.0", contract, cost=1.0), (0.4, 0.6)),
                    Constant(Manifest("sure", "1.0.0", contract, cost=10.0), (0.01, 0.99))],
                   contract)
    result = refine([0, 0, 0], [rungs] * 3, delta=0.05,
                    certificate=lambda readings, risk, distribution: {0: risk(0, None)})
    assert result.cost == pytest.approx(3 * 1.0 + 10.0)
    assert result.bound == pytest.approx(0.01, abs=1e-6) and not result.abstained
    assert refine([0], [rungs], 0.05,
                  certificate=lambda readings, risk, distribution: None).abstained


@pytest.mark.parametrize("reference", [False, True])
def test_pair_risk_upper_avoids_cancellation_and_underflow(reference: bool) -> None:
    share_module = shares_reference if reference else nca_shares
    rng = np.random.default_rng(2331)
    samples = [[], [1.0, 1e-18], [1e-200, 1e-200], [0.8, 0.8, 0.8],
               *[rng.random(10).tolist() for _ in range(100)]]
    for risks in samples:
        values = [Fraction.from_float(float(r)) for r in risks]
        exact = min(Fraction(1), sum((a * b for a, b in itertools.combinations(values, 2)),
                                    Fraction()))
        bound = share_module.pair_risk_upper(risks)
        assert Fraction.from_float(bound) >= exact
        assert bound <= 1.0
    assert share_module.pair_risk_upper([1.0, 1e-18]) > 0.0
    assert share_module.pair_risk_upper([1e-200, 1e-200]) > 0.0
    assert np.isnan(share_module.pair_risk_upper([float("nan"), 0.2]))
    assert np.isnan(share_module.pair_risk_upper([-0.1, 0.2]))


def above(risks: Sequence[Any]) -> np.ndarray:
    return np.array([_above(risk) for risk in risks], dtype=np.float64)


def below(risks: Sequence[Any]) -> np.ndarray:
    return np.array(_lower_values(risks), dtype=np.float64)


@pytest.mark.parametrize("reference", [False, True])
@pytest.mark.parametrize("mixed", [False, True])
def test_combine_shares_preserves_precise_mixed_inputs(reference: bool, mixed: bool) -> None:
    additions = [np.float16(0.5), np.float32(0.25), np.float64(0.125), 0.0625]
    if mixed:
        additions.extend([Fraction(1, 3), 2**53 + 1])
    shares = [1e-18] * len(additions)
    combined = (shares_reference._combine_shares(shares, additions) if reference else
                KERNEL.combine_shares(np.array(shares), above(additions)))
    for actual, addition in zip(combined, additions, strict=True):
        exact = Fraction.from_float(float(addition)) if isinstance(addition, np.floating) else Fraction(addition)
        assert Fraction.from_float(actual) >= exact + Fraction.from_float(1e-18)


def test_shares_match_the_reference_for_numbers_of_every_kind() -> None:
    random = Random(12)
    for _ in range(400):
        risks = [random.choice((random.random(), 0, 1, 1e-300, np.float32(random.random()), Fraction(random.randint(0, 9), 9),
                                2**53 + 1)) for _ in range(random.randint(0, 9))]
        within = [random.choice((0.0, random.random(), Fraction(1, 3))) for _ in risks]
        shares = KERNEL.markov_shares(above(risks))
        assert shares == shares_reference._markov_shares(risks)
        assert KERNEL.pair_shares(above(risks)) == shares_reference._pair_shares(risks)
        assert KERNEL.combine_shares(np.array(shares), above(within)) == shares_reference._combine_shares(shares, within)
        assert KERNEL.detection_floors(below(risks)) == list(shares_reference._detection_floors(risks))
        assert nca_shares.pair_risk_upper(risks) == pytest.approx(shares_reference.pair_risk_upper(risks), rel=1e-14)


def test_native_prefix_validity_matches_general_parser() -> None:
    native = getattr(KERNEL, "valid_prefix", None)
    if native is None:
        pytest.skip("native prefix validation is not built")
    rng = np.random.default_rng(2034)
    samples = [[], [0], [1], [0, 0], [2, 0, 0], [3, 0, 0, 0], [-1], [2**63 - 1]]
    samples.extend(list(arities) for length in range(1, 7)
                   for arities in itertools.product(range(4), repeat=length))
    samples.extend(rng.integers(-1, 6, size=int(rng.integers(1, 20))).tolist()
                   for _ in range(3000))
    for arities in samples:
        assert native(np.asarray(arities, dtype=np.int64)) == (formats.parse(arities) is not None)
    assert not native(np.full(100_000, 2, dtype=np.int64))
    assert native(np.r_[np.ones(99_999, dtype=np.int64), np.zeros(1, dtype=np.int64)])


def test_native_grouped_argmax_preserves_first_class_ties() -> None:
    native = getattr(KERNEL, "grouped_argmax", None)
    if native is None:
        pytest.skip("native grouped argmax is not built")
    rng = np.random.default_rng(29)
    groups = np.array([7, 2, 7, 2, 9, 2], dtype=np.int64)
    decisions = rng.choice([2, 7, 9], size=100).astype(np.int64)
    for scores in (rng.normal(size=(100, 6)), np.zeros((100, 6)),
                   np.full((100, 6), -np.inf)):
        expected = [max((c for c, g in enumerate(groups) if g == d), key=row.__getitem__)
                    for row, d in zip(scores, decisions)]
        assert native(scores.reshape(-1), groups, decisions) == expected


def test_native_grouped_masses_handles_empty_and_reordered_groups() -> None:

    native = getattr(KERNEL, "grouped_masses", None)
    if native is None:
        pytest.skip("requires the native grouping kernel")
    groups = np.array([2, 0, 2, 3, 0, 2], dtype=np.int64)
    scores = np.arange(18, dtype=np.float64).reshape(3, 6)
    expected = [[sum(row[c] for c in range(6) if groups[c] == g) for g in range(5)]
                for row in scores]
    np.testing.assert_array_equal(np.array(native(scores.reshape(-1), groups, 5)).reshape(3, 5),
                                  expected)
    assert native(np.empty(0), groups, 5) == []
