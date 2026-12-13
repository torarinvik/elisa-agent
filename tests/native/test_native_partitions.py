"""Cuts and intervals fitted in Elisa are those of the Python reference (§36.13, §36.14)."""

import os
import random
from collections.abc import Hashable

import pytest

from nca import native
from nca.learning import numeric
from nca.learning.numeric import purity_tiebreak

pytestmark = pytest.mark.skipif(os.getenv("NCA_NATIVE") == "0", reason="native execution disabled")


def observations(seed: int) -> list[tuple[float, Hashable]]:
    """Ordered observations with repeated numbers, few or many labels, and stretches of one label."""
    generator = random.Random(seed)
    labels: list[Hashable] = ["a", "b", ("c", 1), 4, None][:generator.randint(1, 5)]
    grid = generator.choice([3, 8, 1000])
    drawn = [(float(generator.randrange(grid)), generator.choice(labels) if generator.random() < 0.6 else labels[0])
             for _ in range(generator.randint(2, 60))]
    return sorted(drawn, key=lambda item: item[0])


def test_the_kernel_fits_cuts() -> None:
    module = native.load("episodes")
    assert module is not None and hasattr(module, "fit_split") and hasattr(module, "fit_regions")


@pytest.mark.parametrize("seed", range(300))
def test_the_best_cut_is_the_reference_cut(seed: int) -> None:
    ordered = observations(seed)
    for tie_break in (None, purity_tiebreak):
        assert numeric._best_split(ordered, tie_break) == numeric._best_split_reference(ordered, tie_break)


@pytest.mark.parametrize("seed", range(300))
def test_refined_intervals_are_the_reference_intervals(seed: int) -> None:
    ordered = observations(seed)
    limit = random.Random(seed).choice([1, 2, 3, 5, 100])
    for tie_break in (None, purity_tiebreak):
        for place in (None, numeric.midpoint_boundary):
            assert numeric._region_parameters(ordered, limit, place, tie_break) == (
                numeric._region_parameters_reference(ordered, limit, place, tie_break))


def test_a_callers_own_tie_score_is_asked_in_python() -> None:
    asked: list[int] = []

    def score(left: dict[Hashable, int], right: dict[Hashable, int]) -> float:
        asked.append(1)
        return 0.0

    ordered = [(0.0, "a"), (1.0, "b"), (2.0, "a")]
    assert numeric._best_split(ordered, score) == numeric._best_split_reference(ordered, None)
    assert asked


def test_unordered_or_unbounded_observations_are_refused() -> None:
    from array import array

    module = native.load("episodes")
    assert module is not None
    split = array("q", bytes(32))
    for values, labels in (([1.0, 0.0], [0, 0]), ([0.0, float("nan")], [0, 0]), ([0.0, 1.0], [0, 2]),
                           ([0.0, float("inf")], [0, 1])):
        with pytest.raises(module.EpisodeError):
            module.fit_split(array("d", values), array("q", labels), 2, False, split)
