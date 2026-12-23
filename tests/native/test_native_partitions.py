"""Cuts and intervals fitted in Elisa are those of the Python reference (§36.13, §36.14)."""

from __future__ import annotations

import random
from collections.abc import Callable, Hashable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import pytest
from reference import numeric as reference
from repeated import growth

from nca import native
from nca.abi import Contract, Manifest, Module
from nca.learning import numeric

pytestmark = pytest.mark.skipif(native.load("intervals") is None, reason="needs the native intervals kernel")
CONTRACT = Contract(("Case",), "Number")
HERE = Path(__file__).parent


@dataclass
class Told:
    """An expert that says what a function of the case does."""

    said: Callable[[Any], Any]
    manifest: Manifest = Manifest("told", "1", CONTRACT, 1.0)

    def invoke(self, case: Any) -> Any:
        return self.said(case)


def cases(seed: int) -> tuple[list[tuple[float]], list[Hashable]]:
    """Measured numbers that repeat, few or many labels and stretches of one label."""
    source = random.Random(seed)
    labels: list[Hashable] = ["a", "b", ("c", 1), 4, None][:source.randint(1, 5)]
    grid = source.choice([1, 3, 8, 1000])
    drawn = [(source.randrange(-grid, grid) / source.choice((1, 3)), source.choice(labels) if source.random() < .6 else labels[0])
             for _ in range(source.randint(2, 60))]
    return [(value,) for value, _ in drawn], [label for _, label in drawn]


def shorter(log: list[Any]) -> numeric.SplitTieBreak:
    """A tie score of a caller, which keeps what it was asked and reads the counts in their order."""
    def score(left: Mapping[Hashable, int], right: Mapping[Hashable, int]) -> float:
        log.append((list(left.items()), list(right.items()), right["never seen"]))
        return float(len(left) * 3 - len(right)) + .1 * next(iter(left.values()))
    return score


def low(lower: float, upper: float) -> float:
    return lower + (upper - lower) / 8 or upper


PLACES = (None, numeric.midpoint_boundary, low)


def described(module: Any, seed: int) -> list[Any]:
    rows, labels = cases(seed)
    source, asked = random.Random(seed), []  # type: ignore[var-annotated]
    measure = Told(lambda case: case)
    incumbent: Module = Told(lambda case: None, Manifest("incumbent", "1", Contract(("Case",), "Label"), 1.0))
    ranks = source.choice((None, module.purity_tiebreak, shorter(asked)))
    place, most = source.choice(PLACES), source.choice([1, 2, 3, 5, 100])
    cut = module.propose_partition(incumbent, measure, rows, labels, encoding_cost=1.0, decoder_cost=2.0, place_boundary=place)
    regions = module.propose_regions(incumbent, measure, rows, labels, max_regions=most, encoding_cost=1.0, decoder_cost=0.0,
                                     place_boundary=place, tie_break=ranks)
    encoder = module.fit_partition_encoder(measure, rows, labels, encoding_cost=1.0, place_boundary=place, tie_break=ranks)
    refined = module.fit_regions_encoder(measure, rows, labels, max_regions=most, encoding_cost=1.0, place_boundary=place,
                                         tie_break=ranks)
    told = [[proposal.expert.manifest, repr(proposal.expert.decoder._table), repr(proposal.expert.decoder.fallback),
             [proposal.expert.invoke(value) for value, in rows]] for proposal in (*cut, *regions)]
    return [told, encoder and encoder.boundary, refined.boundaries, [refined.invoke(value) for value, in rows], asked]


def test_cuts_and_intervals_are_those_of_the_reference() -> None:
    for seed in range(1500):
        *found, asked = described(numeric, seed)
        *right, wanted = described(reference, seed)
        assert found == right, seed
        # The reference asks again of the intervals that it left whole.
        assert all(question in wanted for question in asked) and len(asked) <= len(wanted), seed


def test_equal_labels_come_back_as_the_first_measured() -> None:
    proposal, = numeric.propose_regions(Told(str), Told(float), [(3.0,), (0.0,), (1.0,), (2.0,)], [True, 1, 0, False],
                                        max_regions=3, encoding_cost=0.0, decoder_cost=0.0)
    assert repr([proposal.expert.invoke(value) for value in (0.0, 1.0, 2.0, 3.0)]) == "[1, 0, 0, 1]"


@pytest.mark.parametrize(("measured", "place", "rank", "said"), [
    (1, None, None, "finite floats"), (float("nan"), None, None, "finite floats"),
    (None, lambda lower, upper: lower, None, "inside the observed gap"), (None, lambda lower, upper: 1, None, "finite floats"),
    (None, None, lambda left, right: float("inf"), "tie score must be finite")])
def test_what_is_no_number_or_outside_its_gap_is_refused(measured: Any, place: Any, rank: Any, said: str) -> None:
    measure = Told(lambda case: case if measured is None else measured)
    for module in (numeric, reference):
        with pytest.raises(ValueError, match=said):
            module.fit_regions_encoder(measure, [(0.0,), (1.0,), (2.0,)], "aba", max_regions=3, encoding_cost=0.0,
                                       place_boundary=place, tie_break=rank)


def test_what_the_caller_raises_is_raised() -> None:
    def broken(*_: object) -> float:
        raise LookupError("nothing here")

    rows: Sequence[tuple[Any, ...]] = [(0.0,), (1.0,)]
    for measure, place, rank in ((broken, None, None), (float, broken, None), (float, None, broken)):
        with pytest.raises(LookupError):
            numeric.fit_partition_encoder(Told(measure), rows, "ab", encoding_cost=0.0, place_boundary=place, tie_break=rank)


def test_repeated_fits_keep_nothing() -> None:
    setup = f"import sys\nsys.path[:0] = {[str(HERE), str(HERE.parent)]}" + """
from test_native_partitions import Told, cases, numeric, shorter
rows, labels = cases(3)
def fit():
    numeric.fit_regions_encoder(Told(lambda case: case), rows, labels, max_regions=9, encoding_cost=0.0,
                                place_boundary=lambda lower, upper: upper, tie_break=shorter([]))
"""
    assert growth(setup, "fit()", 500, 4000) < .2


def test_unordered_or_unbounded_observations_are_refused() -> None:
    from array import array

    module = native.load("episodes")
    assert module is not None
    split = array("q", bytes(32))
    for values, labels in (([1.0, 0.0], [0, 0]), ([0.0, float("nan")], [0, 0]), ([0.0, 1.0], [0, 2]),
                           ([0.0, float("inf")], [0, 1])):
        with pytest.raises(module.EpisodeError):
            module.fit_regions(array("d", values), array("q", labels), 2, False, split, array("q", bytes(32)))
