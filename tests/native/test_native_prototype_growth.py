"""Prototypes grown natively against the Python that did it before (§36.52 to §36.54)."""

from __future__ import annotations

import random
from typing import Any

import pytest
from reference import projections as reference
from repeated import growth

from nca import native
from nca.abi import Contract, Manifest
from nca.learning import projections

pytestmark = pytest.mark.skipif(native.load("prototypes") is None, reason="needs the native prototypes kernel")


class Vector:
    manifest = Manifest("vector", "1", Contract(("input",), "vector"), effects=frozenset())

    def invoke(self, value: Any) -> Any:
        return value


def test_candidates_are_those_of_the_reference() -> None:
    lengths = set()
    for seed in range(2500):
        source = random.Random(seed)
        width, kinds = source.randrange(4), "abcde"[:source.randint(1, 5)]
        numbers = source.choice(((0.0, 1.0, 2.0, -0.0), (0.0, 1.0, 5.0, 5.5, -3.0, .1), tuple(source.uniform(-1, 1) for _ in range(40))))
        rows = [(tuple(source.choices(numbers, k=width)),) for _ in range(source.randint(2, 24))]
        labels = [source.choice(kinds) for _ in rows]
        by_errors = source.random() < .7
        options: dict[str, Any] = {
            "max_per_category": source.randint(1, 4), "max_centroids": source.randint(1, 12), "max_errors": source.choice((0, 0, 2)),
            "encoding_cost": 1.0, "refinement_steps": source.randrange(4), "allocate_by_errors": by_errors,
            "max_allocation_trials": source.choice((None, 1, 5, 40)) if by_errors else None}
        found, right = (module.fit_prototype_features(Vector(), rows, labels, **options) for module in (projections, reference))
        assert [one.expert.centers for one in found] == [one.expert.centers for one in right], seed  # type: ignore[attr-defined]
        assert [one.constructors for one in found] == [one.constructors for one in right], seed
        lengths.add(len(found))
    assert len(lengths) > 12


def test_a_case_is_measured_once_and_must_fit() -> None:
    class Counting(Vector):
        asked = 0

        def invoke(self, value: Any) -> Any:
            self.asked += 1
            return value

    measurement, rows = Counting(), [((float(place % 3),),) for place in range(12)]
    grown = projections.fit_prototype_features(measurement, rows, [place % 2 for place in range(12)], max_per_category=3, max_centroids=6,
                                               max_errors=0, encoding_cost=0.0)
    assert len(grown) == 3 and measurement.asked == 12
    for bad, reason in (([((1.0,),), ((1.0, 2.0),)], "inconsistent"), ([((1e308,),), ((-1e308,),)], "finite range")):
        with pytest.raises(ValueError, match=reason):
            projections.fit_prototype_features(Vector(), bad, ["a", "b"], max_per_category=2, max_centroids=2, max_errors=0, encoding_cost=0.0)


def test_repeated_growing_keeps_nothing() -> None:
    setup = """
import random
from nca.learning.projections import _grown
source = random.Random(1)
values = [(source.random(), source.random()) for _ in range(60)]
labels = [source.randrange(4) for _ in values]
"""
    assert growth(setup, "_grown(values, labels, (4, 12, 0, 2, True, 20))", 100, 1200) < .3
