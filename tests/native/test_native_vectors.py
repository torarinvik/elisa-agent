"""Representations of vectors learned natively against the Python that did it before (§36.20 to §36.54)."""

from __future__ import annotations

import random
from array import array
from collections.abc import Callable
from typing import Any

import pytest
from reference import projections as reference
from repeated import growth
from without_kernel import without_kernel

from nca import native
from nca.abi import Contract, Manifest
from nca.learning import projections
from nca.learning.numeric import midpoint_boundary
from nca.learning.observed import FLOATS

pytestmark = pytest.mark.skipif(native.load("vectors") is None, reason="needs the native vectors kernel")


class Vector:
    """Says what it was given, and counts how often it was asked."""

    manifest = Manifest("vector", "1", Contract(("input",), "vector"), effects=frozenset())

    def __init__(self) -> None:
        self.asked: list[Any] = []

    def invoke(self, value: Any) -> Any:
        self.asked.append(value)
        return value


class Incumbent:
    manifest = Manifest("incumbent", "1", Contract(("input",), "output"), effects=frozenset())

    def invoke(self, value: Any) -> int:
        return 0


class Longer(tuple[float, ...]):
    """A tuple of another kind, which counts as one."""


def third(lower: float, upper: float) -> float:
    return lower + (upper - lower) / 3


def cases(source: random.Random) -> list[tuple[Any]]:
    """Cases whose vectors are equally long and finite, but for some with one that is not."""
    width, count = source.choice((0, 1, 1, 2, 2, 3, 4)), source.randint(2, 14)
    values = source.choice(((0.0, 1.0, 2.0, -0.0), (0.5, -1.25, 3.0, .1, 1e-300), tuple(source.uniform(-1, 1) for _ in range(40)),
                            (1e308, -1e308, 0.0), (1e155, -3e154, 2.0), (5e-324, -1e-320, 3e-311, 1e-200)))
    rows = [tuple(source.choices(values, k=width)) for _ in range(count)]
    if source.random() < .2:
        rows[source.randrange(count)] = source.choice((Longer(source.choices(values, k=width)), (*rows[0], 1.0), (float("nan"),) * width,
                                                       (1,) * width, [0.0] * width, None, (float("inf"),) * width))
    return [(row,) for row in rows]


def told(fit: Callable[..., Any], *arguments: Any, **options: Any) -> tuple[Any, ...]:
    """What was fitted, or how it was refused."""
    try:
        found = fit(*arguments, **options)
    except ValueError as error:
        return "refused", str(error)
    except OverflowError:
        return "refused", "overflow"
    proposals = found if isinstance(found, list) else [found]
    if proposals and isinstance(proposals[0], str):
        return tuple(proposals)
    return tuple((one.expert.manifest, one.constructors, labels(one.expert)) if hasattr(one, "expert") else one and one.manifest
                 for one in proposals)


def labels(expert: Any) -> Any:
    return (expert.decoder._table, expert.decoder.fallback) if hasattr(expert, "decoder") else None


def alike(name: str, seed: int, *arguments: Any, asks_alike: bool = True, **options: Any) -> tuple[Any, ...]:
    """Fits natively and as before, and gives what both say."""
    mine, theirs = Vector(), Vector()
    found = told(getattr(projections, name), *(mine if one is Vector else one for one in arguments), **options)
    right = told(getattr(reference, name), *(theirs if one is Vector else one for one in arguments), **options)
    if "refused" in right:
        # Several faults of one call may be met in another order.
        assert found[0] == "refused", (seed, found, right)
    else:
        assert found == right, seed
        assert not asks_alike or mine.asked == theirs.asked, seed
    return right


def test_directions_and_cuts_are_those_of_the_reference() -> None:
    lengths = set()
    for seed in range(1500):
        source = random.Random(seed)
        rows = cases(source)
        names = [source.choice(source.choice(("ab", "abcd"))) for _ in rows]
        lengths.add(len(alike("fit_projection_encoders", seed, Vector, rows, names, limit=source.randint(1, 5), projection_cost=1.0)))
        options: dict[str, Any] = {
            "limit": source.randint(1, 5), "projection_cost": 1.0, "encoding_cost": 2.0, "decoder_cost": source.choice((0.0, 3)),
            "place_boundary": source.choice((None, None, midpoint_boundary, third, lambda low, high: low)),
            "reuse_observations": source.random() < .5}
        found = alike("propose_projections", seed, Incumbent(), Vector, rows, names, **options)
        lengths.add(len(found))
        degrees = source.choices((1, 2, 3), k=source.randint(1, 2))
        alike("propose_polynomial_partitions", seed, Incumbent(), Vector, rows, names, degrees=degrees, max_terms=source.choice((1, 9, 40)),
              lifting_cost=.5, asks_alike=not options["reuse_observations"], **options)
    assert len(lengths) > 4


def test_regressions_are_those_of_the_reference() -> None:
    lengths = set()
    for seed in range(1200):
        source = random.Random(seed)
        rows = cases(source)
        feedback = [source.uniform(-1, 1) if source.random() < .5 else sum(row[0] or (1.0,)) if isinstance(row[0], tuple) else 1.0 for row in rows]
        if source.random() < .05:
            feedback[-1] = source.choice((1, float("nan")))
        alike("fit_regression_projection", seed, Vector, rows, feedback, projection_cost=1.0)
        reuse = source.random() < .5
        if rows[0] == ((),):
            # Vectors without numbers have no products. The others are asked at most once, and must have none either.
            continue
        found = alike("fit_polynomial_regression_features", seed, Vector, rows, feedback, max_degree=source.randint(1, 4),
                      max_terms=source.choice((1, 5, 30)), max_error=source.choice((0.0, 1e-9, .3)), lifting_cost=1.0, projection_cost=1.0,
                      reuse_observations=reuse)
        lengths.add(len(found))
    assert len(lengths) > 3


def test_prototypes_are_those_of_the_reference() -> None:
    fitted = set()
    for seed in range(1500):
        source = random.Random(seed)
        rows = cases(source)
        names = [source.choice("abc") for _ in rows]
        found = alike("fit_prototype_encoder", seed, Vector, rows, names, max_centroids=source.randint(1, 9), encoding_cost=1.0,
                      centers_per_category=source.randint(1, 4), refinement_steps=source.randrange(4))
        fitted.add(str(found[0]))
    assert len(fitted) > 400


def test_grown_prototypes_are_those_of_the_reference() -> None:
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


def test_growing_measures_a_case_once() -> None:
    measurement, rows = Vector(), [((float(place % 3),),) for place in range(12)]
    grown = projections.fit_prototype_features(measurement, rows, [place % 2 for place in range(12)], max_per_category=3, max_centroids=6,
                                               max_errors=0, encoding_cost=0.0)
    assert len(grown) == 3 and len(measurement.asked) == 12
    for bad, reason in (([((1.0,),), ((1.0, 2.0),)], "inconsistent"), ([((1e308,),), ((-1e308,),)], "finite range")):
        with pytest.raises(ValueError, match=reason):
            projections.fit_prototype_features(Vector(), bad, ["a", "b"], max_per_category=2, max_centroids=2, max_errors=0, encoding_cost=0.0)


def test_encoders_say_what_the_reference_says() -> None:
    for seed in range(1500):
        source = random.Random(seed)
        width = source.randrange(5)
        scale = source.choice((1.0, 1e154, 1e-200, 1e-320, 1e308))
        numbers = [source.uniform(-1, 1) * scale for _ in range(8)] + [0.0, -0.0]
        value: Any = source.choice((tuple, Longer))(source.choices(numbers, k=width))
        if source.random() < .15:
            value = source.choice(((*value, 1.0), list(value), None, (*value[1:], 1), (*value[1:], float("inf"))))
        direction = tuple(source.choices(numbers, k=width))
        centers = tuple(tuple(source.choices(numbers, k=width)) for _ in range(source.randint(1, 5)))
        for encoder, settings in (("ProjectionEncoder", (direction, 0)), ("PrototypeEncoder", (centers, 0))):
            found, right = (told(lambda module=module: repr(getattr(module, encoder)(Vector(), *settings).invoke(value)))  # noqa: B023
                            for module in (projections, reference))
            assert found == right or found == ("refused", "projection exceeds finite range") and "sum" in right[1] + "sum" * (right[1] == "overflow"), seed
        found, right = (told(lambda module=module: repr(module.PolynomialEncoder(Vector(), width, 1 + seed % 3, max_terms=60, cost=0).invoke(value)))  # noqa: B023
                        for module in (projections, reference))
        assert found == right, seed


def test_monomials_and_their_budget_are_those_of_the_reference() -> None:
    for width in range(6):
        for degree in range(1, 6):
            for most in (1, 4, 5, 20, 55, 400):
                found, right = (told(lambda module=module: repr(module.PolynomialEncoder(Vector(), width, degree, max_terms=most, cost=0).terms))  # noqa: B023
                                for module in (projections, reference))
                assert found == right, (width, degree, most)
    huge = projections.PolynomialEncoder(Vector(), 0, 1 << 70, max_terms=1 << 80, cost=0)
    assert huge.terms == () and huge.degree == 1 << 70
    with pytest.raises(ValueError, match="budget"):
        projections.PolynomialEncoder(Vector(), 1 << 40, 1 << 40, max_terms=1 << 62, cost=0)


def test_places_that_are_none_multiply_nothing() -> None:
    kernel = native.required("vectors")
    for offsets, indices in (([], []), ([1], []), ([0, 2], [0]), ([0, -1, 1], [0]), ([0, 1], [-1]), ([0, 1], [1]), ([0, 2, 1], [0])):
        assert kernel.multiply_vector((2.0,), 1, array("q", offsets), array("q", indices), *FLOATS) == []
    assert kernel.multiply_vector((2.0,), 1, array("q", [0, 0, 2]), array("q", [0, 0]), *FLOATS) == [1.0, 4.0]


def test_what_the_caller_raises_comes_through() -> None:
    class Failing(Vector):
        def invoke(self, value: Any) -> Any:
            super().invoke(value)
            if len(self.asked) > 4:
                raise KeyError("no more")
            return value

    rows = [((float(place),),) for place in range(4)]
    for reuse in (False, True):
        measurement = Failing()
        if reuse:
            measurement.asked = [None]
        with pytest.raises(KeyError, match="no more"):
            projections.propose_projections(Incumbent(), measurement, rows, "aabb", limit=1, projection_cost=0, encoding_cost=0,
                                            decoder_cost=0, reuse_observations=reuse)
        assert len(measurement.asked) == 5

    def refusing(lower: float, upper: float) -> float:
        raise LookupError("nowhere")

    with pytest.raises(LookupError, match="nowhere"):
        projections.propose_projections(Incumbent(), Vector(), rows, "aabb", limit=1, projection_cost=0, encoding_cost=0, decoder_cost=0,
                                        place_boundary=refusing)


def test_nothing_is_learned_without_the_kernel() -> None:
    rows = [((0.0,),), ((1.0,),)]
    with without_kernel("vectors"):
        for fit in (lambda: projections.fit_projection_encoders(Vector(), rows, "ab", limit=1, projection_cost=0),
                    lambda: projections.fit_regression_projection(Vector(), rows, [0.0, 1.0], projection_cost=0)):
            with pytest.raises(RuntimeError, match="vectors"):
                fit()


def test_fitting_keeps_no_memory() -> None:
    prepare = """
import random
from nca.abi import Contract, Manifest
from nca.learning import projections
class Expert:
    def __init__(self, output):
        self.manifest, self.invoke = Manifest("expert", "1", Contract(("input",), output), effects=frozenset()), lambda value: value
vector, incumbent, source = Expert("vector"), Expert("output"), random.Random(5)
rows = [(tuple(source.uniform(-1, 1) for _ in range(6)),) for _ in range(60)]
names, feedback = [source.choice("abcd") for _ in rows], [source.uniform(-1, 1) for _ in rows]
free = dict(projection_cost=0, lifting_cost=0, max_terms=30)
def step():
    projections.propose_polynomial_partitions(incumbent, vector, rows, names, degrees=(1, 2), limit=3, encoding_cost=0, decoder_cost=0,
                                              reuse_observations=True, **free)
    projections.fit_polynomial_regression_features(vector, rows, feedback, max_degree=1, max_error=0, **free)
    projections.fit_prototype_encoder(vector, rows, names, max_centroids=12, encoding_cost=0, centers_per_category=3)
    projections.fit_prototype_features(vector, rows[:20], names[:20], max_per_category=3, max_centroids=9, max_errors=0, encoding_cost=0,
                                       allocate_by_errors=True, max_allocation_trials=8)
    try:
        projections.fit_projection_encoders(vector, [*rows, ((float("nan"),) * 6,)], [*names, "a"], limit=3, projection_cost=0)
    except ValueError:
        pass
"""
    assert growth(prepare, "step()", 30, 600) < .15
