"""Learners that give Elisa values learn from random cases what the Python learners learn."""

import ctypes
import os
import random
from collections.abc import Callable, Hashable, Sequence
from pathlib import Path
from typing import Any

import pytest

from nca import native
from nca.abi import Contract, Manifest, Module
from nca.learning.affine import fit_affine
from nca.learning.discovery import Corrected, Decoder, FeatureTree, _Decision, fit_decoder, joint_features, propose_corrections, train_tree
from nca.learning.numeric import midpoint_boundary, propose_regions
from nca.learning.projections import (
    ProjectionEncoder,
    PrototypeEncoder,
    fit_polynomial_regression_features,
    fit_projection_encoders,
    fit_prototype_encoder,
    fit_prototype_features,
    fit_regression_projection,
    propose_polynomial_partitions,
    propose_projections,
)
from nca.learning.vector import fit_vector_affine

HERE = Path(__file__).parent
FIRST_CODE = 1000
Row = tuple[Any, ...]


class Told:
    """An expert that says something of a case, the place of which is its input."""

    def __init__(self, said: Sequence[Any], output: str, cost: float = 1.0) -> None:
        self.said, self.manifest = said, Manifest(f"told-{output}", "1", Contract(("case",), output), cost=cost, effects=frozenset())

    def invoke(self, *inputs: Any) -> Any:
        return self.said[inputs[0]]


class Lesson:
    """Random cases with few labels, whose vectors are of few numbers so that some are alike."""

    def __init__(self, source: random.Random) -> None:
        self.random = source
        self.cases, self.width = source.randint(2, 14), source.randint(1, 3)
        self.labels = [source.randrange(source.randint(1, 4)) for _ in range(self.cases)]
        span = source.choice((2, 5, 1000))
        self.vectors = [tuple(source.randint(-span, span) / 4 for _ in range(self.width)) for _ in range(self.cases)]
        self.settings = [0] * 8
        self.said: list[int] = []
        self.others = [0.0]
        self.rows: list[Row] = [(case,) for case in range(self.cases)]
        self.measurement, self.incumbent = Told(self.vectors, "vector"), Told(self.labels, "label")

    def feature(self, keys: int) -> list[int]:
        return [self.random.randrange(keys) for _ in range(self.cases)]

    def placing(self) -> Callable[[float, float], float] | None:
        self.settings[1] = self.random.randrange(2)
        return midpoint_boundary if self.settings[1] else None

    def number(self, place: int, low: int, high: int) -> int:
        self.settings[place] = self.random.randint(low, high)
        return self.settings[place]


def work(kind: int, middle: Sequence[float], last: float = 0) -> list[float]:
    return [kind, len(middle), last, *middle]


def table(entries: dict[Any, Any]) -> list[float]:
    return [len(entries), *(number for entry in entries.items() for number in entry)]


def head(decoder: Decoder, first: int = 0) -> list[float]:
    assert isinstance(decoder.fallback, int)
    return work(0, table({first + key: label for key, label in decoder._table.items()}), decoder.fallback)  # type: ignore[operator]


def encoded(encoder: Any) -> list[float]:
    """The work of an encoder and of those that it goes on from."""
    if isinstance(encoder, Told):
        return []
    before = encoded(encoder.measurement)
    if isinstance(encoder, ProjectionEncoder):
        return [*before, *work(2, encoder.direction)]
    if isinstance(encoder, PrototypeEncoder):
        return [*before, *work(4, [number for center in encoder.centers for number in center], len(encoder.centers[0]))]
    if hasattr(encoder, "degree"):
        return [*before, 1, encoder.dimension, encoder.degree, encoder._basis[2]]
    return [*before, *work(3, encoder.boundaries if hasattr(encoder, "boundaries") else (encoder.boundary,))]


def proposed(proposals: Sequence[Any]) -> list[float]:
    """The work of each encoder that is proposed, and of its head if it has one."""
    said: list[float] = []
    for proposal in proposals:
        expert = proposal.expert
        said += [*encoded(expert.feature), *head(expert.decoder, FIRST_CODE)] if hasattr(expert, "decoder") else encoded(expert)
    return said


def directions(lesson: Lesson) -> list[float]:
    encoders = fit_projection_encoders(lesson.measurement, lesson.rows, lesson.labels, limit=lesson.number(0, 1, 4), projection_cost=0.0)
    return [number for encoder in encoders for number in encoded(encoder)]


def cut_directions(lesson: Lesson) -> list[float]:
    return proposed(propose_projections(lesson.incumbent, lesson.measurement, lesson.rows, lesson.labels, limit=lesson.number(0, 1, 4),
                                        projection_cost=0.0, encoding_cost=0.0, decoder_cost=0.0, place_boundary=lesson.placing()))


def cut_products(lesson: Lesson) -> list[float]:
    degrees = [lesson.number(3 + place, 1, 3) for place in range(lesson.number(7, 0, 3))]
    return proposed(propose_polynomial_partitions(
        lesson.incumbent, lesson.measurement, lesson.rows, lesson.labels, degrees=degrees, max_terms=lesson.number(2, 5, 30),
        limit=lesson.number(0, 1, 4), lifting_cost=0.0, projection_cost=0.0, encoding_cost=0.0, decoder_cost=0.0,
        place_boundary=lesson.placing()))


def targets(lesson: Lesson) -> list[float]:
    lesson.others += [float(lesson.random.randint(-3, 3)) for _ in lesson.rows]
    return lesson.others[1:]


def slope(lesson: Lesson) -> list[float]:
    encoder = fit_regression_projection(lesson.measurement, lesson.rows, targets(lesson), projection_cost=0.0)
    return [] if encoder is None else encoded(encoder)


def product_slopes(lesson: Lesson) -> list[float]:
    lesson.others[0] = lesson.random.choice((0.0, 0.5, 2.0))
    return proposed(fit_polynomial_regression_features(
        lesson.measurement, lesson.rows, targets(lesson), max_degree=lesson.number(0, 1, 4), max_terms=lesson.number(1, 1, 12),
        max_error=lesson.others[0], lifting_cost=0.0, projection_cost=0.0))


def prototypes(lesson: Lesson) -> list[float]:
    each = lesson.number(1, 1, 3)
    return encoded(fit_prototype_encoder(lesson.measurement, lesson.rows, lesson.labels, max_centroids=lesson.number(0, each, 8),
                                         encoding_cost=0.0, centers_per_category=each, refinement_steps=lesson.number(2, 0, 3)))


def grown_prototypes(lesson: Lesson) -> list[float]:
    by_wrong = bool(lesson.number(4, 0, 1))
    return proposed(fit_prototype_features(
        lesson.measurement, lesson.rows, lesson.labels, max_per_category=lesson.number(0, 1, 4), max_centroids=lesson.number(1, 1, 12),
        max_errors=lesson.number(2, 0, 2), encoding_cost=0.0, refinement_steps=lesson.number(3, 0, 3), allocate_by_errors=by_wrong,
        max_allocation_trials=(lesson.number(5, 0, 5) or None) if by_wrong else None))


def corrections(lesson: Lesson) -> list[float]:
    said, answers = lesson.feature(4), lesson.feature(4)
    lesson.said = [*said, *(int(answer == label) for answer, label in zip(answers, lesson.labels, strict=True))]
    found = propose_corrections(Told(answers, "label"), [Told(said, "key")], lesson.rows, lesson.labels, correction_cost=0.0,
                                preserve_successes=bool(lesson.number(0, 0, 1)))
    if not found:
        return table({})
    expert = found[0].expert
    assert isinstance(expert, Corrected)
    return table(expert.corrections)


def sets(lesson: Lesson) -> list[float]:
    features = [Told((), str(place)) for place in range(lesson.number(0, 0, 5))]

    def places(feature: Module) -> list[int]:
        return [*places(feature.left), *places(feature.right)] if hasattr(feature, "left") else [int(feature.manifest.contract.output)]

    found = map(places, joint_features(features, max_size=lesson.number(1, 1, 6), limit=lesson.number(2, 1, 40), pair_cost=0.0))
    return [number for members in found for number in (len(members), *members)]


def labels_of_keys(lesson: Lesson) -> list[float]:
    lesson.said = lesson.feature(5)
    return head(fit_decoder(Contract(("key",), "label"), lesson.said, lesson.labels, cost=0.0))


def intervals(lesson: Lesson) -> list[float]:
    lesson.vectors, lesson.width = [vector[:1] for vector in lesson.vectors], 1
    measured = Told([vector[0] for vector in lesson.vectors], "number")
    return proposed(propose_regions(lesson.incumbent, measured, lesson.rows, lesson.labels, max_regions=lesson.number(0, 1, 6),
                                    encoding_cost=0.0, decoder_cost=0.0, place_boundary=lesson.placing()))


def tree(lesson: Lesson) -> list[float]:
    columns = [lesson.feature(lesson.random.randint(1, 4)) for _ in range(lesson.random.randint(0, 4))]
    costs = [lesson.random.choice((0.0, 1.0, 2.5)) for _ in columns]
    lesson.said, lesson.others = [key for column in columns for key in column], [0.0, *costs]
    features = [Told(column, f"key{place}", cost) for place, (column, cost) in enumerate(zip(columns, costs, strict=True))]
    ahead = lesson.number(1, 1, 3)
    grown = train_tree(lesson.incumbent, features, lesson.rows, lesson.labels, max_nodes=lesson.number(0, 1, 20), overhead_cost=0.0,
                       lookahead=ahead, lookahead_budget=lesson.number(2, 1, 60))
    return tree_numbers(grown)


def tree_numbers(grown: FeatureTree) -> list[float]:
    nodes: list[_Decision] = [grown.root]
    for node in nodes:
        nodes += node.children.values()
    asked = sorted({node.feature for node in nodes if node.feature is not None})
    said: list[float] = [*asked]
    for node in nodes:
        assert isinstance(node.fallback, int)
        said += [-1 if node.feature is None else asked.index(node.feature), node.fallback]
        if node.feature is not None:
            said += [len(node.children), *(number for key, child in node.children.items() for number in (key_number(key), nodes.index(child)))]
    return said


def key_number(key: Hashable) -> int:
    assert isinstance(key, int)
    return key


def line(lesson: Lesson) -> list[float]:
    lesson.vectors, lesson.width = [vector[:1] for vector in lesson.vectors], 1
    fitted = fit_affine(Contract(("number",), "number"), [vector[0] for vector in lesson.vectors], targets(lesson), cost=0.0)
    return [5, fitted.slope, fitted.offset]


def affine_map(lesson: Lesson) -> list[float]:
    made = lesson.number(0, 1, 3)
    others = [tuple(float(lesson.random.randint(-3, 3)) for _ in range(made)) for _ in lesson.rows]
    lesson.others += [number for vector in others for number in vector]
    fitted = fit_vector_affine(Contract(("vector",), "vector"), lesson.vectors, others, cost=0.0)
    return work(6, [number for row in fitted.rows() for number in row], lesson.width)


LEARNERS = (directions, cut_directions, cut_products, slope, product_slopes, prototypes, grown_prototypes, corrections, sets,
            labels_of_keys, intervals, tree, line, affine_map)


@pytest.fixture(scope="module")
def fits(tmp_path_factory: pytest.TempPathFactory) -> Any:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to build the learners of the test")
    library = tmp_path_factory.mktemp("learned") / "learned_fits.so"
    native.build_expert(Path(compiler), HERE / "learned_fits.elisa", Path(runtime), library)
    return ctypes.CDLL(str(library)).learned_fits


def told(fits: Any, kind: int, lesson: Lesson) -> list[float] | None:
    """What the Elisa learner says, or nothing where it refuses."""
    numbers = [kind, lesson.cases, lesson.width, *lesson.settings, *lesson.labels, *lesson.said]
    reals = [*(number for vector in lesson.vectors for number in vector), *lesson.others]
    written, size = (ctypes.c_double * 20000)(), ctypes.c_size_t
    fits.restype = ctypes.c_int64
    count = fits((ctypes.c_int64 * len(numbers))(*numbers), size(len(numbers)), (ctypes.c_double * len(reals))(*reals), size(len(reals)),
                 written, size(len(written)))
    return None if count < 0 else written[:count]


@pytest.mark.parametrize("learner", LEARNERS, ids=lambda learner: learner.__name__)
def test_learns_what_the_python_learners_learn(fits: Any, learner: Callable[[Lesson], list[float]]) -> None:
    learned = refused = 0
    for seed in range(300):
        lesson = Lesson(random.Random(f"{learner.__name__}{seed}"))
        try:
            expected = learner(lesson)
        except ValueError:
            expected = None
        assert told(fits, LEARNERS.index(learner), lesson) == expected, seed
        learned, refused = learned + bool(expected), refused + (expected is None)
    assert learned >= 100 and refused <= 200
