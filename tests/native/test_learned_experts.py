"""Learned experts that run in Elisa alone answer and ask as the Python classes do."""

import ctypes
import os
import random
from collections.abc import Callable, Hashable, Sequence
from pathlib import Path
from typing import Any

import pytest

from nca import native
from nca.abi import Contract, Manifest, Module
from nca.learning.discovery import Corrected, Decoded, Decoder, FeatureTree, JointFeature, TreeStateEncoder, _Decision
from nca.learning.numeric import RegionsEncoder
from nca.learning.polynomial import PolynomialEncoder
from nca.learning.projections import ProjectionEncoder, PrototypeEncoder
from nca.learning.regional import RegionalPolicy
from nca.objects import Constructor

HERE = Path(__file__).parent


class Description:
    """What the Elisa program reads: whole numbers, and reals of which they say how many."""

    def __init__(self) -> None:
        self.numbers: list[int] = []
        self.reals: list[float] = []

    def vector(self, value: Any) -> None:
        flat = flattened(value)
        self.numbers.append(len(flat))
        self.reals.extend(flat)


def flattened(value: Any) -> list[float]:
    return [number for part in value for number in flattened(part)] if isinstance(value, tuple) else [float(value)]


class Counting:
    """An expert that says for each threshold a start and how many of the numbers that it is given are above it."""

    def __init__(self, arity: int, width: int, starts: Sequence[float], thresholds: Sequence[float],
                 inputs: tuple[str, ...], calls: list[int]) -> None:
        self.width, self.starts, self.thresholds, self.calls = width, starts, thresholds, calls
        self.manifest = Manifest("counting", "1", Contract(inputs, f"v{width}"), cost=1.0, effects=frozenset())

    def invoke(self, *inputs: Any) -> Any:
        self.calls[0] += 1
        seen = [number for value in inputs for number in flattened(value)]
        made = tuple(start + float(sum(number > threshold for number in seen))
                     for start, threshold in zip(self.starts, self.thresholds, strict=True))
        return made if self.width else made[0]


class Graph:
    """Random experts, each made of some that came before it, as Python objects and as a description."""

    def __init__(self, source: random.Random) -> None:
        self.random, self.arity, self.calls = source, source.randint(1, 2), [0]
        self.rows = [tuple(float(source.randint(0, 3)) for _ in range(self.arity)) for _ in range(source.randint(1, 9))]
        self.experts: list[Any] = []
        self.hosted, self.learned = Description(), Description()
        for width in (0, 2, *(source.choice((0, 2, 3)) for _ in range(source.randint(1, 3)))):
            self.host(("x",) * self.arity, width)
        # Heads for what the host's experts say.
        for width in (0, 2, 3):
            self.host((f"v{width}",), source.choice((0, 2)))
        self.count = len(self.experts)

    def host(self, inputs: tuple[str, ...], width: int) -> None:
        starts, thresholds = ([float(self.random.randint(0, 2)) for _ in range(width or 1)] for _ in range(2))
        self.experts.append(Counting(len(inputs), width, starts, thresholds, inputs, self.calls))
        self.hosted.numbers.append(len(inputs))
        self.hosted.vector(tuple(starts))
        self.hosted.vector(tuple(thresholds))

    def whole(self, fits: Callable[[Contract], bool] = lambda contract: True) -> int:
        """One of the experts that take a case."""
        return self.random.choice([place for place, expert in enumerate(self.experts)
                                   if expert.manifest.contract.inputs == ("x",) * self.arity and fits(expert.manifest.contract)])

    def keys(self, feature: Module) -> list[Hashable]:
        """Some of what a feature says of the cases, and now and then what it does not say."""
        said = list(dict.fromkeys(feature.invoke(*row) for row in self.rows))
        return self.random.sample(said, self.random.randint(0, len(said)))

    def label(self, width: int) -> Any:
        numbers = tuple(float(self.random.randint(0, 3)) for _ in range(width or 1))
        return numbers if width else numbers[0]

    def table(self, feature: Module, width: int) -> dict[Hashable, Any]:
        table = {key: self.label(width) for key in self.keys(feature)}
        self.learned.numbers.append(len(table))
        for key, label in table.items():
            self.learned.vector(key)
            self.learned.vector(label)
        return table

    def add(self, kind: str) -> None:
        self.experts.append(getattr(self, kind)())

    def decoded(self) -> Module:
        head = self.random.choice([place for place, expert in enumerate(self.experts)
                                   if len(expert.manifest.contract.inputs) == 1 and expert.manifest.contract.inputs[0] != "x"])
        contract = self.experts[head].manifest.contract
        try:
            feature = self.whole(lambda found: found.output == contract.inputs[0])
        except IndexError:
            return self.labelled()
        self.learned.numbers += [0, feature, head]
        return Decoded(self.experts[feature], self.experts[head], Contract(("x",) * self.arity, contract.output))

    def labelled(self) -> Module:
        place, width = self.whole(), self.random.choice((0, 2, 3))
        self.learned.numbers += [1, place, 0]
        feature = self.experts[place]
        table, fallback = self.table(feature, width), self.label(width)
        self.learned.vector(fallback)
        contract = feature.manifest.contract
        return Decoded(feature, Decoder(Contract((contract.output,), f"v{width}"), table, fallback, 0.0),
                       Contract(contract.inputs, f"v{width}"))

    def products(self) -> Module:
        place = self.whole(lambda contract: contract.output in ("v2", "v3"))
        dimension, degree = int(self.experts[place].manifest.contract.output[1:]), self.random.randint(1, 3)
        self.learned.numbers += [1, place, 1, dimension, degree, 50]
        return PolynomialEncoder(self.experts[place], dimension, degree, max_terms=50, cost=0.0)

    def measured(self, dimensions: tuple[str, ...]) -> tuple[Any, int]:
        place = self.whole(lambda contract: contract.output in dimensions)
        return self.experts[place], place

    def projection(self) -> Module:
        measurement, place = self.measured(("v2", "v3"))
        direction = tuple(self.random.gauss(0.0, 1.0) for _ in range(int(measurement.manifest.contract.output[1:])))
        self.learned.numbers += [1, place, 2]
        self.learned.vector(direction)
        return ProjectionEncoder(measurement, direction, 0.0)

    def cuts(self) -> Module:
        projections = [place for place, expert in enumerate(self.experts) if isinstance(expert, ProjectionEncoder)]
        place = self.random.choice([*projections, self.measured(("v0",))[1]])
        cuts = tuple(sorted({self.random.choice((1.0, 2.0, self.random.gauss(1.0, 2.0))) for _ in range(self.random.randint(1, 4))}))
        self.learned.numbers += [1, place, 3]
        self.learned.vector(cuts)
        return RegionsEncoder(self.experts[place], cuts, 0.0)

    def nearest(self) -> Module:
        measurement, place = self.measured(("v2", "v3"))
        dimension = int(measurement.manifest.contract.output[1:])
        centers = tuple(self.label(dimension) for _ in range(self.random.randint(1, 4)))
        self.learned.numbers += [1, place, 4, dimension]
        self.learned.vector(centers)
        return PrototypeEncoder(measurement, centers, 0.0)

    def joint(self) -> Module:
        left, right = self.whole(), self.whole()
        self.learned.numbers += [2, left, right]
        return JointFeature(self.experts[left], self.experts[right], 0.0)

    def corrected(self) -> Module:
        place = self.whole(lambda contract: contract.output in ("v0", "v2", "v3"))
        feature, incumbent = self.whole(), self.experts[place]
        self.learned.numbers += [3, place, feature]
        return Corrected(incumbent, self.experts[feature],
                         self.table(self.experts[feature], int(incumbent.manifest.contract.output[1:])), 0.0)

    def regional(self) -> Module:
        incumbent, feature = self.whole(), self.whole()
        output = self.experts[incumbent].manifest.contract.output
        regions = {key: self.whole(lambda contract: contract.output == output) for key in self.keys(self.experts[feature])}
        self.learned.numbers += [4, incumbent, feature, len(regions)]
        for key, place in regions.items():
            self.learned.vector(key)
            self.learned.numbers.append(place)
        return RegionalPolicy(self.experts[incumbent], self.experts[feature],
                              {key: self.experts[place] for key, place in regions.items()}, 0.0)

    def tree(self) -> Module:
        places = [self.whole() for _ in range(self.random.randint(1, 3))]
        features, width, coded = [self.experts[place] for place in places], self.random.choice((0, 2)), self.random.random() < 0.3
        nodes, targets = [_Decision(self.label(width), ())], []
        for node in nodes:
            targets.append([])
            if len(nodes) < 8 and self.random.random() < 0.8:
                node.feature = self.random.randrange(len(features))
                for key in self.keys(features[node.feature]):
                    node.children[key] = _Decision(self.label(width), ())
                    targets[-1].append((key, len(nodes)))
                    nodes.append(node.children[key])
        self.learned.numbers += [5, len(places), *places, len(nodes)]
        for code, (node, children) in enumerate(zip(nodes, targets, strict=True)):
            self.learned.numbers += [-1 if node.feature is None else node.feature, int(coded)]
            if coded:
                self.learned.numbers.append(code)
            else:
                self.learned.vector(node.fallback)
            if node.feature is not None:
                self.learned.numbers.append(len(children))
                for key, target in children:
                    self.learned.vector(key)
                    self.learned.numbers.append(target)
        manifest = Manifest("tree", "1", Contract(("x",) * self.arity, f"v{width}"), cost=1.0, effects=frozenset())
        tree = FeatureTree(features, nodes[0], manifest)
        if not coded:
            return tree
        return TreeStateEncoder(tree, Constructor("states", str(len(self.experts)), 0, "codes"),
                                {node: code for code, node in enumerate(nodes)}, 0.0)


KINDS = ("decoded", "labelled", "products", "projection", "cuts", "nearest", "joint", "corrected", "regional", "tree")


@pytest.fixture(scope="module")
def answering(tmp_path_factory: pytest.TempPathFactory) -> Any:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to build the experts of the test")
    library = tmp_path_factory.mktemp("learned") / "learned_answers.so"
    native.build_expert(Path(compiler), HERE / "learned_answers.elisa", Path(runtime), library)
    return ctypes.CDLL(str(library)).learned_answers


def told(answering: Any, graph: Graph) -> tuple[list[list[float]], int]:
    """What the Elisa program says of each case, and how often it asked the host's experts."""
    learned = len(graph.experts) - graph.count
    numbers = [graph.count, learned, len(graph.rows), graph.arity, *graph.hosted.numbers, *graph.learned.numbers]
    reals = [*(number for row in graph.rows for number in row), *graph.hosted.reals, *graph.learned.reals]
    answers, lengths, calls = (ctypes.c_double * 100000)(), (ctypes.c_int64 * len(graph.rows))(), ctypes.c_int64()
    answering.restype = ctypes.c_int64
    size = ctypes.c_size_t
    answered = answering((ctypes.c_int64 * len(numbers))(*numbers), size(len(numbers)), (ctypes.c_double * len(reals))(*reals),
                         size(len(reals)), answers, size(len(answers)), lengths, size(len(lengths)), ctypes.byref(calls))
    assert answered == len(graph.rows)
    said, first = [], 0
    for length in lengths:
        said.append(answers[first:first + length])
        first += length
    return said, calls.value


def expected(graph: Graph) -> tuple[list[list[float]], int]:
    graph.calls[0] = 0
    return [flattened(graph.experts[-1].invoke(*row)) for row in graph.rows], graph.calls[0]


@pytest.mark.parametrize("kind", KINDS)
def test_answers_and_asks_as_the_python_classes_do(answering: Any, kind: str) -> None:
    for seed in range(60):
        graph = Graph(random.Random(f"{kind}{seed}"))
        for _ in range(seed % 6):
            graph.add(graph.random.choice(KINDS))
        graph.add(kind)
        assert told(answering, graph) == expected(graph), seed
