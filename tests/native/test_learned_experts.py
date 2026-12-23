"""Learned experts that run in Elisa alone answer and ask as the Python classes do."""

import ctypes
import os
import random
from collections.abc import Callable, Hashable, Sequence
from dataclasses import replace
from itertools import accumulate
from pathlib import Path
from typing import Any, TypeVar

import pytest

from nca import native
from nca.abi import Calls, Contract, Manifest, Module
from nca.learning.affine import AffineAdapter
from nca.learning.discovery import Corrected, Decoded, Decoder, FeatureTree, JointFeature, TreeStateEncoder, _Decision, combined
from nca.learning.features import AppliedFeature
from nca.learning.numeric import RegionsEncoder
from nca.learning.polynomial import PolynomialEncoder
from nca.learning.projections import ProjectionEncoder, PrototypeEncoder
from nca.learning.regional import RegionalPolicy
from nca.learning.retention.acquisition_objects import store_acquired_model, store_acquired_models
from nca.learning.retention.tree_objects import tree_object
from nca.learning.vector import VectorAffineAdapter
from nca.objects import Constructor, Primitive, Ref, Store, canonical, contract_data, digest, manifest_data
from nca.packages import install
from nca.value_codec import encode_value

HERE = Path(__file__).parent


class Description:
    """What the Elisa program reads: whole numbers, reals of which they say how many, and how keys and labels are spelled."""

    def __init__(self) -> None:
        self.numbers: list[int] = []
        self.reals: list[float] = []
        self.texts: list[bytes] = []

    def vector(self, value: Any) -> None:
        flat = flattened(value)
        self.numbers.append(len(flat))
        self.reals.extend(flat)

    def key(self, value: Any) -> None:
        self.vector(value)
        self.texts.append(canonical(encode_value(value)))


def flattened(value: Any) -> list[float]:
    return [number for part in value for number in flattened(part)] if isinstance(value, tuple) else [float(value)]


class Counting:
    """An expert that says for each threshold a start and how many of the numbers that it is given are above it."""

    calls = 0

    def __init__(self, inputs: Sequence[str], width: int, starts: Sequence[float], thresholds: Sequence[float]) -> None:
        self.arguments = {"inputs": list(inputs), "width": width, "starts": starts, "thresholds": thresholds}
        self.width, self.starts, self.thresholds = width, starts, thresholds
        self.manifest = Manifest(f"counting/{digest(self.arguments)}", "1", Contract(tuple(inputs), f"v{width}"), cost=1.0,
                                 effects=frozenset(("counts", "adds") if width == 2 else ("counts",)))

    def invoke(self, *inputs: Any) -> Any:
        Counting.calls += 1
        seen = [number for value in inputs for number in flattened(value)]
        made = tuple(start + float(sum(number > threshold for number in seen))
                     for start, threshold in zip(self.starts, self.thresholds, strict=True))
        return made if self.width else made[0]


class Graph:
    """Random experts, each made of some that came before it, as Python objects and as a description."""

    def __init__(self, source: random.Random, *, coded: bool = True) -> None:
        self.random, self.arity, self.coded = source, source.randint(1, 2), coded
        # What the last expert costs besides its parts, and that of each learned one.
        self.overhead, self.overheads = 0.0, []
        self.rows = [tuple(float(source.randint(0, 3)) for _ in range(self.arity)) for _ in range(source.randint(1, 9))]
        self.experts: list[Any] = []
        self.hosted, self.learned = Description(), Description()
        for width in (0, 2, *(source.choice((0, 2, 3)) for _ in range(source.randint(1, 3)))):
            self.host(("x",) * self.arity, width)
        # Heads for what the host's experts say.
        for width in (0, 2, 3):
            self.host((f"v{width}",), source.choice((0, 2)))
        for inputs in (("v0", "v2"), ("v2", "v0", "v2")):
            self.host(inputs, source.choice((0, 2)))
        self.count = len(self.experts)

    def host(self, inputs: tuple[str, ...], width: int) -> None:
        starts, thresholds = ([float(self.random.randint(0, 2)) for _ in range(width or 1)] for _ in range(2))
        self.experts.append(Counting(inputs, width, starts, thresholds))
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
            self.learned.key(key)
            self.learned.key(label)
        return table

    def add(self, kind: str) -> None:
        self.overhead = self.random.choice((0.0, 0.25, 1))
        self.experts.append(getattr(self, kind)())
        self.overheads.append(self.overhead)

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
        self.learned.key(fallback)
        contract = feature.manifest.contract
        return Decoded(feature, Decoder(Contract((contract.output,), f"v{width}"), table, fallback, self.overhead),
                       Contract(contract.inputs, f"v{width}"))

    def products(self) -> Module:
        place = self.whole(lambda contract: contract.output in ("v2", "v3"))
        dimension, degree = int(self.experts[place].manifest.contract.output[1:]), self.random.randint(1, 3)
        self.learned.numbers += [1, place, 1, dimension, degree, 50]
        return PolynomialEncoder(self.experts[place], dimension, degree, max_terms=50, cost=self.overhead)

    def measured(self, dimensions: tuple[str, ...]) -> tuple[Any, int]:
        place = self.whole(lambda contract: contract.output in dimensions)
        return self.experts[place], place

    def projection(self) -> Module:
        measurement, place = self.measured(("v2", "v3"))
        direction = tuple(self.random.gauss(0.0, 1.0) for _ in range(int(measurement.manifest.contract.output[1:])))
        self.learned.numbers += [1, place, 2]
        self.learned.vector(direction)
        return ProjectionEncoder(measurement, direction, self.overhead)

    def cuts(self) -> Module:
        projections = [place for place, expert in enumerate(self.experts) if isinstance(expert, ProjectionEncoder)]
        place = self.random.choice([*projections, self.measured(("v0",))[1]])
        cuts = tuple(sorted({self.random.choice((1.0, 2.0, self.random.gauss(1.0, 2.0))) for _ in range(self.random.randint(1, 4))}))
        self.learned.numbers += [1, place, 3]
        self.learned.vector(cuts)
        return RegionsEncoder(self.experts[place], cuts, self.overhead)

    def nearest(self) -> Module:
        measurement, place = self.measured(("v2", "v3"))
        dimension = int(measurement.manifest.contract.output[1:])
        centers = tuple(self.label(dimension) for _ in range(self.random.randint(1, 4)))
        self.learned.numbers += [1, place, 4, dimension]
        self.learned.vector(centers)
        return PrototypeEncoder(measurement, centers, self.overhead)

    def fitted(self, adapter: Any, place: int) -> Module:
        """A fitted map on what an expert says."""
        feature = self.experts[place]
        return Decoded(feature, adapter, replace(feature.manifest.contract, output=adapter.manifest.contract.output))

    def line(self) -> Module:
        projections = [place for place, expert in enumerate(self.experts) if isinstance(expert, ProjectionEncoder)]
        place = self.random.choice([*projections, self.measured(("v0",))[1]])
        slope, offset = self.random.gauss(0.0, 1.0), float(self.random.randint(-2, 2))
        self.learned.numbers += [1, place, 5]
        self.learned.vector((slope, offset))
        return self.fitted(AffineAdapter(Contract((self.experts[place].manifest.contract.output,), "v0"), slope, offset, self.overhead), place)

    def mapped(self) -> Module:
        measurement, place = self.measured(("v2", "v3"))
        width, made = int(measurement.manifest.contract.output[1:]), self.random.choice((2, 3))
        weights = [self.label(made) for _ in range(width + 1)]
        self.learned.numbers += [1, place, 6, width]
        self.learned.vector(tuple(weights))
        return self.fitted(VectorAffineAdapter(Contract((f"v{width}",), f"v{made}"), weights, self.overhead), place)

    def combined(self) -> Module:
        head = self.random.choice([place for place, expert in enumerate(self.experts) if expert.manifest.contract.inputs[0] == "v2"
                                   or expert.manifest.contract.inputs[:2] == ("v0", "v2")])
        parts = [self.whole(lambda contract, wanted=wanted: contract.output == wanted)  # type: ignore[misc]
                 for wanted in self.experts[head].manifest.contract.inputs]
        self.learned.numbers += [6, head, len(parts), *parts]
        return AppliedFeature(self.experts[head], [self.experts[place] for place in parts])

    def joint(self) -> Module:
        left, right = self.whole(), self.whole()
        self.learned.numbers += [2, left, right]
        return JointFeature(self.experts[left], self.experts[right], self.overhead)

    def corrected(self) -> Module:
        place = self.whole(lambda contract: contract.output in ("v0", "v2", "v3"))
        feature, incumbent = self.whole(), self.experts[place]
        self.learned.numbers += [3, place, feature]
        return Corrected(incumbent, self.experts[feature],
                         self.table(self.experts[feature], int(incumbent.manifest.contract.output[1:])), self.overhead)

    def regional(self) -> Module:
        incumbent, feature = self.whole(), self.whole()
        output = self.experts[incumbent].manifest.contract.output
        regions = {key: self.whole(lambda contract: contract.output == output) for key in self.keys(self.experts[feature])}
        self.learned.numbers += [4, incumbent, feature, len(regions)]
        for key, place in regions.items():
            self.learned.key(key)
            self.learned.numbers.append(place)
        return RegionalPolicy(self.experts[incumbent], self.experts[feature],
                              {key: self.experts[place] for key, place in regions.items()}, self.overhead)

    def tree(self) -> Module:
        places = [self.whole() for _ in range(self.random.randint(1, 3))]
        features, width, coded = [self.experts[place] for place in places], self.random.choice((0, 2)), self.coded and self.random.random() < 0.3
        nodes, targets = [_Decision(self.label(width), ())], []
        for node in nodes:
            targets.append([])
            # A tree declares the effects of the features that it asks, and no store takes one that holds others with effects.
            if len(nodes) < 8 and (self.random.random() < 0.8 or node is nodes[0] and features[0].manifest.effects != frozenset()):
                node.feature = self.random.randrange(len(features))
                for key in self.keys(features[node.feature]):
                    node.children[key] = _Decision(self.label(width), ())
                    targets[-1].append((key, len(nodes)))
                    nodes.append(node.children[key])
        asked = sorted({node.feature for node in nodes if node.feature is not None}) or [0]
        places, features = [places[place] for place in asked], [features[place] for place in asked]
        for node in nodes:
            node.feature = None if node.feature is None else asked.index(node.feature)
        self.learned.numbers += [5, len(places), *places, len(nodes)]
        for code, (node, children) in enumerate(zip(nodes, targets, strict=True)):
            self.learned.numbers += [-1 if node.feature is None else node.feature, int(coded)]
            if coded:
                self.learned.numbers.append(code)
            else:
                self.learned.key(node.fallback)
            if node.feature is not None:
                self.learned.numbers.append(len(children))
                for key, target in children:
                    self.learned.key(key)
                    self.learned.numbers.append(target)
        manifests = [feature.manifest for feature in features if nodes[0].feature is not None]
        manifest = Manifest("learned-feature-tree", "1", Contract(("x",) * self.arity, f"v{width}"), **combined(manifests, slots=0)
                            | {"cost": self.overhead + dearest(features, nodes[0]), "expected_calls": None})
        tree = FeatureTree(features, nodes[0], manifest)
        if not coded:
            return tree
        return TreeStateEncoder(tree, Constructor("states", str(len(self.experts)), 0, "codes"),
                                {node: code for code, node in enumerate(nodes)}, 0.0)


class KeptGraph(Graph):
    """A graph whose experts are kept in a store. Trees are kept as they come, since others are made of kept trees only."""

    def __init__(self, source: random.Random) -> None:
        self.store = Store()
        self.references: dict[int, Ref] = {}
        super().__init__(source, coded=False)

    def host(self, inputs: tuple[str, ...], width: int) -> None:
        super().host(inputs, width)
        expert = self.experts[-1]
        self.keep(self.store.put(Primitive(expert.manifest, f"{__name__}:Counting", expert.arguments, size=8)))

    def keep(self, reference: Ref) -> None:
        """Take what the store makes of a reference in place of the last expert."""
        self.experts[-1] = install(self.store, reference)[0]
        self.references[id(self.experts[-1])] = reference

    def add(self, kind: str) -> None:
        super().add(kind)
        tree = self.experts[-1]
        if isinstance(tree, FeatureTree):
            bindings = store_acquired_models(self.store, tree.features, self.bound, size=lambda expert: 8)
            features = [install(self.store, reference)[index] for reference, index in bindings]
            self.keep(self.store.put(tree_object(self.store, FeatureTree(features, tree.root, tree.manifest), bindings, size=8)))

    def bound(self, expert: Module) -> tuple[Ref, int]:
        return self.references[id(expert)], 0


def dearest(features: Sequence[Module], node: _Decision) -> float:
    """What the dearest way through a tree costs."""
    if node.feature is None:
        return 0.0
    return features[node.feature].manifest.cost + max((dearest(features, child) for child in node.children.values()), default=0.0)


KINDS = ("decoded", "labelled", "products", "projection", "cuts", "nearest", "line", "mapped", "combined", "joint", "corrected", "regional", "tree")


@pytest.fixture(scope="module")
def answering(tmp_path_factory: pytest.TempPathFactory) -> Any:
    compiler, runtime = os.environ.get("ELISA_STAGE1"), os.environ.get("ELISA_RUNTIME_OBJ")
    if not compiler or not runtime:
        pytest.skip("set ELISA_STAGE1 and ELISA_RUNTIME_OBJ to build the experts of the test")
    library = tmp_path_factory.mktemp("learned") / "learned_answers.so"
    native.build_expert(Path(compiler), HERE / "learned_answers.elisa", Path(runtime), library)
    return ctypes.CDLL(str(library)).learned_answers


def told(answering: Any, graph: Graph, references: Sequence[bytes] = (), source: Path | None = None,
         target: Path | None = None, loaded: Ref | None = None) -> tuple[list[list[float]], int] | int:
    """What the Elisa program says of each case, and how often it asked the host's experts, or the number of its refusal."""
    learned = graph.experts[graph.count:]
    numbers = [graph.count, len(learned), len(graph.rows), graph.arity, *graph.hosted.numbers, *graph.learned.numbers]
    reals = [*(number for row in graph.rows for number in row), *graph.hosted.reals, *graph.learned.reals]
    declared = [canonical(said) for expert, overhead in zip(learned, graph.overheads, strict=True)
                for said in (contract_data(expert.manifest.contract), overhead)]
    texts = [*(references or [b""] * graph.count), *declared, *graph.learned.texts, *([] if loaded is None else [loaded.encode()])]
    folders = [b"" if folder is None else str(folder).encode() for folder in (source, target)]
    answers, lengths, calls = (ctypes.c_double * 100000)(), (ctypes.c_int64 * len(graph.rows))(), ctypes.c_int64()
    size, ends = ctypes.c_size_t, list(accumulate(map(len, texts)))
    answering.restype = ctypes.c_int64
    answered = answering((ctypes.c_int64 * len(numbers))(*numbers), size(len(numbers)), (ctypes.c_double * len(reals))(*reals),
                         size(len(reals)), b"".join(texts), size(ends[-1]), (ctypes.c_int64 * len(ends))(*ends), size(len(ends)),
                         folders[0], size(len(folders[0])), folders[1], size(len(folders[1])),
                         answers, size(len(answers)), lengths, size(len(lengths)), ctypes.byref(calls))
    if answered < 0:
        return int(answered)
    assert answered == len(graph.rows)
    assert not folders[0] or answers[len(answers) - 1] == graph.experts[-1].manifest.cost
    said, first = [], 0
    for length in lengths:
        said.append(answers[first:first + length])
        first += length
    return said, calls.value


def expected(graph: Graph) -> tuple[list[list[float]], int]:
    Counting.calls = 0
    return [flattened(graph.experts[-1].invoke(*row)) for row in graph.rows], Counting.calls


Drawn = TypeVar("Drawn", bound=Graph)


def grown(graphs: Callable[[random.Random], Drawn], kind: str, seed: int) -> Drawn:
    """A random graph that ends with an expert of this kind."""
    graph = graphs(random.Random(f"{kind}{seed}"))
    for _ in range(seed % 6):
        graph.add(graph.random.choice(KINDS))
    graph.add(kind)
    return graph


@pytest.mark.parametrize("kind", KINDS)
def test_answers_and_asks_as_the_python_classes_do(answering: Any, kind: str) -> None:
    for seed in range(60):
        graph = grown(Graph, kind, seed)
        assert told(answering, graph) == expected(graph), seed


@pytest.mark.parametrize("kind", KINDS)
def test_keeps_the_objects_that_python_keeps_and_loads_them(answering: Any, kind: str, tmp_path: Path) -> None:
    for seed in range(20):
        graph, folders = grown(KeptGraph, kind, seed), [tmp_path / f"{seed}{name}" for name in "abc"]
        hosted = Store()
        for expert in graph.experts[:graph.count]:
            hosted.put(graph.store.get(graph.references[id(expert)]))
        reference, _ = store_acquired_model(graph.store, graph.experts[-1], graph.bound, size=lambda expert: 8)
        hosted.save(folders[0])
        graph.store.save(folders[1])
        references = [graph.references[id(expert)].encode() for expert in graph.experts[:graph.count]]
        assert told(answering, graph, references, folders[0], folders[2]) == expected(graph), seed
        python, elisa = ({path.name: path.read_bytes() for path in folder.iterdir()} for folder in folders[1:])
        # Python's store also has experts that the last one is not made of.
        assert elisa.items() <= python.items(), seed
        assert any(reference.removeprefix("sha256:") in name for name in elisa), seed


def altered(manifest: Manifest, tree: bool) -> list[Manifest]:
    """Manifests that say something else than this one. What a tree costs besides its features is said nowhere else, so
    only a cost below its dearest way is wrong."""
    contract, effects = manifest.contract, manifest.effects
    others = [replace(manifest, contract=replace(contract, inputs=(*contract.inputs, "x"))),
              replace(manifest, calls=(Calls(3, 5),) if manifest.calls != (Calls(3, 5),) else ()),
              replace(manifest, effects=None if effects is not None else frozenset()),
              replace(manifest, effects=frozenset({"altered"}) | (effects or frozenset()))]
    if tree:
        return others + ([replace(manifest, cost=0.5)] if manifest.cost > 1.0 else [])
    return [*others, replace(manifest, contract=replace(contract, output="other")), replace(manifest, cost=manifest.cost + 0.25)]


@pytest.mark.parametrize("kind", KINDS)
def test_refuses_an_object_whose_manifest_does_not_follow_from_its_parts(answering: Any, kind: str, tmp_path: Path) -> None:
    refused = 0
    for seed in range(6):
        graph = grown(KeptGraph, kind, seed)
        reference, _ = store_acquired_model(graph.store, graph.experts[-1], graph.bound, size=lambda expert: 8)
        kept = graph.store.get(reference)
        assert isinstance(kept, Primitive)
        references = [graph.references[id(expert)].encode() for expert in graph.experts[:graph.count]]
        graph.store.save(tmp_path / f"{seed}")
        assert told(answering, graph, references, tmp_path / f"{seed}", loaded=reference) == expected(graph), seed
        for number, manifest in enumerate(altered(kept.manifest, kind == "tree")):
            arguments = kept.arguments | ({"manifest": manifest_data(manifest)} if "manifest" in kept.arguments else {})
            try:
                other = graph.store.put(replace(kept, manifest=manifest, arguments=arguments))
            except ValueError:
                continue  # Python's store takes no expert that declares less than its parts do.
            graph.store.save(tmp_path / f"{seed}.{number}")
            assert told(answering, graph, references, tmp_path / f"{seed}.{number}", loaded=other) == -10, (seed, manifest)
            refused += 1
    assert refused >= 18
