"""Native keeping of graphs of learned parts, and trees as tables, against the Python that they replaced."""

from __future__ import annotations

import copy
import random
from collections.abc import Callable
from typing import Any

import pytest
from reference import retained_graphs as reference
from repeated import growth
from without_kernel import without_kernel

from nca import native
from nca.abi import Contract, Manifest
from nca.learning.discovery import FeatureTree, _Decision
from nca.learning.retention.graphs import chosen_exports, keep_graph
from nca.learning.retention.tree_objects import load_tree, tree_object
from nca.objects import Store, manifest_data

pytestmark = pytest.mark.skipif(native.load("graphs") is None, reason="needs the native kernel")
MANIFEST = Manifest("tree", "1", Contract(("source",), "answer"))
LABELS = (None, True, 1.5, 0, 7, -2 ** 70, "a", "é", (), ("a", (1, None)))


class Part:
    """A part of a graph, equal to every other, so that only which object it is tells it from them."""

    def __init__(self, name: int) -> None:
        self.name = name
        self.parts: tuple[Part, ...] = ()

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Part)

    def __hash__(self) -> int:
        return 0


def outcome(call: Callable[[], Any]) -> Any:
    try:
        return call()
    except (ValueError, TypeError, LookupError) as error:
        return type(error).__name__, str(error)


def walked(walk: Callable[..., list[Any]], roots: list[Part], stop: int) -> tuple[list[int], Any]:
    order: list[int] = []

    def keep(node: Part, parts: list[int]) -> int:
        if node.name == stop:
            raise LookupError("stopped")
        assert parts == [part.name for part in node.parts]
        order.append(node.name)
        return node.name

    return order, outcome(lambda: walk(roots, lambda node: node.parts, keep))


def test_graphs_are_kept_in_the_same_order() -> None:
    draw = random.Random(3)
    refused = 0
    for case in range(400):
        nodes = [Part(name) for name in range(draw.randint(1, 12))]
        for at, node in enumerate(nodes):
            reach = nodes if case % 4 == 0 else nodes[:at]
            node.parts = tuple(draw.choice(reach) for _ in range(draw.randint(0, 3)) if reach)
        roots = [draw.choice(nodes) for _ in range(draw.randint(0, 4))]
        stop = draw.randint(0, 40)
        kept = walked(keep_graph, roots, stop)
        assert kept == walked(reference.keep_graph, roots, stop)
        refused += isinstance(kept[1], tuple)
    assert 40 < refused < 300


def test_a_long_chain_needs_no_deep_calls() -> None:
    nodes = [Part(name) for name in range(20000)]
    for node, part in zip(nodes[1:], nodes, strict=False):
        node.parts = (part,)
    assert keep_graph(nodes[-1:], lambda node: node.parts, lambda node, parts: sum(parts) + 1) == [20000]  # type: ignore[attr-defined]


def test_exports_are_chosen_alike() -> None:
    draw = random.Random(5)
    for _ in range(500):
        dependencies = tuple(tuple(object() for _ in range(draw.randint(0, 3))) for _ in range(draw.randint(0, 3)))
        indices = [draw.choice((0, 0, 1, 2, -1, True, 1.0, None, 2 ** 70)) for _ in range(draw.choice((len(dependencies), 2)))]
        count = draw.choice((-1, -1, 2, 3))
        assert (outcome(lambda: chosen_exports("part", dependencies, indices, count))  # type: ignore[arg-type]  # noqa: B023
                == outcome(lambda: reference.chosen_exports("part", dependencies, indices, count)))  # noqa: B023


def grown(draw: random.Random, depth: int) -> _Decision:
    node = _Decision(draw.choice(LABELS), tuple((label, draw.randint(1, 9)) for label in draw.sample(LABELS, draw.randint(0, 3))))
    if depth and draw.random() < .8:
        node.feature = draw.randint(0, 2)
        node.children = {key: grown(draw, depth - 1) for key in draw.sample(LABELS, draw.randint(1, 3))}
    return node


def shape(node: _Decision) -> Any:
    """All that a tree has, with the types of its values."""
    return (repr(node.fallback), repr(node.counts), repr(node.feature), [(repr(key), shape(child)) for key, child in node.children.items()])


def tree_of(root: _Decision) -> FeatureTree:
    return FeatureTree((), root, MANIFEST)


def table_of(root: _Decision) -> Any:
    return tree_object(Store(), tree_of(root), (), size=1).arguments["nodes"]


def loaded(nodes: Any, features: int = 3) -> _Decision:
    exports = tuple((object(),) for _ in range(features))
    return load_tree(manifest_data(MANIFEST), nodes, [0] * features, exports).root  # type: ignore[arg-type]


def test_trees_are_the_same_tables() -> None:
    draw = random.Random(7)
    for _ in range(300):
        root = grown(draw, 3)
        table = table_of(root)
        assert repr(table) == repr(reference.tree_table(root))
        assert shape(loaded(table)) == shape(root) == shape(reference.read_table(table, 3))


def test_a_node_met_twice_is_refused() -> None:
    leaf = _Decision("a", ())
    twice = _Decision("a", (), 0, {0: leaf, 1: leaf})
    cycle = _Decision("a", (), 0)
    cycle.children[0] = cycle
    for root in twice, cycle:
        with pytest.raises(ValueError, match="without shared or cyclic nodes"):
            table_of(root)
    with pytest.raises(TypeError, match="JSON scalars or tuples"):
        table_of(_Decision("a", (([1], 2),)))  # type: ignore[arg-type]


def test_what_is_no_table_is_refused() -> None:
    draw = random.Random(11)
    odd = (None, -1, 0, 1, 5, 2 ** 70, True, "a", 1.0, [], [1], [[1]], [[0, 1, 2]], [["a", 1]], {"$tuple": 3})
    refused = 0
    for _ in range(1500):
        table = copy.deepcopy(reference.tree_table(grown(draw, 2)))
        row: Any = draw.choice(table)
        name = draw.choice(sorted(row))
        if draw.random() < .3:
            del row[name]
        elif row[name] and isinstance(row[name], list) and draw.random() < .6:
            draw.choice(row[name])[draw.randint(0, 1)] = draw.choice(odd)
        else:
            row[name] = draw.choice(odd)
        try:
            old = shape(reference.read_table(table, 3))
        except (ValueError, TypeError, LookupError):
            refused += 1
            with pytest.raises(ValueError):
                loaded(table)
        else:
            assert shape(loaded(table)) == old
    assert refused > 500
    row = reference.tree_table(_Decision("a", ()))[0]
    for nodes in [], {}, None, [1], [[]], [{**row, "counts": {}}], [{**row, "children": {}}]:
        with pytest.raises(ValueError, match="whole nodes"):
            loaded(nodes)


def test_nothing_is_kept_in_memory() -> None:
    prepare = """
from nca.abi import Contract, Manifest
from nca.learning.discovery import FeatureTree, _Decision
from nca.learning.retention.graphs import keep_graph
from nca.learning.retention.tree_objects import load_tree, tree_object
from nca.objects import Store, manifest_data
manifest = Manifest("tree", "1", Contract(("source",), "answer"))
leaves = {key: _Decision("a", ((key, 2), ("b", 1))) for key in range(20)}
trees = [FeatureTree((), _Decision("a", counts, 0, leaves), manifest) for counts in (((1, 2),), ((1, 2), ([1], 2)))]
store = Store()
table = tree_object(store, trees[0], (), size=1).arguments["nodes"]
tables = [table, [*table[:-1], {**table[-1], "chosen": [1]}], [*table[:-1], {**table[-1], "children": [[0, 0]]}]]
def refusing(call):
    try:
        call()
    except (TypeError, ValueError):
        pass
def once():
    for tree in trees:
        refusing(lambda: tree_object(store, tree, (), size=1))
    for nodes in tables:
        refusing(lambda: load_tree(manifest_data(manifest), nodes, [0], ((None,),)))
    for last in 30, 20:
        refusing(lambda: keep_graph([30], lambda node: tuple(range(max(0, node - 3), node)), lambda node, parts: [node] if node < last or last == 30 else int("a")))
"""
    assert growth(prepare, "once()", 200, 3000) < .5


def test_without_the_kernel_nothing_is_kept() -> None:
    with without_kernel("graphs"), pytest.raises(RuntimeError, match="graphs"):
        keep_graph([], lambda node: (), lambda node, parts: None)
