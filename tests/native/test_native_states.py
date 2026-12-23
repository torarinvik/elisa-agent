"""Native coding of the states of trees and storing of values against the Python that they replaced."""

from __future__ import annotations

import random
import sys
from collections.abc import Callable, Hashable
from types import SimpleNamespace
from typing import Any, cast

import pytest
from reference import stored_values as reference
from repeated import growth
from without_kernel import without_kernel

from nca import native
from nca.abi import Contract, Manifest
from nca.learning.discovery import Decoded, Decoder, FeatureTree, TreeStateEncoder, _Decision, decoder_object, factor_tree
from nca.value_codec import decode_table, decode_value, decode_values, encode_table, encode_value, encode_values

pytestmark = pytest.mark.skipif(native.load("stored_values") is None or native.load("discovery") is None, reason="needs the native kernels")
CONTRACT = Contract(("source",), "answer")


class Text(str):
    """A text of a type of its own, which is none of those that are kept."""


SOUND: tuple[Hashable, ...] = (None, True, False, 0, 1, -7, 2 ** 70, -2 ** 63, 1.0, -0.0, 1e-7, 1e22, 3.5, "a", "é\n", "", "$tuple", "\U0001f600")
ODD: tuple[Any, ...] = (float("nan"), float("-inf"), Text("x"), b"x", [1], {}, {"$tuple": [1]}, frozenset())


def told(run: Callable[[], object]) -> object:
    try:
        return repr(run())
    except (ValueError, TypeError) as error:
        return type(error), str(error)


def value(source: random.Random, depth: int, odd: float) -> Any:
    if depth and source.random() < .5:
        return tuple(value(source, depth - 1, odd) for _ in range(source.randrange(4)))
    return source.choice(ODD if source.random() < odd else SOUND)


def stored(source: random.Random, depth: int, odd: float) -> Any:
    if depth and source.random() < .5:
        return {"$tuple": [stored(source, depth - 1, odd) for _ in range(source.randrange(4))]}
    if source.random() < odd:
        return source.choice((*ODD, {"$tuple": (1,)}, {"$tuple": [1], "more": 2}, {"other": [1]}, (1,)))
    return source.choice(SOUND)


def test_values_are_stored_and_read_as_the_reference_does() -> None:
    for seed in range(20000):
        source = random.Random(seed)
        given, data = value(source, 4, .02), stored(source, 4, .02)
        assert told(lambda: encode_value(given)) == told(lambda: reference.encode_value(given)), seed
        assert told(lambda: decode_value(data)) == told(lambda: reference.decode_value(data)), seed
        several = [value(source, 2, .0) for _ in range(source.randrange(5))]
        assert repr(decode_values(encode_values(several))) == repr(several)


def test_what_cannot_be_written_or_lies_too_deep_is_refused() -> None:
    for refused in ("\ud800", (1, ("\ud800",))):
        with pytest.raises(UnicodeEncodeError):
            encode_value(refused)
    deep: Any = ()
    data: Any = {"$tuple": []}
    for _ in range(300):
        deep, data = (deep,), {"$tuple": [data]}
    assert encode_value(deep) == data and decode_value(data) == deep
    for _ in range(sys.getrecursionlimit()):
        deep, data = (deep,), {"$tuple": [data]}
    with pytest.raises(RecursionError):
        encode_value(deep)
    with pytest.raises(RecursionError):
        decode_value(data)
    with pytest.raises(ValueError, match="pairs"):
        decode_table([[1, 2], [3]])
    with without_kernel("stored_values"), pytest.raises(RuntimeError, match="stored_values"):
        encode_value(1)


def test_fitted_decoders_are_stored_as_the_reference_stores_them() -> None:
    for seed in range(3000):
        source = random.Random(seed)
        table = {value(source, 2, 0): value(source, 2, .005) for _ in range(source.randrange(12))}
        decoder = Decoder(Contract(("key",), "label"), table, value(source, 1, 0), source.random())
        mine, theirs = (told(lambda make=make: make(decoder, size=3).data()) for make in (decoder_object, reference.decoder_object))
        assert mine == theirs, seed
        if isinstance(mine, str):
            keys, values = decode_table(encode_table(table))
            assert {repr(key): repr(item) for key, item in zip(keys, values, strict=True)} == {
                repr(key): repr(item) for key, item in table.items()}


def grown(source: random.Random, depth: int, odd: float) -> _Decision:
    labels = {source.choice(ODD[:4] if source.random() < odd else SOUND): source.randint(1, 3) for _ in range(source.randint(1, 4))}
    children = {} if not depth else {place: grown(source, depth - 1, odd) for place in range(source.randrange(4))}
    return _Decision(source.choice(tuple(labels)), tuple(labels.items()), 0 if children else None, children)


def factored(factoring: Callable[..., Any], root: _Decision) -> object:
    tree = FeatureTree([], root, Manifest("sample.tree", "1", CONTRACT, cost=1.0, calls=(), effects=frozenset()))
    expert, constructors = (made := factoring(tree, encoding_cost=.5, decoder_cost=.25)).expert, made.constructors
    assert isinstance(expert, Decoded) and isinstance(expert.feature, TreeStateEncoder) and isinstance(expert.decoder, Decoder)
    codes: dict[int, int] = {}
    nodes = [root]
    while nodes:
        node = nodes.pop()
        codes[id(node)] = expert.feature._codes[node]
        nodes.extend(node.children.values())
    return (codes, len(expert.feature._codes), constructors[0].data(), sorted(map(repr, expert.decoder._table.items())), repr(expert.decoder.fallback),
            expert.manifest)


def test_states_of_trees_are_those_of_the_reference() -> None:
    for seed in range(3000):
        root = grown(random.Random(seed), 4, .002)
        mine, theirs = told(lambda: factored(factor_tree, root)), told(lambda: factored(reference.factor_tree, root))
        # Where several nodes have labels that cannot be written, the reference meets them in another order.
        assert mine == theirs or isinstance(mine, tuple) and isinstance(theirs, tuple), seed


def test_a_node_that_two_parents_share_is_one() -> None:
    shared = _Decision("b", (("b", 2),), None, {})
    root = _Decision("a", (("a", 3), ("b", 2)), 0, {0: shared, 1: shared, 2: _Decision("b", (("b", 2),), None, {})})
    assert factored(factor_tree, root) == factored(reference.factor_tree, root)


def test_nodes_that_are_no_nodes_are_refused() -> None:
    for wrong in (SimpleNamespace(counts=((1, "many"),), fallback=1, children={}), SimpleNamespace(counts=(1,), fallback=1, children={}),
                  SimpleNamespace(fallback=1, children={}), SimpleNamespace(counts=((1, -1),), fallback=1, children={})):
        root = cast(_Decision, _Decision("a", (("a", 1),), 0, {0: cast(_Decision, wrong)}))
        with pytest.raises((TypeError, AttributeError, ValueError, SystemError)):
            factored(factor_tree, root)


PREPARE = """
from nca.abi import Contract, Manifest
from nca.learning.discovery import Decoder, FeatureTree, _Decision, decoder_object, factor_tree
from nca.value_codec import encode_values
root = _Decision("a", (("a", 1), (2, 40)), 0, {at: _Decision(at, ((at, 1), ("b", at)), None, {}) for at in range(40)})
tree = FeatureTree([], root, Manifest("sample.tree", "1", Contract(("key",), "label"), cost=1.0, calls=(), effects=frozenset()))
decoder = Decoder(Contract(("key",), "label"), {(place, str(place)): (place * .5,) for place in range(50)}, None, 1.0)
def once():
    factor_tree(tree, encoding_cost=.5, decoder_cost=.5)
    decoder_object(decoder, size=0)
    try:
        encode_values([(1, 2), (3, [])])
    except TypeError:
        pass
"""


def test_coding_and_storing_keep_no_memory() -> None:
    assert growth(PREPARE, "once()", 500, 20000) < .05
