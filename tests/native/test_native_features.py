"""Features composed natively against the Python that did it before (§36.59 to §36.67)."""

from __future__ import annotations

import random
from collections.abc import Hashable
from pathlib import Path
from typing import Any

import pytest
from reference import features as reference
from repeated import growth

from nca import native
from nca.abi import Contract, Manifest, Module
from nca.learning import features
from nca.learning.features import AppliedFeature

pytestmark = pytest.mark.skipif(native.load("features") is None, reason="needs the native features kernel")
HERE = Path(__file__).parent


class Part:
    """A seed or a transformation, which writes down that its contract was read."""

    def __init__(self, name: str, contract: Contract, log: list[object]) -> None:
        self.name, self.log = name, log
        self._manifest = Manifest(name, "1", contract, 1.0)

    @property
    def manifest(self) -> Manifest:
        self.log.append(self.name)
        return self._manifest

    def invoke(self, *_: Any) -> Any:
        raise AssertionError("composing must not ask experts")


def tree(module: Module) -> object:
    if isinstance(module, Part):
        return module.name
    if isinstance(module, AppliedFeature):
        return module.transform.name, *map(tree, module.features)  # type: ignore[attr-defined]
    return module.decoder.name, tree(module.feature)  # type: ignore[attr-defined]


def composed(module: Any, seed: int) -> tuple[object, list[object]]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]
    types: tuple[Hashable, ...] = ("a", "b", "c", "d", "far")[:source.randint(1, 5)]
    seeds = [Part(f"s{place}", Contract(("source",), source.choice(types)), log) for place in range(source.randrange(4))]
    rules = []
    for place in range(source.randrange(7)):
        inputs = tuple(source.choices(types, k=source.choice((0, 1, 1, 1, 2, 2, 3))))
        slots = ((("a",), "a"),) if source.random() < .1 else ()
        rules.append(Part(f"r{place}", Contract(inputs, source.choice(types), slots=slots), log))
    options = {"max_depth": source.randrange(5), "limit": source.choice((1, 2, 7, 40, 300)), "index_entries": source.choice((None, None, 0, 1, 3)),
               "priority": source.choice((None, None, lambda rule: float(random.Random(seed + int(rule.name[1:])).randrange(3)))),
               "targets": source.choice((None, None, (), source.choices((*types, "nothing"), k=source.randint(1, 2))))}
    return [(tree(made), made.manifest) for made in module.compose_features(seeds, rules, **options)], log


def test_features_are_those_of_the_reference() -> None:
    for seed in range(4000):
        (found, _), (right, _) = composed(features, seed), composed(reference, seed)
        assert found == right, seed


def test_rules_that_are_not_reached_are_not_read() -> None:
    for budget in (None, 0, 1):
        log: list[object] = []
        rules = [Part(f"r{place}", Contract(("a",), "a"), log) for place in range(50)]
        made = features.compose_features([Part("s", Contract(("x",), "a"), log)], rules, max_depth=3, limit=5, index_entries=budget)
        assert len(made) == 5 and {"r0", "r3"} <= set(log) and "r4" not in log


def test_what_the_caller_raises_is_raised() -> None:
    def broken(_: Module) -> float:
        raise LookupError("nothing here")

    seeds, rules = [Part("s", Contract(("x",), "a"), [])], [Part("r", Contract(("a",), "a"), [])]
    with pytest.raises(LookupError):
        features.compose_features(seeds, rules, max_depth=1, limit=9, priority=broken)
    with pytest.raises(AttributeError):
        features.compose_features(seeds, [object()], max_depth=1, limit=9)  # type: ignore[list-item]


def test_repeated_composing_keeps_nothing() -> None:
    setup = f"import sys\nsys.path[:0] = {[str(HERE), str(HERE.parent)]}\nfrom test_native_features import composed, features"
    assert growth(setup, "composed(features, number % 100)", 300, 4000) < .1
