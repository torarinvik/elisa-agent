"""Native proposing from labelled cases and choosing among experts against the Python they replaced, call by call."""

from __future__ import annotations

import random
import sys
from collections.abc import Callable, Hashable, Sequence
from typing import Any

import pytest
from reference import discovery as reference

from nca import native
from nca.abi import Calls, Contract, Manifest, Module
from nca.learning import discovery
from nca.runtime import BudgetExceeded

pytestmark = pytest.mark.skipif(native.load("discovery") is None, reason="needs the native discovery kernel")
CONTRACT = Contract(("left", "right"), "label")
VALUES: tuple[Hashable, ...] = ("a", 1, 1.0, True, 0, False, None, ("x", 2), 0.0, "b")


class Feature:
    """Says of two inputs one of a few values, and writes down that it was asked."""

    def __init__(self, name: str, kinds: int, cost: float, log: list[object], fails: float = 0.0) -> None:
        self.name, self.kinds, self.log, self.fails = name, kinds, log, fails
        self.manifest = Manifest(name, "1", Contract(CONTRACT.inputs, "label" if name[0] == "e" else name), cost=cost,
                                 calls=(), effects=frozenset())

    def invoke(self, left: Any, right: Any) -> Any:
        self.log.append((self.name, left, right))
        chance = random.Random(f"{self.name}{left}{right if self.kinds % 2 else ''}")
        if chance.random() < self.fails:
            raise BudgetExceeded("over")
        return VALUES[chance.randrange(self.kinds)]


def told(run: Callable[[], object]) -> object:
    try:
        return run()
    except (ValueError, BudgetExceeded, RecursionError) as error:
        return type(error), str(error)


def nodes(node: Any) -> object:
    return repr((node.fallback, node.counts, node.feature)), [(repr(key), nodes(child)) for key, child in node.children.items()]


def drawn(source: random.Random, log: list[object]) -> tuple[list[Module], list[tuple[int, int]], list[Hashable]]:
    count, fails = source.randint(1, 40), .002 * (source.random() < .1)
    features: list[Module] = [Feature(f"f{place}", source.randint(1, 5), source.choice((0.0, .1, .1, .7, 3.0)), log, fails)
                              for place in range(source.randrange(6))]
    return features, [(source.randrange(6), source.randrange(6)) for _ in range(count)], source.choices(VALUES[:source.randint(1, 10)], k=count)


def tree(module: Any, seed: int) -> list[object]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]
    features, rows, labels = drawn(source, log)
    asked = random.Random(seed)

    def refine(some: Sequence[Any], targets: Sequence[Any]) -> list[Module]:
        log.append((some, repr(targets)))
        return [Feature(f"r{asked.randrange(9)}", asked.randint(1, 4), asked.choice((0.0, .1, .3)), log) for _ in range(asked.randrange(3))]
    ahead = source.choice((1, 1, 2, 3, 5))
    grown = told(lambda: module.train_tree(
        Feature("expert", 2, 1, log), features, rows, labels, max_nodes=source.choice((1, 2, 5, 9, 100)), overhead_cost=.5,
        lookahead=ahead, lookahead_budget=source.choice((1, 3, 10, 1000)) if ahead > 1 else None,
        refine=refine if source.random() < .3 else None))
    if isinstance(grown, tuple):
        return [log, grown]
    log.extend([nodes(grown.root), grown.manifest, grown.projection_states, grown.projection_exhausted, [one.name for one in grown.features]])
    for one in grown.features:
        one.fails = 0
    for row in [(left, right) for left in range(7) for right in range(7)]:
        reached = grown._state(*row) if module is discovery else reference.state(grown, *row)
        log.append((repr(reached.fallback), reached.counts))
    return log


def test_trees_are_the_same_and_ask_alike() -> None:
    for seed in range(2500):
        assert tree(discovery, seed) == tree(reference, seed), seed


def test_a_tree_is_grown_within_its_limits_from_many_cases() -> None:
    source, log = random.Random(5), []  # type: ignore[var-annotated]
    features: list[Module] = [Feature(f"f{place}", 2 + place % 4, .1, log) for place in range(8)]
    rows = [(source.randrange(40), source.randrange(40)) for _ in range(3000)]
    grown = discovery.train_tree(Feature("expert", 2, 1, log), features, rows, [left % 7 for left, _ in rows], max_nodes=50,
                                 overhead_cost=0, lookahead=4, lookahead_budget=200)
    assert grown.projection_states == 200 and grown.projection_exhausted
    pending, count = [grown.root], 0
    while pending:
        count += 1
        pending.extend(pending.pop().children.values())
    assert count <= 50


def test_a_tree_that_decided_is_let_go() -> None:
    grown = discovery.train_tree(Feature("expert", 2, 1, []), [Feature("one", 3, 0, [])], [(0, 0), (1, 1), (2, 2)], "aba",
                                 max_nodes=9, overhead_cost=0)
    before = [sys.getrefcount(grown._state(place, place)) for place in range(3)]
    assert [sys.getrefcount(grown._state(place, place)) for place in range(3)] == before


def corrections(module: Any, seed: int) -> list[object]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]
    features, rows, labels = drawn(source, log)
    made = told(lambda: module.propose_corrections(Feature("expert", source.randint(1, 5), 1, log), features, rows, labels,
                                                   correction_cost=.25, preserve_successes=source.random() < .5))
    return [log, made if isinstance(made, tuple) else [
        (one.expert.feature.name, repr(list(one.expert.corrections.items())), one.expert.manifest) for one in made]]


def test_corrections_are_the_same() -> None:
    for seed in range(1500):
        assert corrections(discovery, seed) == corrections(reference, seed), seed


def test_joint_features_come_in_the_same_order() -> None:
    log: list[object] = []
    for count in range(6):
        features = [Feature(f"f{place}", 3, .5, log) for place in range(count)]
        for size in range(1, 8):
            for limit in (1, 4, 100):
                mine, theirs = (module.joint_features(features, max_size=size, limit=limit, pair_cost=.1) for module in (discovery, reference))
                assert [one.manifest for one in mine] == [one.manifest for one in theirs]


def discovered(module: Any, seed: int) -> list[object]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]
    count = source.choice((1, 2, 5, 40, 200))
    rows = [(source.randrange(30), source.randrange(30)) for _ in range(count)]
    kinds = source.randint(1, 4)
    experts = [Feature(f"e{place}", source.choice((kinds, kinds, 5)), .1, log) for place in range(source.randrange(5))]
    labels = [Feature(source.choice(("e0", "e1", "e9")) if source.random() < .9 else "e8", kinds, 0, []).invoke(*row) for row in rows]

    def propose(some: Sequence[Any], targets: Sequence[Any]) -> list[discovery.Proposal]:
        log.append((len(some), repr(targets)))
        return [discovery.Proposal(expert) for expert in experts]
    found = told(lambda: module.discover(Feature("e9", kinds, 1, log), propose, rows, labels, lambda left, right: left == right,
                                         source.choice((.05, .3, .9, 1e-9))))
    if isinstance(found, tuple):
        return [log, found]
    return [log, found.baseline, [(trial.outcomes, trial.p_value, trial.accepted) for trial in found.trials],
            None if found.chosen is None else found.chosen.expert.name]


def test_discoveries_are_the_same() -> None:
    for seed in range(1000):
        assert discovered(discovery, seed) == discovered(reference, seed), seed


def test_the_smallest_of_chances_beyond_floating_point_wins() -> None:
    log: list[object] = []

    class Right(Feature):
        def invoke(self, left: Any, right: Any) -> Any:
            return left >= self.kinds
    rows = [(place % 2500, 0) for place in range(5000)]
    found = discovery.discover(Right("e", 9999, 1, log), lambda some, targets: [
        discovery.Proposal(Right("e", least, 1, log)) for least in (3, 2, 2)], rows, [True] * 5000, lambda left, right: left == right)
    assert [trial.p_value for trial in found.trials] == [0.0] * 3 and found.chosen is found.trials[1].proposal


def test_declared_calls_are_added_up() -> None:
    contract = Contract(("left",), "label", slots=((("left",), "label"),))

    class Slotted:
        def __init__(self, calls: Calls) -> None:
            self.manifest = Manifest("slotted", "1", contract, calls=(calls,), effects=frozenset())

        def invoke(self, slot: Any, left: int) -> int:
            return left
    grown = discovery.train_tree(Slotted(Calls(1)), [Slotted(Calls(2, .5))], [(None, place) for place in range(4)],
                                 [place % 2 for place in range(4)], max_nodes=9, overhead_cost=0)
    assert grown.manifest.calls == (Calls(2, .5),)
