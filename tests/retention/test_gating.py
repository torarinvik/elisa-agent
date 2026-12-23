"""What Elisa makes of retained evidence, against the same decisions in Python."""

from __future__ import annotations

from array import array
from random import Random
from typing import Any

import pytest
import retention_reference as reference

from nca import native
from nca.abi import Contract, Manifest
from nca.evidence import Audit
from nca.planner import Apply, Given, Map, Plan
from nca.retention import _Baseline, _EvaluationRow, _merge_baselines, _merge_cases, screening, signals
from nca.retention.routes import _rewrite
from nca.runtime import Invocation, RiskLedger

pytestmark = pytest.mark.skipif(native.load("gating") is None, reason="needs the gating kernel")


class Expert:
    def __init__(self, name: str, inputs: tuple[Any, ...] = ("a", "a"), output: Any = "a") -> None:
        self.manifest, self.identity = Manifest(name, "1", Contract(inputs, output)), name


def attempt(call: Any, *given: Any, **more: Any) -> Any:
    try:
        return call(*given, **more)
    except ValueError as error:
        return str(error)


@pytest.mark.parametrize("seed", range(120))
def test_merged_evaluations(seed: int) -> None:
    random = Random(seed)
    names = [f"case {place}" for place in range(random.choice([3, 20]))]
    truth = {name: random.choice("01") for name in names}
    rows = []
    for _ in range(random.randrange(6)):
        shown = random.sample(names, random.randrange(1, len(names) + 1))
        bits = "".join(truth[name] if random.random() < .99 else random.choice("01") for name in shown)
        rows.append(_EvaluationRow(random.choice("abc"), tuple(shown), bits))
    cases = random.choice([0, 5, 1000, 2**70])
    expected = attempt(reference._merge_baselines, rows, max_cases=cases, columns=False)
    found = attempt(_merge_baselines, rows, max_cases=cases)
    if isinstance(expected, dict):
        assert isinstance(found, dict) and list(found) == list(expected)
        for identity, baseline in expected.items():
            assert found[identity].references == tuple(baseline)
            assert found[identity].right == bytes(bit == "1" for bit in baseline.values())
    else:
        assert found == expected


def test_what_is_known_already_is_checked_and_left_out() -> None:
    row = _Baseline(("x", "y", "z"), b"\1\0\1")
    routes = array("q", [0])
    assert _merge_cases(routes, [row], 1, 2, array("q", [-1, 0, -1])) == [_Baseline(("x", "z"), b"\1\1")]
    with pytest.raises(ValueError, match="disagree"):
        _merge_cases(routes, [row], 1, 3, array("q", [-1, 1, -1]))
    with pytest.raises(ValueError, match="budget"):
        _merge_cases(routes, [row], 1, 1, array("q", [-1, 0, -1]))


def test_an_evaluation_names_a_record_once() -> None:
    with pytest.raises(ValueError, match="invalid retained evaluation"):
        _merge_baselines([_EvaluationRow("a", ("x", "x"), "11")], max_cases=9)


@pytest.mark.parametrize("seed", range(40))
def test_surprise(seed: int) -> None:
    random = Random(seed)
    experts: list[Any] = [Expert(f"e{place}") for place in range(5)]
    ledgers = []
    for _ in range(random.randrange(4)):
        ledger = RiskLedger()
        ledger.invocations.extend(
            Invocation(random.choice(experts), (), None, random.choice([0., 1., random.random()] + [float("nan")] * (seed % 20 == 0)))
            for _ in range(random.randrange(9)))
        ledgers.append(ledger)
    audits = {f"e{place}": Audit(3, 2, 1., random.choice([.001, .05, .5])) for place in range(3, 7) if random.random() < .5}
    for key in (signals.identity, lambda one: None if one.expert is experts[0] else one.expert.identity):
        found = attempt(signals.surprise, ledgers, key, audits=audits)
        expected = attempt(reference.surprise, ledgers, key, audits=audits)
        assert found == expected and list(found) == list(expected)


@pytest.mark.parametrize("seed", range(60))
def test_contradicting_pairs(seed: int) -> None:
    random = Random(seed)
    cases = [(random.randrange(3), random.randrange(6)) for _ in range(random.randrange(40))]
    asked: list[list[tuple[int, int]]] = [[], []]
    found = []
    for seen, call in zip(asked, (screening._disjoint_pairs, reference._disjoint_pairs), strict=True):
        def separates(one: int, other: int, seen: list[tuple[int, int]] = seen) -> bool:
            seen.append((one, other))
            return abs(one - other) > seed % 4

        found.append(call(cases, [key for key, _ in cases], separates))
    assert found[0] == found[1] and asked[0] == asked[1]


@pytest.mark.parametrize("seed", range(60))
def test_plans_with_other_versions(seed: int) -> None:
    random = Random(seed)
    experts: list[Any] = [Expert(f"e{place}") for place in range(6)]
    nodes: list[Plan] = [Given("a", 0), Given("a", 1)]
    for _ in range(random.randrange(1, 12)):
        nodes.append(Apply(random.choice(experts), (random.choice(nodes), random.choice(nodes))))
    if seed % 3 == 0:
        nodes.append(Map("a", Apply(random.choice(experts), (Given("a", None), Given("a", None))), Given("seq[a]", 0)))
    changes: dict[int, Any] = {id(expert): Expert("new " + expert.identity) for expert in experts if random.random() < .3}
    roots = random.sample(nodes, min(3, len(nodes)))
    memos: tuple[dict[int, Plan], dict[int, Plan]] = {}, {}
    for root in roots:
        found, expected = _rewrite(root, changes, memos[0]), reference._rewrite(root, changes, memos[1])
        assert found == expected and (found is root) == (expected is root)
