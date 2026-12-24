"""Majority over redundant routes (§31.7)."""

import random
from itertools import combinations, product
from math import prod
from typing import Any

import pytest

from nca.abi import Contract, Manifest, Message, Module
from nca.evidence.redundancy import disjoint_routes, threshold, vote, vote_risk
from nca.planner import Plan, plan
from nca.runtime.columns import columns_of


class Shift:
    """Adds ``delta``; corrupts the value when ``wrong`` holds for it."""

    def __init__(self, name: str, source: str, target: str, delta: int = 1,
                 wrong: frozenset[int] = frozenset()) -> None:
        self.delta, self.wrong = delta, wrong
        self.manifest = Manifest(name, "1", Contract((source,), target), effects=frozenset())

    def invoke(self, value: int) -> int:
        return -1000 - value if value in self.wrong else value + self.delta


def paths(count: int, wrong: dict[int, frozenset[int]] | None = None) -> list[Module]:
    """``count`` parallel two-step paths from ``s`` to ``g`` through ``m{i}``."""
    wrong = wrong or {}
    return [m for i in range(count) for m in (
        Shift(f"in{i}", "s", f"m{i}", wrong=wrong.get(i, frozenset())),
        Shift(f"out{i}", f"m{i}", "g"))]


def test_disjoint_routes_share_no_expert() -> None:
    routes = disjoint_routes(paths(4), ("s",), "g", 3)
    assert len(routes) == 3
    names = [{route.module.manifest.module_id, route.args[0].module.manifest.module_id}
             for route in routes]
    assert all(a.isdisjoint(b) for a, b in combinations(names, 2))
    assert len(disjoint_routes(paths(2), ("s",), "g", 5)) == 2


def test_a_shared_expert_may_appear_in_every_route() -> None:
    hub = Shift("hub", "g", "h")
    routes = disjoint_routes([*paths(3), hub], ("s",), "h", 3,
                             shared=lambda m: m.manifest.module_id == "hub")
    assert len(routes) == 3


def test_a_route_of_shared_experts_alone_is_given_once() -> None:
    assert len(disjoint_routes(paths(1), ("s",), "g", 3, shared=lambda m: True)) == 1
    assert disjoint_routes(paths(1), ("s",), "g", 0) == disjoint_routes(paths(1), ("s",), "g", 3, fuel=0) == []


def test_an_expert_that_is_given_twice_is_one_expert() -> None:
    assert len(disjoint_routes([*paths(1), *paths(1)], ("s",), "g", 3)) == 2
    once = paths(1)
    assert len(disjoint_routes([*once, *once], ("s",), "g", 3)) == 1


def test_only_the_experts_of_a_route_are_asked_whether_they_may_be_shared() -> None:
    asked: list[str] = []

    def shared(module: Module) -> bool:
        asked.append(module.manifest.module_id)
        return False

    disjoint_routes([*paths(3), Shift("beside", "s", "elsewhere")], ("s",), "g", 2, shared=shared)
    assert sorted(asked) == ["in0", "in1", "out0", "out1"]


def test_what_the_callers_function_raises_reaches_the_caller() -> None:
    def shared(module: Module) -> bool:
        raise LookupError(module.manifest.module_id)

    with pytest.raises(LookupError, match="in0"):
        disjoint_routes(paths(2), ("s",), "g", 2, shared=shared)


def greedily(modules: list[Module], count: int, shared: set[int]) -> list[Plan]:
    """The definition: plan, and leave out what the plan calls."""
    routes: list[Plan] = []
    while len(routes) < count and (route := plan(modules, ("s", "seq[s]"), "g", 4)) is not None:
        routes.append(route)
        used = {id(module) for module in columns_of(route).modules} - shared
        if not used:
            break
        modules = [module for module in modules if id(module) not in used]
    return routes


def test_routes_are_those_of_planning_again_without_the_experts_used() -> None:
    rng = random.Random(3)
    types, lengths = ("s", "a", "b", "g", "seq[a]"), set()
    for _ in range(200):
        modules: list[Module] = [Shift(f"e{place}", *rng.sample(types, 2)) for place in range(rng.randrange(1, 25))]
        shared = {id(module) for module in modules if rng.random() < 0.2}
        count = rng.randrange(1, 5)
        routes = disjoint_routes(modules, ("s", "seq[s]"), "g", count, 4, shared=lambda m: id(m) in shared)
        assert routes == greedily(modules, count, shared)
        lengths.add(len(routes))
    assert lengths == {0, 1, 2, 3, 4}


def test_vote_corrects_a_minority_and_abstains_without_a_majority() -> None:
    """``NCA.vote_correct``: fewer than ``t`` failing routes leave the answer correct."""
    one = disjoint_routes(paths(3, {0: frozenset({5})}), ("s",), "g", 3)
    result = vote(one, (Message("s", 5, "input"),), 10)
    assert result.answer == 7 and result.agreeing == 2
    two = disjoint_routes(paths(4, {0: frozenset({5}), 1: frozenset({5})}), ("s",), "g", 4)
    assert vote(two, (Message("s", 5, "input"),), 10).answer is None
    assert threshold(3) == 2 and threshold(4) == 2 and threshold(5) == 3


def test_exhausted_routes_abstain_without_lowering_the_majority_threshold() -> None:
    from nca.planner import Apply, Given
    from nca.retention.ensembles import EnsembleSearch

    long = Apply(Shift("second", "m", "g"), (Apply(Shift("first", "s", "m"), (Given("s"),)),))
    short = Apply(Shift("short", "s", "g", delta=2), (Given("s"),))
    inputs = (Message("s", 5, "input"),)
    assert vote((short, long), inputs, 1).agreeing == 0
    result = vote((short, short, long), inputs, 1)
    assert result.answer == 7 and result.agreeing == 2 and result.routes == 3
    gate = EnsembleSearch(counts=(1,), tolerance=.1, confidence=.05, budget=1)
    assert gate.revise(Contract(("s",), "g"), lambda cap, failures: (long,),
                       lambda count: [(inputs, 7)] * count) is None


def exact_failure(risks: list[float]) -> float:
    t = threshold(len(risks))
    total = 0.0
    for outcome in product((False, True), repeat=len(risks)):
        if sum(outcome) >= t:
            total += prod(r if f else 1 - r for r, f in zip(risks, outcome, strict=True))
    return total


def test_vote_risk_bounds_the_exact_failure_probability() -> None:
    """``NCA.vote_risk``: ``e_t`` bounds the chance that ``t`` independent routes fail."""
    assert vote_risk([0.1, 0.1, 0.1]) == pytest.approx(3 * 0.01)
    rng = random.Random(5)
    for _ in range(200):
        risks = [rng.random() * 0.4 for _ in range(rng.randrange(1, 8))]
        assert exact_failure(risks) <= vote_risk(risks) + 1e-12
    assert vote_risk([0.05] * 7) < vote_risk([0.05] * 3) < 0.05


def test_simulated_independent_routes_stay_within_the_bound() -> None:
    rng = random.Random(9)
    risk, trials, failures = 0.15, 4000, 0
    for _ in range(trials):
        broken = {i: frozenset({0}) for i in range(5) if rng.random() < risk}
        routes = disjoint_routes(paths(5, broken), ("s",), "g", 5)
        answer: Any = vote(routes, (Message("s", 0, "input"),), 10).answer
        failures += answer != 2
    assert failures / trials <= vote_risk([risk] * 5)


def test_unresolved_requests_abstain_and_fail_the_fresh_gate() -> None:
    from nca.planner import Apply, Given
    from nca.retention.ensembles import EnsembleSearch
    from nca.runtime import UnresolvedRequest

    class Refusing:
        manifest = Manifest("refusal", "1", Contract(("s",), "g"), effects=frozenset())
        def invoke(self, value: int) -> int:
            raise UnresolvedRequest("unsupported")

    refused = Apply(Refusing(), (Given("s"),))
    good = Apply(Shift("good", "s", "g", delta=2), (Given("s"),))
    inputs = (Message("s", 5, "input"),)
    assert vote((good, refused), inputs, 10).agreeing == 0
    assert vote((good, good, refused), inputs, 10).agreeing == 2
    gate = EnsembleSearch(counts=(1,), tolerance=.1, confidence=.05, budget=10)
    assert gate.revise(Contract(("s",), "g"), lambda cap, failures: (refused,),
                       lambda count: [(inputs, 7)] * count) is None
    assert gate.labels > 0
