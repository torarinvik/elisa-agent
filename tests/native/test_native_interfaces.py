"""Bridges, heads, companions and quotients acquired natively against the Python that did it before (§36.40 to §36.70)."""

from __future__ import annotations

import random
from collections.abc import Callable, Hashable, Sequence
from typing import Any

import pytest
from reference import interfaces as reference
from repeated import growth

from nca import native
from nca.abi import Contract, Manifest, Module
from nca.learning import interfaces
from nca.learning.discovery import Decoded, Decoder, JointFeature, Proposal
from nca.objects import Constructor

pytestmark = pytest.mark.skipif(native.load("discovery") is None, reason="needs the native discovery kernel")
Trace = list[tuple[Any, ...]]


class Expert:
    """Says a function of its inputs, and writes down that it was asked."""

    def __init__(self, name: str, contract: Contract, answer: Callable[..., Any], trace: Trace, cost: float = 1.0) -> None:
        self.manifest = Manifest(name, "1", contract, cost=cost, effects=frozenset())
        self.answer, self.trace = answer, trace

    def invoke(self, *inputs: Any) -> Any:
        self.trace.append((self.manifest.module_id, inputs))
        return self.answer(*inputs)


def told(expert: Module) -> Any:
    """What an expert is made of, by the names of its parts."""
    if isinstance(expert, Decoded):
        return "decoded", told(expert.feature), told(expert.decoder), expert.manifest.contract, expert.manifest.cost
    if isinstance(expert, JointFeature):
        return "joint", told(expert.left), told(expert.right), expert.pair_cost
    if isinstance(expert, Decoder):
        return "decoder", expert.manifest, list(expert._table.items()), expert.fallback
    return expert.manifest.module_id


def both(function: str, prepare: Callable[[random.Random, Trace], tuple[list[Any], dict[str, Any]]], seed: int) -> Any:
    """What both give, which is the same after the same calls in the same order, or a refusal."""
    found = []
    for module in (interfaces, reference):
        trace: Trace = []
        arguments, options = prepare(random.Random(seed), trace)
        try:
            given = getattr(module, function)(*arguments, **options)
        except (ValueError, TypeError, ZeroDivisionError) as error:
            found.append((type(error), str(error), trace))
            continue
        given = given if isinstance(given, list) else [given if isinstance(given, Proposal) else Proposal(given)]
        found.append(([(told(proposal.expert), proposal.constructors) for proposal in given], trace))
    assert found[0] == found[1], (function, seed)
    return found[0][0]


def constructors(source: random.Random) -> tuple[Constructor, ...]:
    return tuple(Constructor(f"made-{source.randrange(9)}", "1", 0, "x") for _ in range(source.randrange(3)))


def cases(source: random.Random, long: int = 12) -> list[tuple[int, int]]:
    return [(source.randrange(6), source.randrange(4)) for _ in range(source.randint(1, long))]


def outputs(source: random.Random) -> str:
    return source.choice(("this", "that", "other"))


def feature(source: random.Random, trace: Trace, name: str, output: str = "seen", odd: float = 0.0) -> Proposal:
    modulus, weight = source.randint(1, 5), source.randrange(3)
    kind = source.choice((int, float, str))
    inputs = ("a", "b") if source.random() >= odd else ("b", "a")
    return Proposal(Expert(name, Contract(inputs, output), lambda a, b: kind((a + weight * b) % modulus), trace), constructors(source))


@pytest.mark.parametrize("seed", range(300))
def test_bridges_are_completed_as_the_reference_does(seed: int) -> None:
    def prepare(source: random.Random, trace: Trace) -> tuple[list[Any], dict[str, Any]]:
        def fitter(name: str) -> Callable[..., Decoder]:
            def fit(contract: Contract, keys: Sequence[Any], labels: Sequence[Any], *, cost: float) -> Decoder:
                trace.append((name, contract, keys, labels, cost))
                wrong = Contract(("wrong",), contract.output)
                return Decoder(wrong if broken and len(trace) > 40 else contract, dict(zip(keys, labels, strict=True)), labels[0], cost)
            return fit
        broken = source.random() < .1
        incumbent = Expert("incumbent", Contract(("a", "b"), "goal"), lambda a, b: 0, trace)
        sources = [feature(source, trace, f"source-{place}", outputs(source), .2) for place in range(source.randrange(4))]
        teachers = [feature(source, trace, f"teacher-{place}", outputs(source), .2) for place in range(source.randrange(4))]
        consumers = [Expert(f"consumer-{place}", Contract((outputs(source),) * source.choice((1, 1, 1, 2)), source.choice(("goal", "goal", "none"))),
                            lambda value: value, trace) for place in range(source.randrange(5))]
        rows = cases(source) if source.random() > .05 else source.choice(([], [(1,)], [(1, 2), (1, 2, 3)]))
        options: dict[str, Any] = {"max_candidates": source.choice((1, 2, 5, 1000)), "decoder_cost": source.choice((0, 2.5)),
                                   "fit": fitter("fit"), "share_alignment": source.random() < .5}
        if source.random() < .5:
            options["fitters"] = [fitter(f"fit-{place}") for place in range(source.randrange(3))]
        return [incumbent, sources, teachers, consumers, rows], options
    both("propose_adapters", prepare, seed)


@pytest.mark.parametrize("seed", range(400))
def test_heads_are_fitted_and_features_refined_as_the_reference_does(seed: int) -> None:
    def prepare(source: random.Random, trace: Trace) -> tuple[list[Any], dict[str, Any]]:
        rows = cases(source)
        labels: list[Any] = [a * b % 3 if source.random() < .9 else [a] for a, b in rows]
        broken = source.random()

        def fit(contract: Contract, observations: Sequence[Any], targets: Sequence[Any], budget: int) -> list[Proposal]:
            trace.append(("fit", contract, observations, targets, budget))
            made = []
            for place in range(source.randrange(4)):
                table = {key: target for key, target in zip(observations, targets, strict=True) if source.random() < .7}
                wrong = broken < .05 and source.random() < .3
                head = Expert(f"head-{len(trace)}-{place}", Contract(("wrong",), contract.output) if wrong else contract,
                              lambda key, table=table: table.get(key, 0), trace, source.choice((1.0, 2.0)))
                made.append(Proposal(head, constructors(source)))
            return made

        def refine(given: Proposal, head: Module | None, train: Sequence[Any], targets: Sequence[Any], budget: int) -> list[Proposal]:
            trace.append(("refine", given.expert.manifest.module_id, None if head is None else head.manifest.module_id, train, targets, budget))
            return [feature(source, trace, f"refined-{len(trace)}-{place}", odd=.02) for place in range(source.randrange(4))]

        def correct(answer: Any, target: Any) -> int:
            trace.append(("correct", answer, target))
            return 2 * (answer == target)
        incumbent = Expert("incumbent", Contract(("a", "b"), "goal"), lambda a, b: 0, trace)
        features = [feature(source, trace, f"feature-{place}", odd=.02) for place in range(source.randrange(5))]
        options: dict[str, Any] = {"max_features": source.randint(1, 7), "max_heads": source.randint(1, 3)}
        if source.random() < .8:
            options |= {"refine": refine, "correct": correct, "max_refinements": source.randrange(4)}
        return [incumbent, features, fit, rows, labels], options
    both("propose_heads", prepare, seed)


@pytest.mark.parametrize("seed", range(600))
def test_companions_are_joined_as_the_reference_does(seed: int) -> None:
    def prepare(source: random.Random, trace: Trace) -> tuple[list[Any], dict[str, Any]]:
        rows = cases(source, 30)
        labels: list[Hashable] = [source.choice((a % 2, float(b % 2), str(a + b), (a + b) % 3, True)) for a, b in rows]
        if source.random() < .5:
            labels = [(a * b) % 3 for a, b in rows]
        companions = [feature(source, trace, f"companion-{place}", odd=.01) for place in range(source.randrange(6))]
        return [feature(source, trace, "feature"), companions, rows, labels], {
            "max_candidates": source.randint(1, 6), "limit": source.randint(1, 4), "pair_cost": source.choice((0, 1.5)),
            "max_companions": source.randint(1, 4), "max_joint_candidates": source.choice((None, 1, 3, 100)),
            "early_stop": source.random() < .5}
    both("propose_joint_refinements", prepare, seed)


@pytest.mark.parametrize("seed", range(300))
def test_quotients_are_fitted_as_the_reference_does(seed: int) -> None:
    def prepare(source: random.Random, trace: Trace) -> tuple[list[Any], dict[str, Any]]:
        rows = cases(source, 40)
        labels = [source.choice(("yes", 1, 1.0, None, (2, "x"))) for _ in rows]
        said = {row: source.choice((row, str(row), row[0], row[1] / 2, None, True, "é", (row[0], ("b", None)))) for row in rows}
        measurement = Expert("measurement", Contract(("a", "b"), "seen"), lambda a, b: said[a, b], trace)
        return [measurement, rows, labels], {"encoding_cost": 1}
    both("fit_categorical_partition", prepare, seed)


def test_what_does_not_fit_is_refused() -> None:
    trace: Trace = []
    source = random.Random(1)
    measurement = Expert("measurement", Contract(("a", "b"), "seen"), lambda a, b: a, trace)
    seen = feature(source, trace, "feature")
    with pytest.raises(ValueError):
        interfaces.fit_categorical_partition(measurement, [], [], encoding_cost=1)
    with pytest.raises(ValueError):
        interfaces.fit_categorical_partition(measurement, [(1, 2, 3)], [1], encoding_cost=1)
    with pytest.raises(TypeError):
        interfaces.fit_categorical_partition(measurement, [(1, 2)], [[]], encoding_cost=1)  # type: ignore[list-item]
    with pytest.raises(TypeError):
        interfaces.fit_categorical_partition(measurement, [([], 2)], [1], encoding_cost=1)
    with pytest.raises(ValueError):
        interfaces.propose_joint_refinements(seen, [], [(1, 2)], [1, 2], max_candidates=1, limit=1, pair_cost=1)
    assert interfaces.propose_joint_refinements(seen, [seen] * 40, [(1, 2)] * 3, [1, 2, 3], max_candidates=40, limit=1, pair_cost=1,
                                                max_companions=40, max_joint_candidates=3000) == []


def test_what_a_callback_raises_is_raised() -> None:
    trace: Trace = []
    contract = Contract(("a", "b"), "goal")
    incumbent = Expert("incumbent", contract, lambda a, b: 0, trace)
    broken = Proposal(Expert("broken", Contract(("a", "b"), "seen"), lambda a, b: a // b, trace))
    consumer = Expert("consumer", Contract(("seen",), "goal"), lambda value: value, trace)
    with pytest.raises(ZeroDivisionError):
        interfaces.propose_adapters(incumbent, [broken], [broken], [consumer], [(1, 0)], max_candidates=1, decoder_cost=1)
    with pytest.raises(ZeroDivisionError):
        interfaces.propose_heads(incumbent, [broken], lambda *_: [], [(1, 0)], [1], max_features=1, max_heads=1)
    with pytest.raises(ZeroDivisionError):
        interfaces.propose_joint_refinements(broken, [], [(1, 0)], [1], max_candidates=1, limit=1, pair_cost=1)

    def fails(*_: Any) -> Any:
        raise LookupError("no")
    fine = Proposal(Expert("fine", Contract(("a", "b"), "seen"), lambda a, b: a, trace))
    head = Proposal(Expert("head", Contract(("seen",), "goal"), lambda value: value, trace))
    for options in ({"correct": fails, "refine": lambda *_: []}, {"correct": lambda *_: False, "refine": fails}):
        with pytest.raises(LookupError):
            interfaces.propose_heads(incumbent, [fine], lambda *_: [head], [(1, 0)], [1], max_features=2, max_heads=1, max_refinements=1, **options)


@pytest.mark.parametrize("step", (
    "propose_adapters(incumbent, [seen] * 2, [seen] * 2, [head] * 3, rows, max_candidates=9, decoder_cost=1)",
    "propose_heads(incumbent, [seen], lambda *_: [Proposal(head)], rows, labels, max_features=4, max_heads=2, max_refinements=2, "
    "refine=lambda *_: [seen], correct=lambda a, b: a == b)",
    "propose_joint_refinements(seen, [other] * 4, rows, labels, max_candidates=4, limit=3, pair_cost=1, max_companions=3, max_joint_candidates=9)",
    "fit_categorical_partition(seen.expert, rows, labels, encoding_cost=1)",
    "refused()"))
def test_long_use_takes_no_more_memory(step: str) -> None:
    prepare = """
from nca.abi import Contract, Manifest
from nca.learning.discovery import Proposal
from nca.learning.interfaces import *
class Expert:
    def __init__(self, inputs, output, answer):
        self.manifest, self.invoke = Manifest('expert', '1', Contract(inputs, output), effects=frozenset()), answer
seen = Proposal(Expert(('a', 'b'), 'seen', lambda a, b: a + 1000))
other = Proposal(Expert(('a', 'b'), 'seen', lambda a, b: b + 2000))
incumbent, head = Expert(('a', 'b'), 'goal', lambda a, b: 0), Expert(('seen',), 'goal', lambda a: a)
rows = [(a, b) for a in range(5) for b in range(5)]
labels = [str(a * b) for a, b in rows]
def refused():
    try:
        fit_categorical_partition(seen.expert, rows, [[]] * 25, encoding_cost=1)
    except TypeError:
        pass
"""
    assert growth(prepare, step, 50, 1000) < .15
