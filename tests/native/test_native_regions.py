"""Experts proposed natively for the regions of an expert's errors against the Python they replaced (§36.26 to §36.33)."""

from __future__ import annotations

import random
from array import array
from collections.abc import Callable, Hashable, Sequence
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Any

import pytest
from reference import regional as reference
from repeated import growth

from nca import native
from nca.abi import Contract, Manifest, Module
from nca.learning import numeric, regional
from nca.learning.discovery import Proposal
from nca.objects import Constructor

pytestmark = pytest.mark.skipif(native.load("regions") is None, reason="needs the native regions kernel")
CONTRACT = Contract(("Left", "Right"), "Label")
HERE = Path(__file__).parent


@dataclass
class Told:
    """An expert that says what a function of the case does."""

    said: Callable[[Any, Any], Any]
    manifest: Manifest = Manifest("told", "1", CONTRACT, 1.0)

    def invoke(self, left: Any, right: Any) -> Any:
        return self.said(left, right)


def expert(name: str, share: float, log: list[Any], cost: float, contract: Contract = CONTRACT) -> Module:
    """One that is right on a share of the cases, by its name."""
    def said(left: Any, right: Any) -> bool:
        log.append((name, left, right))
        return random.Random(f"{name}{left}{right}").random() < share
    return Told(said, Manifest(name, "1", contract, cost))


def proposed(module: Any, seed: int) -> list[Any]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]
    drawn, count, kinds = random.Random(seed), source.randint(1, 40), source.randint(1, 7)
    names: tuple[Hashable, ...] = ("one", 1, True, None, ("x", 2), 0, "two")
    rows = [(source.randrange(9), source.randrange(9)) for _ in range(count)]
    incumbent = expert("incumbent", source.choice((0, .3, .8, 1)), log, source.choice((0.0, 1.0, 2.0)))
    odd = source.random() < .05

    def feature(left: int, right: int) -> Hashable:
        log.append(("feature", left, right))
        return names[(left * 3 + right) % kinds]

    def train(some: Sequence[Any], targets: Sequence[Any], start: Module | None = None) -> list[Proposal]:
        log.append(("train", start and start.manifest.module_id, some, targets))
        made = []
        for _ in range(drawn.choice((0, 1, 1, 2, 4))):
            name = f"e{drawn.randrange(10**6)}"
            contract = Contract(("Left",), "Label") if odd and drawn.random() < .3 else CONTRACT
            made.append(Proposal(incumbent if drawn.random() < .1 else expert(name, drawn.choice((.2, .7, 1)), log, drawn.choice((0.0, .1, .2, 1.0)), contract),
                                 (Constructor(name, "1", 0, "none"),) * drawn.randrange(3)))
        return made if drawn.random() < .5 else tuple(made)  # type: ignore[return-value]

    limits = {"max_regions": source.choice((1, 2, 5)), "max_combinations": source.choice((0, 1, 3, 50)),
              "max_refinements": source.choice((0, 0, 1, 3))}
    try:
        made = module.propose_regional_experts(
            incumbent, Told(feature, Manifest("feature", "1", Contract(CONTRACT.inputs, "Region"), .5)), train, rows, [True] * count,
            lambda answer, target: answer == target, overhead_cost=.25, refine=lambda start, some, targets: train(some, targets, start),
            **limits)
    except ValueError as error:
        return [str(error), log]
    return [[(type(one.expert).__name__, repr({region: chosen.manifest.module_id for region, chosen in one.expert.specialists.items()}),
              one.expert.manifest, one.constructors, [one.expert.invoke(*row) for row in rows]) for one in made], log]


def test_offers_are_those_of_the_reference() -> None:
    refused = 0
    for seed in range(800):
        (found, asked), (right, wanted) = proposed(regional, seed), proposed(reference, seed)
        assert found == right, seed
        refused += isinstance(found, str)
        trained, before = ([entry for entry in log if entry[0] == "train"] for log in (asked, wanted))
        assert trained == before and len(asked) <= len(wanted), seed
        # Nothing is asked that the reference does not ask, but how an expert does in its region is asked once.
        assert set(map(repr, asked)) == set(map(repr, wanted)), seed
    assert refused


def routed(module: Any, seed: int) -> list[Any]:
    source, log = random.Random(seed), []  # type: ignore[var-annotated]
    drawn, count = random.Random(seed), source.randint(2, 40)
    rows = [(source.randrange(9), source.randrange(9)) for _ in range(count)]
    incumbent = expert("incumbent", source.choice((0, .3, .8, 1)), log, 1.0)
    odd = source.random() < .1

    def measurement(number: int) -> Module:
        def said(left: int, right: int) -> float:
            log.append((f"m{number}", left, right))
            return "none" if odd and left == number == 1 else float((left * number + right) % (number + 2))  # type: ignore[return-value]
        return Told(said, Manifest(f"m{number}", "1", Contract(("Odd",) if odd and number > 6 else CONTRACT.inputs, "Number"), .5))

    def train(some: Sequence[Any], targets: Sequence[Any], start: Module | None = None) -> list[Proposal]:
        log.append(("train", start and start.manifest.module_id, some, targets))
        return [Proposal(expert(f"e{drawn.randrange(10**6)}", drawn.choice((.2, .7, 1)), log, drawn.choice((0.0, .1, 1.0))),
                         (Constructor(f"c{drawn.randrange(99)}", "1", 0, "none"),) * drawn.randrange(2)) for _ in range(drawn.randrange(4))]

    def learn(some: Sequence[Any], signals: Sequence[Any], budget: int) -> list[Proposal]:
        log.append(("learn", some, signals, budget))
        return [Proposal(measurement(drawn.randrange(5, 8)), (Constructor(f"l{drawn.randrange(99)}", "1", 0, "none"),))
                for _ in range(drawn.randrange(4))]

    def signal(row: Any, prediction: Any, target: Any) -> Hashable:
        return (row[0] % 3, 1, True, "x")[row[1] % 4] if prediction else target

    options: dict[str, Any] = {
        "max_measurements": source.randint(1, 3), "max_regions": source.randint(1, 3), "routing_regions": source.choice((1, 2, 2, 3, 9)),
        "place_boundary": source.choice((None, numeric.midpoint_boundary, lambda lower, upper: lower + .75 * (upper - lower))),
        "tie_break": source.choice((None, numeric.purity_tiebreak, lambda left, right: float(len(right) - len(left)))),
        "max_combinations": source.choice((0, 2, 20)), "max_refinements": source.choice((0, 1, 2)),
        "routing_signal": source.choice((None, signal)), "max_measurement_candidates": source.choice((None, None, 1, 2, 5)),
        "propose_measurements": source.choice((None, learn))}
    try:
        made = module.propose_failure_partitions(
            incumbent, [measurement(source.randrange(5)) for _ in range(source.randrange(4))], train, rows, [True] * count,
            lambda answer, target: answer == target, encoding_cost=.5, overhead_cost=.25,
            refine=lambda start, some, targets: train(some, targets, start), **options)
    except ValueError as error:
        return [str(error), log]
    return [[(type(one.expert).__name__, repr({region: chosen.manifest.module_id for region, chosen in one.expert.specialists.items()}),
              one.expert.manifest, one.expert.feature.manifest, one.constructors, [one.expert.invoke(*row) for row in rows])
             for one in made], log]


def test_learned_routers_and_their_offers_are_those_of_the_reference() -> None:
    kinds = set()
    for seed in range(1200):
        (found, asked), (right, wanted) = routed(regional, seed), routed(reference, seed)
        assert found == right, seed
        kinds.add(found if isinstance(found, str) else min(len(found), 2))
        taught, before = ([entry for entry in log if entry[0] in ("train", "learn")] for log in (asked, wanted))
        assert taught == before and len(asked) <= len(wanted) and set(map(repr, asked)) == set(map(repr, wanted)), seed
    assert len(kinds) == 5


def test_choices_come_in_the_order_of_all_sorted() -> None:
    kernel = native.required("regions")
    for seed in range(300):
        source = random.Random(seed)
        families = [sorted([(-source.randrange(6), source.choice((0.0, .1, .2, .3, 1.5))) for _ in range(source.randint(1, 5))])
                    for _ in range(source.randint(1, 4))]
        order = sorted(product(*(range(len(family)) for family in families)), key=lambda places: (
            sum(family[place][0] for family, place in zip(families, places, strict=True)),
            sum(family[place][1] for family, place in zip(families, places, strict=True)), places))
        most, ends, entries = source.choice((0, 3, 1000)), array("q"), sum(families, [])
        for family in families:
            ends.append((ends or [0])[-1] + len(family))
        told = kernel.rank_choices(array("q", [-served for served, _ in entries]), array("d", [cost for _, cost in entries]),
                                        ends, most)
        flat = [place for places in order[:most] for place in places]
        assert told == flat, seed
    assert kernel.rank_choices(array("q"), array("d"), array("q"), 3) == []


def test_what_the_caller_raises_is_raised() -> None:
    def broken(*_: object) -> Any:
        raise LookupError("nothing here")

    fine, zero = Told(lambda left, right: 0), Told(lambda left, right: 0, Manifest("zero", "1", Contract(CONTRACT.inputs, "Zero"), 0))
    for incumbent, feature, train, correct in ((Told(broken), zero, broken, broken), (fine, Told(broken, zero.manifest), broken, broken),
                                               (fine, zero, broken, lambda *_: False), (fine, zero, broken, broken)):
        with pytest.raises(LookupError):
            regional.propose_regional_experts(incumbent, feature, train, [(1, 2)], [1], correct, max_regions=1, overhead_cost=0)


def test_repeated_proposing_keeps_nothing() -> None:
    setup = f"import sys\nsys.path[:0] = {[str(HERE), str(HERE.parent)]}\nfrom test_native_regions import proposed, regional, routed"
    assert growth(setup, "proposed(regional, number % 50), routed(regional, number % 50)", 100, 600) < .1
