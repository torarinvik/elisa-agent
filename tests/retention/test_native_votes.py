"""Searches for a vote made in Elisa over what Python callers offer, beside the plain Python ones; and an Elisa program
that searches, certifies and saves its search without Python (§31.9, §31.11)."""

import os
import subprocess
from collections.abc import Callable
from pathlib import Path
from random import Random
from typing import Any

import pytest
from ensemble_reference import EnsembleSearchReference

from nca.abi import Contract, Manifest, Message
from nca.planner import Apply, Given, Plan
from nca.retention.ensembles import EnsembleSearch, VoteCase, VoteFailure
from nca.runtime import UnresolvedRequest


class Erring:
    """Doubles a number, but errs, or answers nothing, on every number of a fixed remainder."""

    def __init__(self, name: str, period: int, wrong: Any, silent: bool) -> None:
        self.manifest = Manifest(name, "1", Contract(("a",), "b"), effects=frozenset())
        self.period, self.wrong, self.silent = period, wrong, silent

    def invoke(self, value: int) -> Any:
        if self.period and value % self.period == 0:
            if self.silent:
                raise UnresolvedRequest("no answer")
            return self.wrong
        return 2 * value


def drawn_terms(random: Random) -> dict[str, Any]:
    return dict(counts=sorted(random.choice([1, 1, 2, 3, 5]) for _ in range(random.choice([1, 2, 3, 4]))),
                tolerance=random.choice([0.05, 0.2, 0.5]), confidence=random.choice([0.05, 0.5, 1e-9]), budget=10,
                batch_limit=random.choice([None, 1, 7]), validation_cases=random.choice([None, None, 40, 200]),
                retain_controls=random.choice([0, 3, 1000]), retain_training=random.choice([0, 3, 1000]))


def told_cases(*cases: VoteCase) -> list[tuple[object, ...]]:
    return [(*(message.payload for message in inputs), label) for inputs, label in cases]


def shown(failure: VoteFailure) -> tuple[object, ...]:
    return (len(failure.routes), told_cases(failure.case), failure.vote, failure.level, failure.drawn,
            told_cases(*failure.controls), told_cases(*failure.training))


def run(seed: int, make: Callable[..., Any]) -> list[object]:
    """Three searches, with everything that the caller's functions were asked."""
    random = Random(seed)
    told: list[object] = []
    span, lies, short = random.choice([5, 50, 10**6]), random.random() < 0.2, random.random() < 0.2
    contract = Contract(("a",), "b")

    def route() -> Plan:
        if random.random() < 0.02:
            return Given("a")
        wrong = random.choice([-1, None, [1], float("nan"), random.randrange(10)])
        return Apply(Erring(f"expert{random.randrange(3)}", random.choice([0, 0, 2, 7, 100]), wrong, random.random() < 0.3),
                     (Given("a"),))

    def acquire(routes: tuple[Plan, ...]) -> Plan | None:
        told.append(("acquire", len(routes)))
        return None if random.random() < 0.05 else route()

    def propose(cap: int, failures: tuple[VoteFailure, ...]) -> list[Plan] | None:
        told.append(("propose", cap, [shown(failure) for failure in failures]))
        return None if random.random() < 0.05 else [route() for _ in range(random.randint(0 if random.random() < 0.05 else 1, cap))]

    def sample(count: int) -> list[VoteCase] | None:
        told.append(("sample", count))
        if short and random.random() < 0.1:
            return random.choice([None, []])
        values = [random.randrange(span) for _ in range(count)]
        return [((Message("a", value, "input"),), 2 * value + (lies and random.random() < 0.02)) for value in values]

    def agree(answer: Any, label: Any) -> bool:
        told.append(("agree", repr(answer), label))
        if random.random() < 0.0005:
            raise KeyError("no judgement")
        return bool(answer == label)

    search = make(**drawn_terms(random))
    for _ in range(3):
        feedback = random.choice([None, lambda failure: told.append(repr(shown(failure)))])
        try:
            found = (search(contract, acquire, sample, agree=agree, feedback=feedback) if random.random() < 0.5
                     else search.revise(contract, propose, sample, agree=agree, feedback=feedback))
            told.append(None if found is None else ([route.module.period for route in found.routes], found.tolerance,
                                                    found.level, found.cases))
        except (ValueError, KeyError) as error:
            told.append(str(error))
        told.append((search.decisions, search.requests, search.labels, search.evaluations, search.tests))
    return [repr(row) for row in told]


@pytest.mark.parametrize("first", range(0, 600, 100))
def test_searches_as_the_reference_does(first: int) -> None:
    for seed in range(first, first + 100):
        assert run(seed, EnsembleSearch) == run(seed, EnsembleSearchReference), seed


@pytest.mark.parametrize("level", ["-O0", "-O2"])
def test_an_elisa_program_searches_and_saves_its_search(tmp_path: Path, level: str) -> None:
    compiler, learn = os.getenv("ELISA_STAGE1"), os.getenv("ELISA_LEARN_SOURCES")
    if not compiler or not learn:
        pytest.skip("set ELISA_STAGE1 and ELISA_LEARN_SOURCES to build the program")
    source = Path(__file__).parents[1] / "native/voting.elisa"
    program = tmp_path / "voting"
    subprocess.run([compiler, level, "-Wnever-leak=strict", "-I", learn, "-emit", "exe", "-o", program, source],
                   check=True, timeout=120)
    assert subprocess.run([program], cwd=tmp_path, check=False, timeout=30).returncode == 0
