"""Decisions made in Elisa about what a Python learner offers, beside the plain Python ones; and an Elisa program that
learns and certifies without Python (§20.9, §20.16, §20.18, §20.22, §45.6, §50.8)."""

import os
import subprocess
from collections.abc import Callable, Hashable, Sequence
from pathlib import Path
from random import Random
from typing import Any

import pytest
from acquisition_reference import CertifiedAcquirerReference, ScreenReference

from nca.abi import Contract, Manifest, Module
from nca.retention.acquisition import CertifiedAcquirer, Ranked
from nca.retention.screening import FeasibilityScreen


class Noisy:
    """Adds one to a number, and errs on every number of a fixed remainder."""

    def __init__(self, name: str, contract: Contract, period: int) -> None:
        self.manifest = Manifest(name, "1", contract, effects=frozenset())
        self.period = period

    def invoke(self, *values: int) -> int:
        return sum(values) + (0 if self.period and values[0] % self.period == 0 else 1)


def drawn_terms(random: Random) -> dict[str, Any]:
    stages = sorted(random.sample(range(1, 40), random.choice([1, 1, 2, 3])))
    return dict(train=stages[-1], stages=stages, tolerance=random.choice([0.05, 0.2, 0.5]),
                confidence=random.choice([0.05, 0.5, 1e-9]), batch_limit=random.choice([None, 1, 7]),
                validation_cases=random.choice([None, None, 40, 200]), known_decisions=random.choice([None, None, 2]))


def run(seed: int, acquirer: Callable[..., Any], screen: Callable[..., Any]) -> list[object]:
    """Four decisions, with everything that the caller's functions were asked."""
    random = Random(seed)
    told: list[object] = []
    contract = Contract(random.choice([("a",), ("a", "b"), ()]), "c")
    span, lies, short = random.choice([2, 5, 10**6]), random.choice([0.0, 0.0, 0.5]), random.random() < 0.2

    def sample(asked: Contract, count: int) -> list[tuple[Any, Any]] | None:
        told.append(("sample", count))
        if short and random.random() < 0.1:
            return None if random.random() < 0.5 else [((), 0)] * random.choice([count - 1, count + 1])
        inputs = [tuple(random.randrange(span) for _ in contract.inputs) for _ in range(count)]
        return [(values[0] if len(values) == 1 else values, sum(values) + (1 if random.random() >= lies else 2))
                for values in inputs]

    def fit(asked: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]) -> Module | Ranked | None:
        told.append(("fit", list(keys), list(labels)))
        other = Contract(("other",), "c")

        def maker() -> Callable[[], Module | None]:
            name, period = f"expert{random.randrange(3)}", random.choice([0, 1, 7, 100]) if contract.inputs else 0
            chosen = other if random.random() < 0.02 else contract
            return (lambda: None) if random.random() < 0.2 else lambda: Noisy(name, chosen, period)

        if random.random() < 0.5:
            return maker()()
        return Ranked(tuple(maker() for _ in range(random.randrange(4))))

    def separates(first: int, second: int) -> bool:
        told.append(("separates", first, second))
        return first != second

    screened = screen(cases=random.choice([2, 20, 64]), confidence=random.choice([0.05, 0.3]), key=lambda key: key,
                      separates=separates) if random.random() < 0.5 else None
    acquire = acquirer(fit, sample, screen=screened, **drawn_terms(random))
    for _ in range(4):
        try:
            found = acquire(contract)
            told.append(None if found is None else (found.manifest.module_id, found.period))
        except ValueError as error:
            told.append(str(error))
        told.append((acquire.decisions, acquire.labels, dict(acquire.certified)))
        if screened is not None:
            told.append((screened.decisions, screened.rejections, screened.last))
    return told


@pytest.mark.parametrize("first", range(0, 600, 100))
def test_decides_as_the_reference_does(first: int) -> None:
    for seed in range(first, first + 100):
        assert run(seed, CertifiedAcquirer, FeasibilityScreen) == run(seed, CertifiedAcquirerReference, ScreenReference), seed


def test_a_function_that_raises_ends_the_decision_and_its_level_stays_spent() -> None:
    contract = Contract(("a",), "b")

    def fit(asked: Contract, keys: Sequence[Hashable], labels: Sequence[Hashable]) -> Module:
        raise KeyError("no memory")

    acquire = CertifiedAcquirer(fit, lambda _, count: [(1, 2)] * count, train=3, tolerance=0.5, confidence=0.5)
    with pytest.raises(KeyError, match="no memory"):
        acquire(contract)
    assert (acquire.decisions, acquire.labels) == (1, 3)
    with pytest.raises(ValueError, match="an input and its label"):
        CertifiedAcquirer(fit, lambda _, count: [(1, 2, 3)] * count, train=3, tolerance=0.5,
                          confidence=0.5)(contract)  # type: ignore[arg-type, misc, list-item, return-value]


@pytest.mark.parametrize("level", ["-O0", "-O2"])
def test_an_elisa_program_learns_certifies_and_keeps_its_record(tmp_path: Path, level: str) -> None:
    compiler, learn = os.getenv("ELISA_STAGE1"), os.getenv("ELISA_LEARN_SOURCES")
    if not compiler or not learn:
        pytest.skip("set ELISA_STAGE1 and ELISA_LEARN_SOURCES to build the program")
    source = Path(__file__).parents[1] / "native/acquiring.elisa"
    program = tmp_path / "acquiring"
    subprocess.run([compiler, level, "-Wnever-leak=strict", "-I", learn, "-emit", "exe", "-o", program, source],
                   check=True, timeout=120)
    assert subprocess.run([program], cwd=tmp_path, check=False, timeout=30).returncode == 0
