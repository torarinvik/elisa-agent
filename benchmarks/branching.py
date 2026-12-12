"""Finite contingent decisions from changing beliefs in several worlds."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable
from itertools import cycle
from math import fsum
from random import Random

from nca.planner.branching import Belief, Branching, ContingentModel, Step


def _fixture() -> tuple[ContingentModel[int, int], Step[int, int], Callable[[Belief], float], list[Belief]]:
    random = Random(209)
    pairs: tuple[tuple[Hashable, Hashable], ...] = tuple(
        (world, state) for world in range(6) for state in range(5))
    actions = range(4)
    table = {(world, state, action): (random.randrange(5), random.randrange(3), random.uniform(-1, 1))
             for world, state in pairs for action in actions}
    leaves = {pair: random.uniform(-1, 1) for pair in pairs}

    def step(world: Hashable, state: Hashable, action: int) -> tuple[int, int, float]:
        return table[world, state, action]

    def value(belief: Belief) -> float:
        return fsum(leaves[pair] * weight for pair, weight in belief.items())

    beliefs: list[Belief] = []
    for _ in range(32):
        masses = [random.random() for _ in pairs]
        total = fsum(masses)
        beliefs.append({pair: mass / total for pair, mass in zip(pairs, masses, strict=True)})
    return ContingentModel(pairs, actions, step, leaves, discount=.94), step, value, beliefs


def decisions() -> Callable[[], int]:
    """Evaluate new labeled beliefs and return each decision to Python."""
    return _decisions()


def encoded_decisions() -> Callable[[], int]:
    """Evaluate beliefs that arrive as dense vectors in declared state order."""
    return _decisions(encoded=True)


def _decisions(*, encoded: bool = False) -> Callable[[], int]:
    model, step, value, beliefs = _fixture()
    reference = [Branching(range(4), step, value, discount=.94).plan(belief, 5) for belief in beliefs]
    vectors = [array("d", belief.values()) for belief in beliefs]
    requests = cycle(zip(beliefs, vectors, reference, strict=True))

    def run() -> int:
        belief, vector, expected = next(requests)
        actual = model.decide_encoded(vector, 5) if encoded else model.decide(belief, 5)
        if actual.action != expected.action or abs(actual.worth - expected.worth) > 1e-12:
            raise RuntimeError("native contingent decision disagrees with recursive reference")
        return actual.steps

    return run
