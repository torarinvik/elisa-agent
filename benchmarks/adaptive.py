"""Horizon selection, contingent search, and deep audits in one episode."""

from __future__ import annotations

from array import array
from collections.abc import Callable
from math import fsum

from branching import _fixture as _decision_fixture

from nca.planner.branching import Belief, Branching, ContingentModel, Step, outcomes
from nca.planner.horizon import AdaptivePlanner, Horizon


Episode = list[tuple[int, Belief]]


def _fixture() -> tuple[ContingentModel[int, int], Step[int, int], Callable[[Belief], float], Episode]:
    model, step, leaf, beliefs = _decision_fixture()
    episode = [(context, beliefs[context]) for _ in range(8) for context in range(2)]
    return model, step, leaf, episode


def _reference(horizon: Horizon, step: Step[int, int], leaf: Callable[[Belief], float],
               episode: Episode) -> list[tuple[int, int, float]]:
    result = []
    for context, belief in episode:
        planner = Branching(range(4), step, leaf, discount=.94)
        depth = horizon.depth(context)
        decision = planner.plan(belief, depth)
        action = 0 if decision.action is None else decision.action
        if depth == horizon.deepest:
            losses = {}
            for shallower in horizon.depths:
                alternative = planner.plan(belief, shallower).action
                reward, branches = outcomes(belief, 0 if alternative is None else alternative, step)
                deep_value = reward + .94 * fsum(
                    mass * planner.plan(after, depth - 1).worth for mass, after in branches.values())
                losses[shallower] = decision.worth - deep_value
            horizon.judged(context, losses)
        result.append((depth, action, decision.worth))
    return result


def visits() -> Callable[[], int]:
    """Plan for a batch of labeled contexts and beliefs."""
    return _workload(encoded=False)


def encoded_visits() -> Callable[[], int]:
    """Plan for context codes and numerical beliefs from a host."""
    return _workload(encoded=True)


def _workload(*, encoded: bool) -> Callable[[], int]:
    model, step, leaf, episode = _fixture()
    reference = Horizon([0, 1, 4], lambda depth: depth * .035, settle=1, check=8)
    planner = AdaptivePlanner(reference.prepare((0, 1)), model, reflex=0)
    _reference(reference, step, leaf, episode)
    expected = _reference(reference, step, leaf, episode)
    assert _reference(reference, step, leaf, episode) == expected
    contexts = array("q", (context for context, _ in episode))
    beliefs = array("d", (weight for _, belief in episode for weight in belief.values()))
    planner.run_encoded(contexts, beliefs)  # Settle the native state.
    depths, actions, values = zip(*expected, strict=True)

    def run() -> int:
        result = planner.run_encoded(contexts, beliefs) if encoded else planner.run(episode)
        if tuple(result.depths) != depths or tuple(result.action_codes) != actions:
            raise RuntimeError("adaptive choices disagree with the independent reference")
        if any(abs(found - want) > 1e-12 for found, want in zip(result.values, values, strict=True)):
            raise RuntimeError("adaptive values disagree with the independent reference")
        return len(episode)

    return run
