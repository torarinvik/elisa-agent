"""Horizon selection, contingent search, and deep audits in one episode."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Sequence
from math import fsum

from branching import _fixture as _decision_fixture

from nca.planner.branching import Belief, Branching, ContingentModel, Step, narrowed, outcomes
from nca.planner.horizon import AdaptiveDecisions, AdaptivePlanner, AdaptiveSimulation, Horizon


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


def visits() -> tuple[Callable[[], int], Callable[[], None]]:
    """Plan for a batch of labeled contexts and beliefs."""
    return _workload(encoded=False)


def encoded_visits() -> tuple[Callable[[], int], Callable[[], None]]:
    """Plan for context codes and numerical beliefs from a host."""
    return _workload(encoded=True)


def _workload(*, encoded: bool) -> tuple[Callable[[], int], Callable[[], None]]:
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
    latest: list[AdaptiveDecisions[int]] = []

    def run() -> int:
        latest[:] = [planner.run_encoded(contexts, beliefs) if encoded else planner.run(episode)]
        return len(episode)

    def check() -> None:
        result = latest[0]
        if tuple(result.depths) != depths or tuple(result.action_codes) != actions:
            raise RuntimeError("adaptive choices disagree with the independent reference")
        if any(abs(found - want) > 1e-12 for found, want in zip(result.values, values, strict=True)):
            raise RuntimeError("adaptive values disagree with the independent reference")

    return run, check


def _simulate_reference(horizon: Horizon, step: Step[int, int], leaf: Callable[[Belief], float],
                        contexts: Sequence[int], initial: Belief, actual: tuple[Hashable, Hashable]
                        ) -> tuple[list[tuple[int, int, float, int, float]], tuple[Hashable, Hashable], Belief]:
    trace = []
    belief = initial
    world, state = actual
    for context in contexts:
        depth, action, value = _reference(horizon, step, leaf, [(context, belief)])[0]
        after, observation, reward = step(world, state, action)
        belief = narrowed(belief, action, observation, step)
        trace.append((depth, action, value, observation, reward))
        state = after
    return trace, (world, state), belief


def simulations() -> tuple[Callable[[], int], Callable[[], None]]:
    return _simulations(encoded=False)


def encoded_simulations() -> tuple[Callable[[], int], Callable[[], None]]:
    return _simulations(encoded=True)


def _simulations(*, encoded: bool) -> tuple[Callable[[], int], Callable[[], None]]:
    model, step, leaf, beliefs = _decision_fixture()
    reference = Horizon([0, 1, 4], lambda depth: depth * .035, rate=1., settle=1, check=8)
    planner = AdaptivePlanner(reference.prepare((0, 1)), model, reflex=0)
    contexts = array("q", [0, 1]) * 8
    initial = beliefs[0]
    actual = next(iter(initial))
    mass = array("d", initial.values())
    _simulate_reference(reference, step, leaf, contexts, initial, actual)
    planner.simulate_encoded(contexts, mass, 0)
    trace, final_state, posterior = _simulate_reference(reference, step, leaf, contexts, initial, actual)
    assert _simulate_reference(reference, step, leaf, contexts, initial, actual) == (trace, final_state, posterior)

    depths, actions, values, observations, rewards = zip(*trace, strict=True)

    latest: list[AdaptiveSimulation[int, int]] = []

    def run() -> int:
        latest[:] = [planner.simulate_encoded(contexts, mass, 0) if encoded
                     else planner.simulate(contexts, initial, actual)]
        return len(contexts)

    def check() -> None:
        result = latest[0]
        decisions = result.decisions
        chosen = tuple(map(decisions.action_labels.__getitem__, decisions.action_codes))
        seen = tuple(map(result.observation_labels.__getitem__, result.observation_codes))
        if (tuple(decisions.depths) != depths or chosen != actions
                or seen != observations or tuple(result.rewards) != rewards):
            raise RuntimeError("closed-loop decisions or observations disagree with the reference")
        for found, expected in zip(decisions.values, values, strict=True):
            if not abs(found - expected) <= 1e-12:
                raise RuntimeError("closed-loop value disagrees with the reference")
        final = result.belief()
        if (result.last_state != final_state or final.keys() != posterior.keys()
                or any(abs(mass - posterior[key]) > 1e-12 for key, mass in final.items())):
            raise RuntimeError("closed-loop posterior disagrees with the reference")

    return run, check
