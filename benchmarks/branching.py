"""Finite contingent decisions from changing beliefs in several worlds."""

from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable
from itertools import cycle
from math import fsum
from random import Random

from nca.planner.branching import Belief, Branch, Branching, ContingentModel, Step, StochasticStep, Transition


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


def _check_policy(actual: Branch[int, int], expected: Branch[int, int]) -> int:
    """Compare every node of the bounded-depth fixtures, regardless of sibling order."""
    if actual.action != expected.action or not abs(actual.worth - expected.worth) <= 1e-12:
        raise RuntimeError("policy action or value disagrees with the reference")
    # Equal sizes and a lookup for each edge establish equal support without
    # constructing key views or traversing the same edges twice.
    if len(actual.then) != len(expected.then):
        raise RuntimeError("policy has different supported observations")
    nodes = 1
    if actual.then:
        for observation, child in actual.then.items():
            other = expected.then.get(observation)
            if other is None:
                raise RuntimeError("policy has different supported observations")
            nodes += _check_policy(child, other)
    return nodes


def policies() -> Callable[[], int]:
    """Compare the complete native policy against the recursive reference."""
    model, step, value, beliefs = _fixture()
    reference = [Branching(range(4), step, value, discount=.94).plan(belief, 5) for belief in beliefs]
    requests = cycle(zip(beliefs, reference, strict=True))

    def run() -> int:
        belief, expected = next(requests)
        return _check_policy(model.plan(belief, 5), expected)

    return run


def _reference_stochastic(belief: Belief, depth: int, actions: range, step: StochasticStep[int, int],
                          leaf: Callable[[Belief], float], discount: float) -> Branch[int, int]:
    """Direct recursion with normalized outcome beliefs."""
    if depth == 0:
        return Branch(None, leaf(belief))
    best: Branch[int, int] = Branch(None, float("-inf"))
    for action in actions:
        groups: dict[int, dict[tuple[Hashable, Hashable], float]] = {}
        rewards = []
        for (world, state), weight in belief.items():
            for edge in step(world, state, action):
                mass = weight * edge.probability
                if mass > 0.:
                    rewards.append(mass * edge.reward)
                    group = groups.setdefault(edge.observation, {})
                    pair = world, edge.after
                    group[pair] = group.get(pair, 0.) + mass
        branches = {}
        continuations = []
        for observation, group in groups.items():
            chance = fsum(group.values())
            after = {pair: mass / chance for pair, mass in group.items()}
            branch = _reference_stochastic(after, depth - 1, actions, step, leaf, discount)
            branches[observation] = branch
            continuations.append(chance * branch.worth)
        value = fsum(rewards) + discount * fsum(continuations)
        if value > best.worth:
            best = Branch(action, value, branches)
    return best


def _stochastic_fixture() -> tuple[ContingentModel[int, int], Callable[[Belief], Branch[int, int]], list[Belief]]:
    random = Random(216)
    pairs: tuple[tuple[Hashable, Hashable], ...] = tuple(
        (world, state) for world in range(3) for state in range(4))
    actions = range(3)
    discount = .9
    table = {(world, state, action): tuple(Transition(random.randrange(4), random.randrange(2),
                                                     random.uniform(-1, 1), probability)
                                           for probability in (.25, .75))
             for world, state in pairs for action in actions}
    leaves = {pair: random.uniform(-1, 1) for pair in pairs}

    def step(world: Hashable, state: Hashable, action: int) -> tuple[Transition[int], ...]:
        return table[world, state, action]

    def leaf(belief: Belief) -> float:
        return fsum(leaves[pair] * mass for pair, mass in belief.items())

    def reference(belief: Belief) -> Branch[int, int]:
        return _reference_stochastic(belief, 4, actions, step, leaf, discount)

    beliefs: list[Belief] = []
    for _ in range(16):
        mass = [random.random() for _ in pairs]
        total = fsum(mass)
        beliefs.append({pair: weight / total for pair, weight in zip(pairs, mass, strict=True)})
    model = ContingentModel.stochastic(pairs, actions, step, leaves, discount=discount)
    return model, reference, beliefs


def stochastic_policies() -> Callable[[], int]:
    """Compare every branch with an independent normalized search."""
    model, reference, beliefs = _stochastic_fixture()
    requests = cycle([(belief, reference(belief)) for belief in beliefs])

    def run() -> int:
        belief, expected = next(requests)
        return _check_policy(model.plan(belief, 4), expected)

    return run


def _retained(width: int) -> tuple[Callable[[], int], Callable[[], None]]:
    """The first observation identifies the world and thus the best next action."""
    pairs = [(world, 0) for world in range(width)]
    preferred: dict[Hashable, int] = {world: world % 2 for world in range(width)}

    def step(world: Hashable, state: Hashable, action: int) -> tuple[Hashable, Hashable, float]:
        return state, world, float(action == preferred[world])

    model = ContingentModel(pairs, (0, 1), step, dict.fromkeys(pairs, 0.))
    policy = model.retain(dict.fromkeys(pairs, 1. / width), 2)
    random = Random(309)
    count = 8192
    histories = [array("q", (random.randrange(width) for _ in range(count))) for _ in range(4)]
    expected = [array("q", (preferred[policy.observations[index]] for index in history))
                for history in histories]
    ends = array("q", range(1, count + 1))
    selected = array("q", [-1]) * count
    schedule = 0

    def run() -> int:
        nonlocal schedule
        policy.actions_after(histories[schedule], ends, selected)
        schedule = (schedule + 1) % len(histories)
        return count

    def check() -> None:
        if selected != expected[schedule - 1]:
            raise RuntimeError("retained policy disagrees with the known optimum")

    for _ in histories:
        run()
        check()
    return run, check


def retained_pair() -> tuple[Callable[[], int], Callable[[], None]]:
    return _retained(2)


def retained_medium() -> tuple[Callable[[], int], Callable[[], None]]:
    return _retained(16)


def retained_wide() -> tuple[Callable[[], int], Callable[[], None]]:
    return _retained(128)


def retained_search() -> Callable[[], int]:
    """Include stochastic search, ownership transfer and every supported action."""
    model, reference, beliefs = _stochastic_fixture()
    sample = model.retain(beliefs[0], 4)
    observations = {label: index for index, label in enumerate(sample.observations)}
    actions = {label: index for index, label in enumerate(sample.actions)}

    def prepare(belief: Belief) -> tuple[Belief, Branch[int, int], array[int], array[int], array[int]]:
        root = reference(belief)
        pending: list[tuple[Branch[int, int], tuple[int, ...]]] = [(root, ())]
        codes, ends, expected = array("q"), array("q"), array("q")
        while pending:
            node, path = pending.pop()
            codes.extend(path)
            ends.append(len(codes))
            expected.append(sample.TERMINAL if node.action is None else actions[node.action])
            for observation, child in node.then.items():
                pending.append((child, (*path, observations[observation])))
        return belief, root, codes, ends, expected

    requests = cycle([prepare(belief) for belief in beliefs])

    def run() -> int:
        belief, root, codes, ends, expected = next(requests)
        policy = model.retain(belief, 4)
        selected = array("q", [0]) * len(ends)
        policy.actions_after(codes, ends, selected)
        if selected != expected or not abs(policy.decision.worth - root.worth) <= 1e-12:
            raise RuntimeError("retained policy disagrees with normalized search")
        return len(ends)

    return run
