"""The Python reference of the native apprentice (``nca.learning.apprentice``), with the kernel's functions and numbers.

An action is a number from 0 on, where 0 stands for none, and an observation is a number from 0 on.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Hashable, Iterator, Mapping, Sequence

from nca.learning.references.takeover import Evidence, Judged, merge
from nca.learning.state_machine import Machine, Word
from nca.learning.takeover import UNLABELLED

History = tuple[int, ...]
Marks = dict[History, frozenset[int]]


class Apprenticeship:
    """What an apprentice has been shown, and the machine it makes of that."""

    def __init__(self, unjudged: int, needed: int, share: float, rounds: int) -> None:
        self.unjudged, self.needed, self.share, self.rounds = unjudged, needed, share, rounds
        self.machine = Machine({}, (0,))
        self.takeovers = 0
        self.episodes: list[History] = []
        self.good: dict[History, Counter[int]] = {}
        self.marks: dict[History, Counter[int]] = {}
        self.believed: Marks = {}

    def rebuild(self) -> None:
        merged = merge(self.judged())
        self.machine = Machine(merged.transitions, tuple([0 if answer == UNLABELLED else answer
                                                          for answer in merged.outputs]))

    def judge(self) -> Marks:
        """The marks believed on the current machine."""
        good: Counter[tuple[int, int, int]] = Counter()
        bad: Counter[tuple[int, int, int]] = Counter()
        placed: list[tuple[History, int, tuple[int, int, int]]] = []
        visited: set[History] = set()
        for seen in self.episodes:
            state: int | None = 0
            for step, symbol in enumerate(seen):
                history, before = seen[:step + 1], state
                state = self.machine.transitions.get((before, symbol))
                if history not in visited:
                    visited.add(history)
                    for action, count in self.good.get(history, {}).items():
                        good[before, symbol, action] += count
                    for action, count in self.marks.get(history, {}).items():
                        bad[before, symbol, action] += count
                        placed.append((history, action, (before, symbol, action)))
                if state is None:
                    break
        believed: dict[History, set[int]] = {}
        for history, action, key in placed:
            if self.marks[history][action] >= self.needed or (
                    bad[key] >= self.needed and bad[key] > self.share * (bad[key] + good[key])):
                believed.setdefault(history, set()).add(action)
        return {history: frozenset(actions) for history, actions in believed.items()}

    def judged(self) -> Iterator[Judged]:
        """The episodes with what is known after each history, each history given once."""
        visited: set[History] = set()
        for seen in self.episodes:
            steps: list[Evidence | None] = []
            for step in range(len(seen)):
                history = seen[:step + 1]
                known, marked = self.good.get(history), self.believed.get(history, frozenset())
                fresh = history not in visited and (known is not None or bool(marked))
                visited.add(history)
                steps.append(Evidence(good=Counter(known or ()), bad=marked) if fresh else None)
            yield seen, tuple(steps)


def apprenticeship(unjudged: int, needed: int, share: float, rounds: int) -> Apprenticeship:
    return Apprenticeship(unjudged, needed, share, rounds)


def taken_over(learner: Apprenticeship, seen: Sequence[int], actions: Sequence[int], played: int, asked: bool,
               late: int) -> None:
    """Learn from an episode the teacher took over; -1 stands for an action that was not shown."""
    history = tuple(seen)
    learner.takeovers += 1
    learner.episodes.append(history)
    blamed = played - 1 - late
    for step, action in enumerate(actions):
        if step <= blamed - learner.unjudged or (step >= played and action >= 0):
            learner.good.setdefault(history[:step + 1], Counter())[action] += 1
    if blamed >= 0 and not asked:
        learner.marks.setdefault(history[:blamed + 1], Counter())[actions[blamed]] += 1
    for place, marks in learner.marks.items():
        for action in set(marks) & set(learner.good.get(place, ())):
            del marks[action]
    for attempt in range(learner.rounds):
        believed = learner.judge()
        if attempt and believed == learner.believed:
            break
        learner.believed = believed
        learner.rebuild()


def apprentice_takeovers(learner: Apprenticeship) -> int:
    return learner.takeovers


def apprentice_action(learner: Apprenticeship, numbers: Mapping[Hashable, int], seen: Word) -> int:
    state: int | None = 0
    for symbol in seen:
        state = learner.machine.transitions.get((state, numbers.get(symbol, -1)))
        if state is None:
            return 0
    return learner.machine.outputs[state]


def apprentice_moves(learner: Apprenticeship) -> list[int]:
    return [number for (state, symbol), following in learner.machine.transitions.items()
            for number in (state, symbol, following)]


def apprentice_answers(learner: Apprenticeship) -> list[int]:
    return list(learner.machine.outputs)


def write_apprenticeship(learner: Apprenticeship) -> list[int]:
    """Everything that is learned, as the kernel writes it."""
    nodes: dict[History, int] = {(): 0}
    for seen in learner.episodes:
        for step in range(len(seen)):
            nodes.setdefault(seen[:step + 1], len(nodes))
    words = [learner.takeovers, len(learner.episodes)]
    for seen in learner.episodes:
        words += (len(seen), *seen)
    good = sorted((nodes[history], history) for history, counts in learner.good.items() if counts)
    marks = sorted((nodes[history], history) for history, counts in learner.marks.items() if counts)
    words.append(sum(len(learner.good[history]) for _, history in good))
    words += [word for node, history in good for action, count in learner.good[history].items()
              for word in (node, action, count)]
    words.append(sum(len(learner.marks[history]) for _, history in marks))
    words += [word for node, history in marks for action, count in learner.marks[history].items()
              for word in (node, action, count, int(action in learner.believed.get(history, ())))]
    return words


def read_apprenticeship(learner: Apprenticeship, words: Sequence[int]) -> None:
    """Learns what such numbers describe, as one that has learned nothing."""
    numbers = iter(words)
    learner.takeovers = next(numbers)
    nodes: list[History] = [()]
    known = {()}
    for _ in range(next(numbers)):
        seen = tuple([next(numbers) for _ in range(next(numbers))])
        learner.episodes.append(seen)
        fresh = [seen[:step + 1] for step in range(len(seen)) if seen[:step + 1] not in known]
        nodes += fresh
        known.update(fresh)
    for _ in range(next(numbers)):
        node, action, count = next(numbers), next(numbers), next(numbers)
        learner.good.setdefault(nodes[node], Counter())[action] = count
    for _ in range(next(numbers)):
        node, action, count, believed = next(numbers), next(numbers), next(numbers), next(numbers)
        learner.marks.setdefault(nodes[node], Counter())[action] = count
        if believed:
            learner.believed[nodes[node]] = learner.believed.get(nodes[node], frozenset()) | {action}
    learner.rebuild()
