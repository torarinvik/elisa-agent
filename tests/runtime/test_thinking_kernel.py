"""Thinking of the kernel against the same loop written in Python (THEORY §76)."""

from __future__ import annotations

import math
from collections.abc import Callable, Generator, Iterator
from random import Random
from typing import Any

import pytest
import thinking_reference as reference

from nca.abi import Request
from nca.memory.working import WorkingMemory
from nca.thinking import Answer, Concept, Opinion, Thought, Thresholds, think, thinking


class Drawn:
    """A concept that draws its opinions, some of them refused, and writes down that it was asked."""

    def __init__(self, name: int, random: Random, asked: list[object], faults: bool) -> None:
        self.cost = random.choice((0, 1, .5, 2.))
        self.name, self.random, self.asked, self.faults = name, random, asked, faults

    def think(self, memory: WorkingMemory) -> Opinion:
        random = self.random
        self.asked.append((self.name, memory.scratch.read("answer")))
        chances = None
        if random.random() < .7:
            chances = [random.choice((0., .5, 1, random.random())) for _ in range(random.randint(1, 4))]
        hypotheses = None
        if chances is not None and random.random() < .7:
            hypotheses = [random.choice((None, "act", ("do", 1), Request((), "answer"))) for _ in chances]
        if self.faults and random.random() < .1:
            return random.choice((Opinion([]), Opinion(None, ["act"]), Opinion([.5], ["one", "two"]), Opinion([1.5]),
                                  Opinion([.5], wait=-1.), Opinion([.5], act=math.nan), Opinion([math.nan])))
        return Opinion(chances, hypotheses, random.choice((None, random.random())), random.choice((None, 0., random.random())),
                       random.random() < .1)


def run(thinker: Callable[..., Thought], seed: int) -> tuple[object, list[object]]:
    random, asked = Random(seed), list[object]()
    faults, lazy = random.random() < .3, random.random() < .4
    concepts: list[Concept] = [Drawn(name, random, asked, faults) for name in range(random.randint(0, 4))]

    def drawn() -> Iterator[Concept]:
        for concept in concepts:
            asked.append("next")
            yield concept

    fixed = Thresholds(random.choice((0., .6, .9, 1.)), random.choice((0., 1., 3.)), random.choice(("minimum", "maximum")))

    def adapting(thought: Thought) -> Thresholds:
        asked.append(thought)
        return Thresholds(min(1., .5 + .1 * thought.asked), fixed.ratio, fixed.ratio_bound)

    def ask(request: Request) -> Answer:
        asked.append(request)
        return Answer(len(asked), random.choice((0., .5)))

    memory = WorkingMemory({"input": 1})
    memory.scratch.note("answer", "none yet")
    settings: dict[str, Any] = {"wait": random.choice((1., .3)), "budget": random.choice((math.inf, 0, 2, 6.)),
                                "rounds": random.randint(0, 3), "passes": random.randint(1, 3),
                                "ask": ask if random.random() < .6 else None}
    try:
        found: object = thinker(drawn() if lazy else concepts, memory, adapting if random.random() < .3 else fixed, **settings)
    except ValueError:
        found = ValueError
    return found, asked


@pytest.mark.parametrize("first", range(0, 3000, 250))
def test_thinking_matches_the_reference_question_for_question(first: int) -> None:
    for seed in range(first, first + 250):
        assert run(think, seed) == run(reference.think, seed), seed


def served(thinker: Callable[..., Generator[Request, object, Thought]]) -> Callable[..., Thought]:
    """A thinker whose askings, taken from it one after another, are served by ``ask``."""
    def through(*given: Any, ask: Callable[[Request], Answer] | None, **settings: Any) -> Thought:
        step = thinker(*given, **settings)
        try:
            request = next(step)
            while True:
                request = step.send(None if ask is None else ask(request).value)
        except StopIteration as done:
            return done.value
    return through


@pytest.mark.parametrize("first", range(0, 3000, 250))
def test_a_step_in_turns_matches_the_reference_question_for_question(first: int) -> None:
    for seed in range(first, first + 250):
        assert run(served(thinking), seed) == run(served(reference.thinking), seed), seed


def test_errors_of_the_host_pass() -> None:
    class Broken:
        cost = 0.

        def think(self, memory: WorkingMemory) -> Opinion:
            raise LookupError("no opinion")

    memory = WorkingMemory({"input": 1})
    with pytest.raises(LookupError, match="no opinion"):
        think([Broken()], memory)
    with pytest.raises(AttributeError):
        think([object()], memory)
    with pytest.raises(ZeroDivisionError):
        think(iter([1 // 0 for _ in range(1)]), memory)
