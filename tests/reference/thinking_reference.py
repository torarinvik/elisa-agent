"""Thinking, written in Python: what the tests compare the kernel with (THEORY §76)."""

from __future__ import annotations

import math
from collections.abc import Generator, Iterable, Iterator, Sequence
from dataclasses import replace
from itertools import tee

from nca.abi import Request
from nca.memory.working import WorkingMemory
from nca.thinking import Adapting, Asking, Concept, Thought, Thresholds


def _meets(chance: float, wait: float, act: float, thresholds: Thresholds) -> bool:
    if chance < thresholds.prob:
        return False
    if thresholds.ratio_bound == "maximum":
        return act > 0 and wait <= thresholds.ratio * act
    return wait >= thresholds.ratio * act


def _risk(value: float, name: str) -> float:
    if not 0.0 <= value <= 1.0:
        raise ValueError(f"{name} must lie between nought and one")
    return float(value)


class _Replay:
    """Restart a single-use source without evaluating beyond the current budget."""

    def __init__(self, source: Iterator[Concept]) -> None:
        self._source = source

    def __iter__(self) -> Iterator[Concept]:
        self._source, traversal = tee(self._source)
        return traversal


def think(concepts: Iterable[Concept], memory: WorkingMemory, thresholds: Thresholds | Adapting = Thresholds(), *,
          wait: float = 1.0, budget: float = math.inf, ask: Asking | None = None, rounds: int = 4,
          passes: int = 1) -> Thought:
    """Ask the concepts in turn until a hypothesis is put out, the step is settled, or the budget would be passed.

    ``wait`` is the risk of going on where no concept reads it; with the default nothing is gained by going on,
    so the best hypothesis is taken as soon as its chance reaches the threshold. Where no concept gives a risk
    of putting out now it is one less the best chance. A concept whose cost would pass ``budget`` is not asked,
    nor any after it. With ``ask``, a hypothesis taken that is an asking of the kernel is served, its answer
    noted for this step under the type asked for, and the concepts asked again from the first; after ``rounds``
    askings in a step a further one is not served and nothing is put out.
    ``passes`` permits additional traversals of the concepts on the same input. A completed
    traversal carries its latest opinion and scratchpad into the next. Settlement, output and
    the cost budget stop refinement immediately. Kernel answers restart the opinion independently
    under ``rounds`` and share the same budget and remaining extra traversals.
    A service exposing ``ask_with_budget(request, remaining)``, including ``through``, receives the
    remaining finite budget before execution. A one-argument callback reports its cost after execution.
    """
    if type(rounds) is not int or rounds < 0:
        raise ValueError("rounds must be a nonnegative integer")
    if type(passes) is not int or passes < 1:
        raise ValueError("passes must be a positive integer")
    if math.isnan(budget) or budget < 0:
        raise ValueError("thinking budget must be nonnegative")
    if isinstance(concepts, Iterator) and (passes > 1 or (ask is not None and rounds)):
        concepts = _Replay(concepts)
    risk, asked, spent, asks = _risk(wait, "the risk of going on"), 0, 0.0, 0
    best: int | None = None
    chance, acting = 0.0, 1.0
    hypotheses: Sequence[object] | None = None
    given = taken = None
    while True:
        for concept in concepts:
            cost = concept.cost
            if cost < 0 or math.isnan(cost):
                raise ValueError("a concept's cost must not be below nought")
            if spent + cost > budget:
                break
            opinion = concept.think(memory)
            asked, spent = asked + 1, spent + cost
            if opinion.wait is not None:
                risk = _risk(opinion.wait, "the risk of going on")
            if opinion.act is not None:
                given = _risk(opinion.act, "the risk of putting out now")
            if opinion.hypotheses is not None and opinion.chances is None:
                raise ValueError("replacement hypotheses need corresponding chances")
            if opinion.chances is not None:
                if len(opinion.chances) == 0 or (opinion.hypotheses is not None and len(opinion.hypotheses) != len(opinion.chances)):
                    raise ValueError("an opinion needs one chance for each of at least one hypothesis")
                hypotheses = opinion.hypotheses
                chance = -1.0
                for index, value in enumerate(opinion.chances):
                    if not 0.0 <= value <= 1.0:
                        raise ValueError("a hypothesis's chance must lie between nought and one")
                    if value > chance:
                        best, chance = index, float(value)
            if best is not None:
                acting = 1.0 - chance if given is None else given
                bounds = thresholds
                if callable(bounds):
                    bounds = bounds(Thought(None, best, chance, risk, acting, asked, spent, asks))
                if _meets(chance, risk, acting, bounds):
                    taken = best if hypotheses is None else hypotheses[best]
                    break
            if opinion.settled:
                break
        else:
            if passes > 1 and concepts:
                passes -= 1
                continue
        if given is not None:
            acting = given
        if not isinstance(taken, Request) or ask is None:
            return Thought(taken, best, chance, risk, acting, asked, spent, asks)
        if asks == rounds:
            return Thought(None, best, chance, risk, acting, asked, spent, asks)
        budgeted = getattr(ask, "ask_with_budget", None) if math.isfinite(budget) else None
        answer = ask(taken) if budgeted is None else budgeted(taken, budget - spent)
        if not math.isfinite(answer.cost) or answer.cost < 0:
            raise ValueError("request cost must be finite and nonnegative")
        memory.scratch.note(taken.type_id, answer.value, life=1)
        spent, asks = spent + answer.cost, asks + 1
        best, chance, acting, given, taken = None, 0.0, 1.0, None, None
        hypotheses = None


def thinking(concepts: Iterable[Concept], memory: WorkingMemory, thresholds: Thresholds | Adapting = Thresholds(), *,
             wait: float = 1.0, budget: float = math.inf, rounds: int = 4,
             passes: int = 1) -> Generator[Request, object, Thought]:
    """``think`` that yields each asking taken, and asks the concepts again with what is sent back."""
    asked, spent, asks = 0, 0.0, 0
    concepts = _Replay(concepts) if isinstance(concepts, Iterator) else concepts
    while True:
        thought = think(concepts, memory, thresholds, wait=wait, budget=budget - spent, rounds=0, passes=passes)
        asked, spent, out = asked + thought.asked, spent + thought.cost, thought.out
        if not isinstance(out, Request) or asks == rounds:
            return replace(thought, out=None if isinstance(out, Request) else out, asked=asked, cost=spent, asks=asks)
        memory.scratch.note(out.type_id, (yield out), life=1)
        asks += 1
