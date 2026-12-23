"""Thinking: concepts that hold hypotheses, and the decision to put out now or to go on (§76).

A concept is whatever the host makes of what the memory holds. The frame gives it a cost and no meaning, and
never looks inside. Asked at a step, a concept gives an opinion: hypotheses, each with the chance that taking
it now is right, and, where it reads them, the risk of going on and the risk of putting out now. A hypothesis
is anything that could be done now; the frame reads none, except that one kind is its own: an asking of the
kernel (``nca.abi.Request``). The concepts are asked in the order the host gives them, the cheaper first,
each free to read what those before it left on the memory's scratchpad. After each the step is summed up
(§76.1): the best hypothesis and its chance, and the two risks. The hypothesis is taken where its chance
reaches its threshold and the risk ratio meets its bound (by default the lower bound of §76.2). Otherwise
the next concept is asked; when none is left, the budget is spent or a concept says the step is settled,
nothing is put out, and thinking goes on with what the next step brings (§76.5).

A hypothesis taken is put out, unless it is an asking of the kernel and the host gave a way to ask: then the
kernel serves it within the step, its answer is left on the scratchpad under the type asked for, and the
concepts are asked again, at most a stated number of times a step (§76.6). An expert the kernel is itself
running has no kernel to ask; ``thinking`` is ``think`` for it, handing each asking to whoever runs the expert.

Asking while unsure, what an asking is worth and how sure to be (§76.13 to §76.16) are in ``nca.asking``.

Nothing here says what a hypothesis is, how a chance is come by, what a risk is the risk of, or what is asked
about.
"""
from __future__ import annotations

import math
from collections.abc import Callable, Generator, Iterable, Sequence
from dataclasses import dataclass
from typing import Any, Literal, Protocol

from nca import native
from nca.abi import Message, Request
from nca.memory.working import WorkingMemory
from nca.runtime import Resolver, UnresolvedRequest, attempt
from nca.workspace import Workspace


@dataclass(frozen=True)
class Opinion:
    """What a concept holds at a step. ``chances`` gives each hypothesis the chance that taking it now is
    right, and ``hypotheses`` says what they are; left ``None``, a hypothesis is its place among the chances.
    ``wait`` is the risk of going on and ``act`` the risk of putting out now. A concept says what it reads
    and leaves the rest ``None``, which keeps what the concepts before it said. ``settled`` says that no
    later concept would change what is done at this step."""

    chances: Sequence[float] | None = None
    hypotheses: Sequence[object] | None = None
    wait: float | None = None
    act: float | None = None
    settled: bool = False


class Concept(Protocol):
    """Whatever gives an opinion of a step from what the memory holds, at a stated cost."""

    cost: float

    def think(self, memory: WorkingMemory) -> Opinion: ...


@dataclass(frozen=True)
class Thresholds:
    """Minimum confidence and a bound on waiting risk divided by acting risk.

    The minimum ratio follows §76.2. A maximum ratio expresses the upper-bound
    decision rule printed in the cognitive-model diagram. At zero acting risk
    the reported ratio is infinite, including when both risks are zero.
    """

    prob: float = 0.0
    ratio: float = 1.0
    ratio_bound: Literal["minimum", "maximum"] = "minimum"

    def __post_init__(self) -> None:
        if not 0. <= self.prob <= 1.:
            raise ValueError("confidence threshold must be between zero and one")
        if not math.isfinite(self.ratio) or self.ratio < 0:
            raise ValueError("risk ratio threshold must be finite and nonnegative")
        if self.ratio_bound not in ("minimum", "maximum"):
            raise ValueError("risk ratio bound must be minimum or maximum")


@dataclass(frozen=True)
class Thought:
    """How a step stood when thinking stopped: what is put out, if anything; the place of the best hypothesis
    and its chance; the risk of going on and of putting out now; how many times a concept was asked, what the
    concepts and the kernel cost, and how many askings the kernel served."""

    out: object | None
    best: int | None
    chance: float
    wait: float
    act: float
    asked: int
    cost: float
    asks: int = 0

    @property
    def ratio(self) -> float:
        """The risk of going on over the risk of putting out now; infinite where putting out risks nothing."""
        return self.wait / self.act if self.act > 0 else math.inf

    @property
    def tilt(self) -> float:
        """Where the risk lies, as one number: the share of the two risks that is in putting out now. Nought
        where all the risk is in going on, one where all is in putting out, a half where there is none. With
        positive total risk, a lower bound ``ratio`` on the quotient holds where this is at most ``1 / (1 + ratio)``
        (§76.1)."""
        whole = self.wait + self.act
        return self.act / whole if whole > 0 else 0.5


@dataclass(frozen=True)
class Answer:
    """What an asking of the kernel gave: the value, ``None`` where it could give none, and what it cost."""

    value: object | None
    cost: float = 0.0


Adapting = Callable[[Thought], Thresholds]
"""Thresholds that turn on how the step stands: given the summing up so far, the thresholds to hold it to."""

Asking = Callable[[Request], Answer]
"""A way to ask the kernel."""


@dataclass(frozen=True)
class KernelAsking:
    """A callable kernel adapter that can also admit a request against a remaining step budget."""

    kernel: Resolver
    workspace: Workspace
    budget: int
    cost_budget: float | None

    def __call__(self, request: Request) -> Answer:
        return self._serve(request, self.cost_budget)

    def ask_with_budget(self, request: Request, remaining: float) -> Answer:
        limit = remaining if self.cost_budget is None else min(self.cost_budget, remaining)
        return self._serve(request, limit)

    def _serve(self, request: Request, limit: float | None) -> Answer:
        before = self.workspace.spent
        route = self.kernel.resolve(request, ())
        if route is None:
            return Answer(None)
        assert isinstance(request.inputs, tuple)  # Request normalizes mappings at construction.
        inputs = [Message(type_id, value, "input") for type_id, value in request.inputs]
        try:
            result = attempt(route, inputs, self.workspace, self.budget, self.kernel, limit)
        except UnresolvedRequest:
            result = None
        return Answer(None if result is None else result.payload, self.workspace.spent - before)


def through(kernel: Resolver, workspace: Workspace, *, budget: int, cost_budget: float | None = None) -> KernelAsking:
    """Serve a request under its invocation and cost caps, further limited by a finite thinking budget."""
    if cost_budget is not None and (not math.isfinite(cost_budget) or cost_budget < 0):
        raise ValueError("cost_budget must be finite and nonnegative")
    return KernelAsking(kernel, workspace, budget, cost_budget)


def decides(chance: float, wait: float, act: float, thresholds: Thresholds) -> bool:
    """Apply the confidence and risk bounds to one candidate."""
    kernel = native.required("thinking")
    try:
        return kernel.meets(chance, wait, act, thresholds.prob, thresholds.ratio, thresholds.ratio_bound == "maximum")
    except kernel.ThinkingError as error:
        raise ValueError("a chance and the two risks must lie between nought and one") from error


_REFUSALS = {
    "Rule": "a step needs rounds from nought on, a positive number of passes and a nonnegative budget",
    "Stopped": "replacement hypotheses need corresponding chances",
    "Cost": "a concept's cost must not be below nought",
    "Risk": "a hypothesis's chance and the risks of going on and of putting out now must lie between nought and one",
    "Chances": "an opinion needs one chance for each of at least one hypothesis",
    "AskingCost": "request cost must be finite and nonnegative"}


# What the kernel reads of concepts, opinions and thresholds, in its order.
_NAMES = ("think", "cost", "wait", "act", "chances", "hypotheses", "settled", "prob", "ratio", "ratio_bound")


class _refusing:  # noqa: N801
    """Has what the kernel refuses of a step raised as a ``ValueError``."""

    def __init__(self, kernel: Any) -> None:
        self.kernel = kernel

    def __enter__(self) -> None:
        pass

    def __exit__(self, kind: type[BaseException] | None, error: BaseException | None, trace: object) -> None:
        if kind is self.kernel.ThinkingError:
            raise ValueError(_REFUSALS[getattr(error, "variant", "Rule")]) from error


class _Step:
    """What the kernel asks of the host at a step, with the concepts seen of an iterator, which are asked again."""

    def __init__(self, concepts: Iterable[Concept], memory: WorkingMemory, thresholds: Thresholds | Adapting,
                 serve: Callable[[Request, float], float] | None = None) -> None:
        self.kernel = native.required("thinking")
        self.asked = (concepts, memory, thresholds, serve, Request, Thought, _NAMES, None)
        self.seen: list[Concept] = []

    def think(self, wait: float, budget: float, rounds: int, passes: int) -> Thought:
        held: list = [None] * 5
        with _refusing(self.kernel):
            self.kernel.think(self.asked, self.seen, held, wait, budget, rounds, passes)
        return held[-1]

    def turns(self, wait: float, budget: float, rounds: int, passes: int) -> Any:
        """The kernel's account of a step that is taken in turns, with an asking to be served between two of them."""
        with _refusing(self.kernel):
            return self.kernel.open_turns(wait, budget, rounds, passes)

    def turn(self, turns: Any) -> tuple[bool, Thought]:
        """Whether an asking is to be served before the next turn, and the thought, which then puts it out."""
        held: list = [None] * 5
        with _refusing(self.kernel):
            return self.kernel.take_turn(turns, self.asked, self.seen, held), held[-1]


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

    def serve(request: Request, left: float) -> float:
        budgeted = getattr(ask, "ask_with_budget", None) if math.isfinite(budget) else None
        answer = ask(request) if budgeted is None else budgeted(request, left)
        if not math.isfinite(answer.cost) or answer.cost < 0:
            raise ValueError(_REFUSALS["AskingCost"])
        memory.scratch.note(request.type_id, answer.value, life=1)
        return answer.cost

    return _Step(concepts, memory, thresholds, None if ask is None else serve).think(wait, budget, rounds, passes)


def thinking(concepts: Iterable[Concept], memory: WorkingMemory, thresholds: Thresholds | Adapting = Thresholds(), *,
             wait: float = 1.0, budget: float = math.inf, rounds: int = 4,
             passes: int = 1) -> Generator[Request, object, Thought]:
    """``think`` for an expert the kernel is itself running, which has no kernel to ask (§76.6).

    An asking taken is yielded to whoever runs the expert; what is sent back is noted for this step under the
    type asked for and the concepts are asked again from the first, as ``think`` does with a way to ask. After
    ``rounds`` askings a further one is not yielded and nothing is put out. The thought returned counts every
    time a concept was asked, what the concepts cost and how many askings were yielded; what serving them cost
    is the runner's to count. Each asking of the concepts has its own ``passes``.
    """
    if type(rounds) is not int or rounds < 0:
        raise ValueError("rounds must be a nonnegative integer")
    step = _Step(concepts, memory, thresholds)
    turns = step.turns(wait, budget, rounds, passes)
    while (turn := step.turn(turns))[0]:
        request = turn[1].out
        assert isinstance(request, Request)
        memory.scratch.note(request.type_id, (yield request), life=1)
    return turn[1]
