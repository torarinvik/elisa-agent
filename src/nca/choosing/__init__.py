"""Which experts to ask, and in what order (§83, §84).

A host gives the thinking loop its concepts in an order of its own making. A ``Chooser`` makes that order from
the situation instead: of the experts that fit, those likeliest to be the one wanted come first for what they
cost, and the rest follow, so that a rejection widens the search by itself (§83.1). The order bears on what
asking costs and not on whether an expert that would confirm is found (§83.3).

``Keys`` reads the chances off keys, which each expert is given when it is installed, and a description of the
situation, which is the host's: any function of the working memory. ``Plain`` is the order the experts came in,
the one to compare any other with.

An expert may be a ``Router``. Asked, it gives no opinion but further experts and the situation they are to look
at, which it may have changed by doing part of the work. These wait among the others at no more than the router's
own chance, so a wrong branch is left as soon as anything else is likelier (§84.2). ``Chain`` makes one expert of
the routers that led to another, so that what took a search is asked at once the next time (§84.3).

``Records`` keeps how often an expert that confirmed was then paid, and an expert's chances are held to that, so
that one which confirms whatever it is asked is soon passed over (§83.6). ``fitting`` is the experts of a
kernel that a situation's types allow. Given an ``nca.exploring.Exploring``, a chooser at times asks one expert
first out of its turn, within the allowance, so that an expert the order passes over can still be found (§87.5).

``NativeChooser`` (``nca.choosing.native``) does the same for native experts in Elisa, a batch of observations
at a time: a native describer gives each situation its description, and the experts are asked as choosers with
``Keys``, ``Records``, routers and explorings would give them to ``nca.thinking.think``, with no Python between one
observation and the next.

Nothing here says what a situation, an expert or a description is.
"""
from __future__ import annotations

import math
from array import array
from collections.abc import Callable, Iterable, Iterator, Mapping, MutableMapping, Sequence
from dataclasses import dataclass, replace
from typing import Final, Protocol, runtime_checkable

import numpy as np

from nca.abi import Message, Request
from nca.choosing.native import NativeChooser as NativeChooser
from nca.exploring.allowance import Exploring, Taken
from nca.exploring.worth import Offer, kernel
from nca.held import Held
from nca.memory.working import WorkingMemory
from nca.planner.requests import RequestTemplates
from nca.thinking import Concept, Opinion, Thought


class Ordering(Protocol):
    """Whatever says how likely each expert is to be the one wanted."""

    def chances(self, memory: WorkingMemory, names: Sequence[str]) -> Sequence[float]:
        """A chance for each name, none below nought and at most one together. The names come in the order they
        were installed, which is the order of experts that are equally likely."""
        ...


class Plain:
    """The order the experts came in: a half, a sixth, a twelfth and so on."""

    def chances(self, memory: WorkingMemory, names: Sequence[str]) -> Sequence[float]:
        return [1.0 / ((place + 1) * (place + 2)) for place in range(len(names))]


class Keys(Held, settled=("sharpness",)):
    """Keys for each expert, and chances by how nearly they point the way a description of the situation does.

    The chance of a key rises with ``sharpness`` times its cosine with the description, and an expert has the
    chances of all its keys, so that one which serves situations unlike each other may have a key for each kind. An
    expert without a key has the chance of one that points the other way.
    """

    def __init__(self, describe: Callable[[WorkingMemory], np.ndarray], *, sharpness: float = 14.0) -> None:
        if not (math.isfinite(sharpness) and sharpness > 0):
            raise ValueError("the sharpness of keys must be positive")
        self.describe = describe
        self.sharpness: Final = sharpness
        self._experts: dict[str, int] = {}
        self._kernel = kernel()
        self._keys = self._kernel.open_keys(sharpness)

    def __len__(self) -> int:
        return self._kernel.key_count(self._keys)

    def __contains__(self, name: object) -> bool:
        return name in self._experts

    def add(self, name: str, key: np.ndarray) -> None:
        """Give an expert a key, which it keeps."""
        number = self._experts.get(name, len(self._experts))
        try:
            self._kernel.add_key(self._keys, number, _vector(key))
        except self._kernel.ChoosingError:
            raise ValueError("every key must have the same width") from None
        self._experts[name] = number

    def chances(self, memory: WorkingMemory, names: Sequence[str]) -> Sequence[float]:
        numbers = array("q", [self._experts.get(name, -1) for name in names])
        if max(numbers, default=-1) < 0:
            return [1.0 / len(names)] * len(names) if names else []
        try:
            return self._kernel.chances(self._keys, numbers, _vector(self.describe(memory)))
        except self._kernel.ChoosingError:
            raise ValueError("a description must be as wide as the keys") from None


def _vector(values: np.ndarray) -> np.ndarray:
    vector = np.ascontiguousarray(values, np.float64)
    if np.ndim(values) != 1 or not len(vector) or not np.isfinite(vector).all():
        raise ValueError("a key or a description must be a vector of finite numbers")
    return vector


class Records:
    """How often each expert confirmed, and how often it was then paid (§83.6)."""

    def __init__(self) -> None:
        self._numbers: dict[str, int] = {}
        self._kernel = kernel()
        self._pay = self._kernel.open_pay()

    def note(self, name: str, paid: float) -> None:
        """An expert confirmed and was paid this much, from nought to one."""
        if not 0.0 <= paid <= 1.0:
            raise ValueError("what an expert is paid must lie between nought and one")
        self._kernel.note_paid(self._pay, self._numbers.setdefault(name, len(self._numbers)), paid)

    def belief(self, name: str) -> float:
        """How far an expert that confirms is believed: one until it has failed."""
        return self._kernel.belief(self._pay, self._numbers.get(name, -1))


@runtime_checkable
class Router(Protocol):
    """An expert that, asked, leads to others."""

    cost: float

    def route(self, memory: WorkingMemory) -> Routed | None:
        """The experts it leads to here and the situation they are to look at, or ``None`` where it leads nowhere."""
        ...


@dataclass(frozen=True)
class Routed:
    """Where a router leads: what chooses among the experts there, and the situation as they are to find it.

    The situation may be the one the router was given or another, which shares its scratchpad if anything asked
    there is to see what the kernel answers within the step.
    """

    chooser: Chooser
    memory: WorkingMemory


class Chooser:
    """Gives the thinking loop, at each step, the experts to ask in the order to ask them.

    ``experts`` may be added to at any time, and an expert has the same name wherever it is found. ``fits``
    names those the situation allows to be asked, all of them when ``None``. ``count`` is the most that are offered
    at a step, all of them when ``None``. With ``exploring``, one expert may be asked first out of its turn at a
    step, its gap paid from the allowance (§87.5); the signals are given an expert's name.
    """

    def __init__(self, experts: Mapping[str, Concept | Router], ordering: Ordering | None = None, *,
                 fits: Callable[[WorkingMemory], Iterable[str]] | None = None, count: int | None = None,
                 records: Records | None = None, exploring: Exploring | None = None) -> None:
        if count is not None and (type(count) is not int or count < 1):
            raise ValueError("the number of experts offered must be positive or None")
        self.experts, self.ordering = experts, Plain() if ordering is None else ordering
        self.fits, self.count, self.records, self.exploring = fits, count, records, exploring
        self._kernel = kernel()
        self._pay = self._kernel.open_pay()  # what a step that put something out was paid, of late

    def install(self, name: str, expert: Concept | Router, key: np.ndarray | None = None) -> None:
        """Give a new expert its place among these (§86.4): it is offered from now on and, where the ordering
        takes keys and one is given, asked first in situations like its key."""
        if name in self.experts:
            raise ValueError(f"an expert named {name!r} is already here")
        if not isinstance(self.experts, MutableMapping):
            raise TypeError("these experts cannot be added to")
        if key is not None and isinstance(self.ordering, Keys):
            self.ordering.add(name, key)
        self.experts[name] = expert

    def at(self, memory: WorkingMemory) -> Choice:
        """The experts to ask now, for ``nca.thinking.think``, whose budget says when to go no further."""
        return Choice(self, memory)

    def offers(self, memory: WorkingMemory) -> list[tuple[str, float]]:
        """The names of the experts offered in a situation and the chance of each, the likeliest for its cost first."""
        names, chances, costs = self._experts_for(memory)
        order = self._kernel.ranked(array("d", chances), array("d", costs))[:self.count]
        return [(names[place], chances[place]) for place in order]

    def _experts_for(self, memory: WorkingMemory) -> tuple[tuple[str, ...], tuple[float, ...], tuple[float, ...]]:
        """The experts that a situation allows as they come, the chance of each and what it costs. The kernel asks this."""
        fits = self.experts if self.fits is None else self.fits(memory)
        names = tuple(filter(self.experts.__contains__, fits))
        return names, tuple(self.ordering.chances(memory, list(names))), tuple([self.experts[name].cost for name in names])

    def _weighed(self, names: list[str], worths: list[float]) -> tuple[tuple[Exploring, Taken], int] | None:
        """Which expert to ask first by its worth so, if any. The kernel asks this."""
        if self.exploring is None:
            return None
        terms = array("d", bytes(40 * len(names)))  # usefulness, knowledge, cost, risk and harm of each
        terms[::5] = array("d", worths)
        taken = self.exploring.weigh(names, terms, lambda place: Offer(names[place], usefulness=worths[place]))
        return None if taken is None else ((self.exploring, taken), names.index(taken.offer.name))

    def judge(self, choice: Choice, thought: Thought, paid: float) -> tuple[str, ...] | None:
        """Take in what the step's output was paid, and say which expert it came from, if any did, after the
        routers that led to it. An expert asked out of its turn is found worth, where it is the one the output
        came from, the costs ahead that it saved by the share paid and, over the opportunities its exploring
        counts, what it was paid above what steps are usually paid; and its own cost lost otherwise."""
        if not 0.0 <= paid <= 1.0:
            raise ValueError("payment must lie between zero and one")
        self._kernel.judge_choice(choice._step, choice._host, self._pay, paid, thought.out is not None)
        if self.exploring is not None and thought.out is not None:
            self._kernel.judge_step(self._pay, paid)
        if thought.out is None or choice.held is None:
            return None
        if choice._records is not None:
            choice._records.note(choice.held[-1], paid)
        return choice.held


class Choice:
    """The experts to ask at one step, the likeliest for its cost first, among them those that routers lead to.

    Each time it is gone through it begins afresh. ``asked`` lists what was asked, in that order, each as the
    names of the routers that led to it and its own, and ``held`` is the last of them that gave hypotheses, which are
    the ones the step holds. ``explored`` has those asked out of their turn across all traversals of this step.
    """

    def __init__(self, chooser: Chooser, memory: WorkingMemory) -> None:
        self.asked: list[tuple[str, ...]] = []
        self.held: tuple[str, ...] | None = None
        self._records: Records | None = None
        self._chooser, self._memory = chooser, memory
        self._names: list[str] = []
        self._situations: list[WorkingMemory] = []
        self._choosers: list[Chooser] = []
        # In the order in which the kernel reads them (`ChoiceHeld`).
        self._host = self._names, {}, self._situations, {}, self._choosers, self.asked, []
        self._kernel = kernel()
        self._step = self._kernel.open_step()

    @property
    def explored(self) -> list[tuple[str, ...]]:
        """The askings that were tried though another seemed better. A copy: adding to it changes nothing here."""
        return list(map(self.asked.__getitem__, self._kernel.promoted_askings(self._step)))

    def __iter__(self) -> Iterator[Concept]:
        self._kernel.restart_step(self._step)
        self._lead(self._chooser, self._memory, -1)
        while (turn := self._kernel.next_turn(self._step, self._host, self._chooser._pay, told := [])) >= 0:
            yield _Asked(self, turn, *told)

    def _lead(self, chooser: Chooser, memory: WorkingMemory, router: int) -> None:
        """Let the experts a chooser offers in a situation wait to be asked, to whom a router led when it was asked."""
        self._kernel.lead(self._step, self._host, self._chooser._pay, chooser, memory,
                          -1 if chooser.count is None else chooser.count, router)


class _Asked:
    """An expert of a choice, which notes that it was asked, follows where it leads if it is a router, and holds its
    chances to its record if not."""

    def __init__(self, choice: Choice, turn: int, chooser: Chooser, memory: WorkingMemory, name: str) -> None:
        self._choice, self._turn = choice, turn
        self._chooser, self._memory, self._name = chooser, memory, name
        self._expert = chooser.experts[name]
        self.cost = self._expert.cost

    def think(self, memory: WorkingMemory) -> Opinion:
        choice, records = self._choice, self._chooser.records
        asking = choice._kernel.ask(choice._step, choice._host, choice._chooser._pay, self._turn)
        if isinstance(self._expert, Router):
            routed = self._expert.route(self._memory)
            if routed is not None:
                choice._lead(routed.chooser, routed.memory, asking)
            return Opinion()
        opinion = self._expert.think(self._memory)
        if opinion.chances is None:
            return opinion
        choice._kernel.hold(choice._step, asking)
        choice.held, choice._records = choice.asked[asking], records
        belief = 1.0 if records is None else records.belief(self._name)
        return opinion if belief == 1.0 else replace(opinion, chances=[belief * chance for chance in opinion.chances])


class Chain:
    """One expert made of the routers that lead to another (§84.3): asked, it goes where they lead and asks that one.

    ``path`` is as ``Chooser.judge`` gives it, and ``cost`` what asking all of them costs.
    """

    def __init__(self, experts: Mapping[str, Concept | Router], path: Sequence[str], cost: float) -> None:
        if not path:
            raise ValueError("a chain leads to an expert")
        self.experts, self.path, self.cost = experts, tuple(path), cost

    def think(self, memory: WorkingMemory) -> Opinion:
        experts = self.experts
        *routers, last = self.path
        for name in routers:
            router = experts[name]
            routed = router.route(memory) if isinstance(router, Router) else None
            if routed is None:
                return Opinion()
            experts, memory = routed.chooser.experts, routed.memory
        expert = experts[last]
        return Opinion() if isinstance(expert, Router) else expert.think(memory)


def fitting(templates: RequestTemplates, messages: Sequence[Message], *,
            work: int | None = None) -> dict[str, Request]:
    """The installed experts whose contracts the messages meet, each with the first request that asks it."""
    found: dict[str, Request] = {}
    for candidate in templates.candidates(messages, work=work):
        for module in candidate.providers:
            ref = module.manifest.ref
            if ref not in found:
                found[ref] = replace(candidate.request, provider=ref)
    return found
