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

``NativeChooser`` does the same for native experts in Elisa, a batch of observations at a time: a native
describer gives each observation its description, and the experts are asked as a ``Chooser`` with ``Keys`` and
``Records`` would give them to ``nca.thinking.think``, with no Python between one observation and the next.

Nothing here says what a situation, an expert or a description is.
"""
from __future__ import annotations

import heapq
import itertools
import math
import os
from array import array
from collections.abc import Callable, Iterable, Iterator, Mapping, MutableMapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Protocol, runtime_checkable

import numpy as np

from nca import native
from nca.abi import Message, Request
from nca.episodes import Expert, Packed, Result, Workspace
from nca.exploring.allowance import Exploring, Taken
from nca.exploring.worth import Offer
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


class Keys:
    """Keys for each expert, and chances by how nearly they point the way a description of the situation does.

    The chance of a key rises with ``sharpness`` times its cosine with the description, and an expert has the
    chances of all its keys, so that one which serves situations unlike each other may have a key for each kind. An
    expert without a key has the chance of one that points the other way.
    """

    def __init__(self, describe: Callable[[WorkingMemory], np.ndarray], *, sharpness: float = 14.0) -> None:
        if not (math.isfinite(sharpness) and sharpness > 0):
            raise ValueError("the sharpness of keys must be positive")
        self.describe, self.sharpness = describe, sharpness
        self._experts: dict[str, int] = {}
        self._keys, self._owners = np.empty((0, 0), np.float32), np.empty(0, np.intp)
        self._used = 0

    def __len__(self) -> int:
        return self._used

    def __contains__(self, name: object) -> bool:
        return name in self._experts

    def add(self, name: str, key: np.ndarray) -> None:
        """Give an expert a key, which it keeps."""
        key = _unit(key)
        if self._used and len(key) != self._keys.shape[1]:
            raise ValueError("every key must have the same width")
        if self._used == len(self._keys):
            room = max(8, 2 * self._used)
            keys, owners = np.empty((room, len(key)), np.float32), np.empty(room, np.intp)
            if self._used:
                keys[:self._used], owners[:self._used] = self._keys, self._owners
            self._keys, self._owners = keys, owners
        self._keys[self._used] = key
        self._owners[self._used] = self._experts.setdefault(name, len(self._experts))
        self._used += 1

    def chances(self, memory: WorkingMemory, names: Sequence[str]) -> Sequence[float]:
        places = np.full(len(self._experts), -1)
        without = np.zeros(len(names), bool)
        for place, name in enumerate(names):
            expert = self._experts.get(name)
            if expert is None:
                without[place] = True
            else:
                places[expert] = place
        chances = np.where(without, math.exp(-2.0 * self.sharpness), 0.0)
        if not without.all():
            at = places[self._owners[:self._used]]
            cosines = self._keys[:self._used][at >= 0] @ _unit(self.describe(memory))
            chances += np.bincount(at[at >= 0], np.exp(self.sharpness * (cosines.astype(float) - 1.0)), len(names))
        whole = chances.sum()
        return (chances / whole).tolist() if whole > 0 else chances.tolist()


def _unit(vector: np.ndarray) -> np.ndarray:
    vector = np.asarray(vector, np.float32)
    if vector.ndim != 1 or not len(vector) or not np.isfinite(vector).all():
        raise ValueError("a key or a description must be a vector of finite numbers")
    length = float(np.linalg.norm(vector))
    return vector / length if length > 0 else vector


class Records:
    """How often each expert confirmed, and how often it was then paid (§83.6)."""

    def __init__(self) -> None:
        self._confirmed: dict[str, int] = {}
        self._paid: dict[str, float] = {}

    def note(self, name: str, paid: float) -> None:
        """An expert confirmed and was paid this much, from nought to one."""
        if not 0.0 <= paid <= 1.0:
            raise ValueError("what an expert is paid must lie between nought and one")
        self._confirmed[name] = self._confirmed.get(name, 0) + 1
        self._paid[name] = self._paid.get(name, 0.0) + paid

    def belief(self, name: str) -> float:
        """How far an expert that confirms is believed: one until it has failed."""
        return (self._paid.get(name, 0.0) + 1.0) / (self._confirmed.get(name, 0) + 1.0)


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
        self._usual, self._judged = 0.0, 0  # what a step that put something out was paid, of late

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
        return self._ranked(memory)[:self.count]

    def _ranked(self, memory: WorkingMemory) -> list[tuple[str, float]]:
        fits = self.experts if self.fits is None else self.fits(memory)
        names = [name for name in fits if name in self.experts]
        chances = self.ordering.chances(memory, names)
        return sorted(zip(names, chances, strict=True),
                      key=lambda offer: _urgency(offer[1], self.experts[offer[0]].cost), reverse=True)

    def _explored(self, memory: WorkingMemory) -> tuple[list[tuple[str, float]], _Proposal | None]:
        """The experts offered, with any proposed promotion pending budget admission."""
        ranked = self._ranked(memory)
        if self.exploring is None or len(ranked) < 2:
            return ranked[:self.count], None
        offers, saved = [], []
        chance_ahead = cost_ahead = 0.0
        for name, chance in ranked:
            cost = self.experts[name].cost
            offers.append(Offer(name, usefulness=min(chance * cost_ahead - cost * chance_ahead, 0.0)))
            saved.append(cost_ahead)
            chance_ahead, cost_ahead = chance_ahead + chance, cost_ahead + cost
        taken = self.exploring.propose(offers)
        if taken is None:
            return ranked[:self.count], None
        place = next(place for place, (name, _) in enumerate(ranked) if name == taken.offer.name)
        ranked.insert(0, ranked.pop(place))
        name = ranked[0][0]
        return ranked[:self.count], _Proposal(self.exploring, taken, saved[place], self.experts[name].cost, place > 0)

    def judge(self, choice: Choice, thought: Thought, paid: float) -> tuple[str, ...] | None:
        """Take in what the step's output was paid, and say which expert it came from, if any did, after the
        routers that led to it. An expert asked out of its turn is found worth, where it is the one the output
        came from, the costs ahead that it saved by the share paid and, over the opportunities its exploring
        counts, what it was paid above what steps are usually paid; and its own cost lost otherwise."""
        if not 0.0 <= paid <= 1.0:
            raise ValueError("payment must lie between zero and one")
        for index, (_, out_of_turn) in enumerate(choice.explored):
            share = paid if thought.out is not None and index in choice._credit else 0.0
            weighing = out_of_turn.exploring.weighing
            out_of_turn.exploring.paid(out_of_turn.taken, share * out_of_turn.saved - (1.0 - share) * out_of_turn.cost
                                       + weighing.opportunities * max(share - self._usual, 0.0))
        if self.exploring is not None and thought.out is not None:
            self._judged += 1
            self._usual += (paid - self._usual) / min(self._judged, 100)
        if thought.out is None or choice.held is None:
            return None
        if choice._records is not None:
            choice._records.note(choice.held[-1], paid)
        return choice.held


@dataclass(frozen=True)
class _Proposal:
    """The first offer of a branch, pending admission by the thinking budget."""

    exploring: Exploring
    taken: Taken
    saved: float
    cost: float
    promoted: bool


def _urgency(chance: float, cost: float) -> float:
    return chance / cost if cost > 0 else math.inf


class Choice:
    """The experts to ask at one step, the likeliest for its cost first, among them those that routers lead to.

    Each time it is gone through it begins afresh. ``asked`` lists what was asked, in that order, each as the
    names of the routers that led to it and its own, and ``held`` is the last of them that gave hypotheses, which are
    the ones the step holds. ``explored`` lists the experts asked out of their turn across all traversals of this step.
    """

    def __init__(self, chooser: Chooser, memory: WorkingMemory) -> None:
        self.asked: list[tuple[str, ...]] = []
        self.held: tuple[str, ...] | None = None
        self.explored: list[tuple[tuple[str, ...], _Proposal]] = []
        self._credit: tuple[int, ...] = ()
        self._records: Records | None = None
        self._chooser, self._memory = chooser, memory
        self._waiting: list[tuple[float, int, _Branch]] = []
        self._branches: list[_Branch] = []
        self._turn = itertools.count()

    def __iter__(self) -> Iterator[Concept]:
        self._waiting, self._branches, met = [], [], set[tuple[int, str]]()
        self.lead(self._chooser, self._memory, (), 1.0)
        while self._waiting:
            *_, branch = heapq.heappop(self._waiting)
            proposal = branch.proposal
            if proposal is not None and not proposal.exploring.covers(proposal.taken):
                # Another branch spent a shared allowance while this one waited.
                self.lead(branch.chooser, branch.memory, branch.path, branch.chance, branch.credit)
                continue
            name, chance = branch.offers.pop()
            branch.proposal = None
            self._wait(branch)
            if (id(branch.memory), name) not in met:
                met.add((id(branch.memory), name))
                yield _Asked(self, branch, name, branch.chance * chance, proposal)

    def lead(self, chooser: Chooser, memory: WorkingMemory, path: tuple[str, ...], chance: float,
             credit: tuple[int, ...] = ()) -> None:
        """Let the experts a chooser offers in a situation wait to be asked."""
        offers, proposal = chooser._explored(memory)
        self._branches.append(branch := _Branch(chooser, memory, path, chance, offers[::-1], proposal, credit))
        self._wait(branch)

    def _wait(self, branch: _Branch) -> None:
        if branch.offers:
            name, chance = branch.offers[-1]
            urgency = _urgency(branch.chance * chance, branch.chooser.experts[name].cost)
            heapq.heappush(self._waiting, (-urgency, next(self._turn), branch))


@dataclass
class _Branch:
    """What a router led to, or the first choice: the experts still to be asked there, the next of them last."""

    chooser: Chooser
    memory: WorkingMemory
    path: tuple[str, ...]
    chance: float
    offers: list[tuple[str, float]]
    proposal: _Proposal | None
    credit: tuple[int, ...]


class _Asked:
    """An expert of a choice, which notes that it was asked, follows where it leads if it is a router, and holds its
    chances to its record if not."""

    def __init__(self, choice: Choice, branch: _Branch, name: str, chance: float,
                 proposal: _Proposal | None) -> None:
        self._proposal = proposal
        self._choice, self._branch, self._path, self._chance = choice, branch, (*branch.path, name), chance
        self._expert = branch.chooser.experts[name]
        self.cost = self._expert.cost

    def think(self, memory: WorkingMemory) -> Opinion:
        choice, branch, records = self._choice, self._branch, self._branch.chooser.records
        credit = branch.credit
        if self._proposal is not None:
            self._proposal.exploring.commit(self._proposal.taken)
            if self._proposal.promoted:
                credit = (*credit, len(choice.explored))
                choice.explored.append((self._path, self._proposal))
        choice.asked.append(self._path)
        if isinstance(self._expert, Router):
            routed = self._expert.route(branch.memory)
            if routed is not None:
                choice.lead(routed.chooser, routed.memory, self._path, self._chance, credit)
            return Opinion()
        opinion = self._expert.think(branch.memory)
        if opinion.chances is None:
            return opinion
        choice.held, choice._credit, choice._records = self._path, credit, records
        belief = 1.0 if records is None else records.belief(self._path[-1])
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


class NativeChooser:
    """Ask native experts in Elisa, the likeliest for its cost first, a batch of observations at a time.

    ``describer`` is a native library whose ``nca_step_v1`` writes the description of a situation as ``width``
    little-endian doubles. Experts belong to numbered groups; each observation starts in group 0. Of a group's
    experts that fit the situation, by its type and, for one that answers, the type asked for, at most ``offered``
    are offered in the order their keys give for their cost (§83.1). A router leads to the experts of another group
    in the situation it writes, of its output type, and they wait among the others at its own chance (§84.2). The
    experts are asked until one confirms with a belief times its confidence of at least ``confidence``, none waits,
    or the next would pass the batch's ``budget`` or the observation's ``step_budget``. An observation's accepted
    output is paid its feedback, unless that is -1, and the expert's record is published once the whole batch has
    succeeded (§83.6). Experts and keys may be added between batches (§86.4).
    """

    def __init__(self, describer: Path, *, width: int, sharpness: float = 14.0) -> None:
        if type(width) is not int or width <= 0:
            raise ValueError("a description needs a positive width")
        if not (math.isfinite(sharpness) and sharpness > 0):
            raise ValueError("the sharpness of keys must be positive")
        module = native.load("episodes")
        if module is None or not hasattr(module, "run_routed"):
            raise RuntimeError("native choosing requires a compiled episodes extension with run_routed")
        self._run = module.run_routed
        self._describer = _library_path(describer) + b"\0"
        self.width, self.sharpness = width, sharpness
        self._types: dict[str, int] = {}
        self._paths = bytearray()
        self._columns = array("q")
        self._keys, self._owners = array("d"), array("q")
        self._confirmed, self._paid = array("q"), array("d")
        self._missing = array("d")

    def __len__(self) -> int:
        return len(self._confirmed)

    def install(self, expert: Expert, key: Sequence[float] | None = None, *, group: int = 0,
                leads_to: int | None = None) -> int:
        """Add an expert to a group, with a key if one is given, and return its index. A router names the group it
        leads to, and its output type is that of the situations it writes."""
        if type(expert.cost) is not int or expert.cost <= 0:
            raise ValueError("a native expert's cost must be a positive integer")
        if type(group) is not int or group < 0 or (leads_to is not None and (type(leads_to) is not int or leads_to < 0)):
            raise ValueError("groups are numbered from nought")
        self._paths += _library_path(expert.library) + b"\0"
        self._columns.extend((len(self._paths), self._type(expert.input_type), self._type(expert.output_type),
                              expert.cost, group, -1 if leads_to is None else leads_to))
        self._confirmed.append(0)
        self._paid.append(0.0)
        if key is not None:
            self.add_key(len(self) - 1, key)
        return len(self) - 1

    def add_key(self, index: int, key: Sequence[float]) -> None:
        """Give an expert one more key; an expert serving unlike situations may have one for each kind."""
        if not 0 <= index < len(self):
            raise IndexError("no expert has this index")
        values = array("d", key)
        if len(values) != self.width or not all(math.isfinite(value) for value in values):
            raise ValueError("a key must have the description's width and finite values")
        self._keys.extend(values)
        self._owners.append(index)

    def evidence(self, index: int) -> tuple[int, float]:
        """How often an expert's output was paid for, and the sum of what it was paid."""
        return self._confirmed[index], self._paid[index]

    def belief(self, index: int) -> float:
        """How far an expert that confirms is believed: one until it has failed."""
        return (self._paid[index] + 1.0) / (self._confirmed[index] + 1.0)

    def run(self, observations: Packed, *, input_type: str, output_type: str, budget: int, confidence: float,
            workspace: Workspace, feedback: Sequence[float] | None = None, step_budget: int | None = None,
            offered: int | None = None, situation_capacity: int | None = None) -> Result:
        """Choose and ask experts for each observation; the workspace's capacity bounds each output, and
        ``situation_capacity``, by default the same, each situation a router writes."""
        count = len(observations.ends)
        capacity = len(workspace._storage) // max(len(workspace._lengths), 1)
        if len(workspace._lengths) != count or capacity <= 0:
            raise ValueError("workspace does not fit this batch")
        if feedback is None:
            if len(self._missing) != count:
                self._missing = array("d", [-1.0]) * count
            feedback = self._missing
        routing = dict(input_type=self._types.get(input_type, -1), output_type=self._types.get(output_type, -1),
                       budget=budget, step_budget=-1 if step_budget is None else step_budget,
                       confidence=confidence, capacity=capacity,
                       situation_capacity=capacity if situation_capacity is None else situation_capacity,
                       sharpness=self.sharpness, width=self.width, offered=-1 if offered is None else offered)
        outcome = self._run(self._paths, self._columns, self._describer, self._keys, self._owners,
                            self._confirmed, self._paid, routing, observations.data, observations.ends, feedback,
                            workspace._storage, workspace._lengths, workspace._choices)
        return Result(**outcome, choices=workspace._choices, lengths=workspace._lengths, capacity=capacity,
                      storage=workspace._storage)

    def _type(self, name: str) -> int:
        if not name:
            raise ValueError("a native expert needs input and output types")
        return self._types.setdefault(name, len(self._types))


def _library_path(library: Path) -> bytes:
    path = os.fsencode(Path(library).resolve())
    if b"\0" in path:
        raise ValueError("native library paths must not contain NUL")
    return path
