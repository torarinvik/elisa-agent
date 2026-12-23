"""Choosers and the experts asked at a step as they were in Python, to compare those of ``nca.choosing`` with (§83, §84, §87.5)."""
from __future__ import annotations

from array import array
from collections.abc import Callable, Iterable, Iterator, Mapping
from dataclasses import dataclass, replace
from typing import NamedTuple

from nca.choosing import Ordering, Plain, Records, Router
from nca.exploring.allowance import Exploring, Taken
from nca.exploring.worth import Offer
from nca.memory.working import WorkingMemory
from nca.thinking import Concept, Opinion, Thought
from reference import exploring as reference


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
        self._kernel = reference
        self._pay = self._kernel.open_pay()  # what a step that put something out was paid, of late

    def at(self, memory: WorkingMemory) -> Choice:
        """The experts to ask now, for ``nca.thinking.think``, whose budget says when to go no further."""
        return Choice(self, memory)

    def offers(self, memory: WorkingMemory) -> list[tuple[str, float]]:
        """The names of the experts offered in a situation and the chance of each, the likeliest for its cost first."""
        ranked = self._ranked(memory)
        return list(zip(ranked.names, ranked.chances))[:self.count]

    def _ranked(self, memory: WorkingMemory) -> _Offers:
        fits = self.experts if self.fits is None else self.fits(memory)
        names = [name for name in fits if name in self.experts]
        chances = self.ordering.chances(memory, names)
        costs = [self.experts[name].cost for name in names]
        order = self._kernel.ranked(array("d", chances), array("d", costs))
        return _Offers([names[place] for place in order], array("d", [chances[place] for place in order]),
                       array("d", [costs[place] for place in order]))

    def _explored(self, memory: WorkingMemory) -> tuple[_Offers, _Proposal | None]:
        """The experts offered, with any proposed promotion pending budget admission."""
        ranked = self._ranked(memory)
        names, chances, costs = ranked
        if self.exploring is None or len(names) < 2:
            return ranked.first(self.count), None
        terms, saved = array("d", bytes(40 * len(names))), array("d", bytes(8 * len(names)))
        self._kernel.out_of_turn(chances, costs, terms, saved)
        taken = self.exploring.weigh(names, terms, lambda place: Offer(names[place], usefulness=terms[5 * place]))
        if taken is None:
            return ranked.first(self.count), None
        place = names.index(taken.offer.name)
        proposal = _Proposal(self.exploring, taken, saved[place], costs[place], place > 0)
        for column in ranked:
            column.insert(0, column.pop(place))
        return ranked.first(self.count), proposal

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
            out_of_turn.exploring.paid(out_of_turn.taken, self._kernel.found_worth(
                self._pay, share, out_of_turn.saved, out_of_turn.cost, weighing.opportunities))
        if self.exploring is not None and thought.out is not None:
            self._kernel.judge_step(self._pay, paid)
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


class _Offers(NamedTuple):
    """The experts offered, in the order of asking, the chance of each and what it costs."""

    names: list[str]
    chances: array[float]
    costs: array[float]

    def first(self, count: int | None) -> _Offers:
        return _Offers(*(column[:count] for column in self))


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
        self._branches: list[_Branch] = []
        self._numbers: dict[int | str, int] = {}
        self._kernel = reference
        self._line = self._kernel.open_line()

    def __iter__(self) -> Iterator[Concept]:
        self._kernel.clear_line(self._line)
        self._branches, self._numbers = [], {}
        self.lead(self._chooser, self._memory, (), 1.0)
        while (turn := self._kernel.next_turn(self._line)[0])["branch"] >= 0:
            branch, proposal = self._branches[turn["branch"]], None
            if turn["check"]:
                proposal = branch.proposal
                if proposal is not None and not proposal.exploring.covers(proposal.taken):
                    # Another branch spent a shared allowance while this one waited.
                    self.lead(branch.chooser, branch.memory, branch.path, branch.chance, branch.credit)
                    continue
                if not self._kernel.take_turn(self._line, turn["branch"]):
                    continue
            yield _Asked(self, branch, branch.names[turn["place"]], turn["chance"], proposal)

    def lead(self, chooser: Chooser, memory: WorkingMemory, path: tuple[str, ...], chance: float,
             credit: tuple[int, ...] = ()) -> None:
        """Let the experts a chooser offers in a situation wait to be asked."""
        offers, proposal = chooser._explored(memory)
        self._branches.append(_Branch(chooser, memory, path, chance, offers.names, proposal, credit))
        # The branches keep their memories, so that no two of them have one identity.
        self._kernel.lead(self._line, chance, self._number(id(memory)), array("q", map(self._number, offers.names)),
                          offers.chances, offers.costs, proposal is not None)

    def _number(self, label: int | str) -> int:
        return self._numbers.setdefault(label, len(self._numbers))


@dataclass
class _Branch:
    """What a router led to, or the first choice: the names of the experts offered there, in the order of asking."""

    chooser: Chooser
    memory: WorkingMemory
    path: tuple[str, ...]
    chance: float
    names: list[str]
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
