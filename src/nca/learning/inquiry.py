"""A learner that chooses what to look at: its view grows by the probes its judgements call for (THEORY §54).

A situation can be read through any of a pool of probes, each returning one
value. The learner looks only through its view, a list of probes that starts
empty, and learns over the view's readings as ``Relevance`` does (§53). A
judged situation is studied whole: every probe is read once and kept, so a
probe taken up later can be read on the judgements already made.

A set of probes explains the judgements of an action at the cost of the
judgements it gets wrong, one for each judgement outside the majority of its
class, plus ``price`` for each class it uses. Each action is explained by its
own set, and the view's cost is the sum over the actions of the cheapest
(§53.8). A set the target depends on gets none wrong
(``NCA.sufficient_set_consistent``), so judgements no set of the view explains
show that the view lacks a probe (``NCA.disagreeing_probe_outside_view``). The
learner then takes up the probe with which the view would explain them most
cheaply, each action using it or not with at most ``largest - 1`` probes of
the view, as long as that is cheaper than the view explains them. The price of a class keeps a probe from being
bought for splitting classes alone.

With ``sheds`` the view also gives probes up: whenever the actions are joined
anew, it keeps only the probes of each action's cheapest set (§54.9). The cost
of the view is unchanged by that. The view is then a few probes, at the price
of more judgements: the sets a larger view holds besides the cheapest also
carry judgements.

With ``turns`` the learner may find that one action is another turned (§54.8).
A turn puts a probe in each probe's place. An action joins an earlier action
under a turn when the two, read through that turn, are explained more cheaply
together by one probe than apart; they then share their judgements, each read
through its own turn, and a judgement of one teaches the other.

With ``alike`` the learner may also find that a situation and the same
situation turned are judged alike (§54.10). A turn is taken for such a likeness
unless the judgements and their turned copies cost more together than twice
apart, by one probe, beyond what chance allows. A situation is then judged and
decided in one of its alike images, the one that reads first: by one probe,
the pivot, read in every image, and then through the view. A judgement of one
image is so a judgement of all. The pivot is the probe that leaves the
judgements cheapest to explain; with a ``shortlist`` it is sought among the
probes that alone explain them best. Likenesses and pivots are kept for each
action, or each group of actions joined by turns, in that group's frame. A
join is then held as a likeness is: an action joins the group and turn that
explain it most cheaply unless the judgements refute that beyond chance.

With ``steady`` joins are held that way without likenesses being sought, and a
join once made is kept until another group or turn explains the action more
cheaply beyond what chance allows (§54.8). Joins that change with every few
judgements cost a view learned afresh each time.

With ``shortlist`` the search is cut short for large pools: every probe is first
joined to at most one probe of the view, and only the ``shortlist`` cheapest are
then compared in full. A probe that explains the judgements only together with
two probes of the view can then be missed.

With ``coarsest``, among the probes that lower the cost alike the one that
has read the fewest values over the judgements kept is taken up (§54.15): it
will need the fewest classes later.

With ``odds`` the sets over the view vote by their records and not by their
contradictions alone (§53.9).

The probes and their meanings are the caller's; the learner only finds which
of them to look through.
"""

from collections.abc import Callable, Hashable, Iterable, Sequence
from operator import attrgetter, is_
from pathlib import Path
from random import Random
from typing import Any, NamedTuple

import numpy as np

from nca import native

from .indexed_inquiry import (
    IndexedInquiryReplay,
    IndexedInquiryRound,
    IndexedInquiryScheduleError,
    IndexedInquirySession,
    InquiryActionCatalog,
    PreparedInquiryActions,
    replay_indexed_inquiry,
)
from .relevance import _ActionCodes, _check_readings

__all__ = ["Case", "IndexedInquiryReplay", "IndexedInquiryRound", "IndexedInquiryScheduleError", "IndexedInquirySession",
           "Inquiry", "InquiryActionCatalog", "PreparedInquiryActions", "SelfCodes", "World", "WorldRun",
           "replay_indexed_inquiry"]

Case = tuple[tuple[Hashable, ...], Hashable, bool]


class SelfCodes(dict):
    """Codes for readings that are already non-negative integers: each reading is its own code."""

    def setdefault(self, reading: Hashable, default: int | None = None) -> int:
        if type(reading) is not int or reading < 0:
            raise ValueError(f"a coded learner reads non-negative integers, not {reading!r}")
        return reading

    def get(self, reading: Hashable, default: Any = None) -> Any:
        return reading if type(reading) is int and reading >= 0 else default


class _Rule(NamedTuple):
    """How a learner looks and judges, fixed when it is made."""

    largest: int
    keep: float
    price: float
    limit: int | None
    shortlist: int | None
    odds: bool
    pairs: bool
    coarsest: bool
    sheds: bool
    alike: bool
    steady: bool


def _turns(probes: int, turns: Iterable[Sequence[int]]) -> tuple[tuple[int, ...], ...]:
    """The turns, the identity first and once."""
    still = tuple(range(probes))
    placed = (still, *(tuple(turn) for turn in turns if tuple(turn) != still))
    if any(sorted(turn) != list(still) for turn in placed):
        raise ValueError("a turn puts each probe in one place")
    return placed


class Inquiry:
    """Judged actions over a view that grows by the probes the judgements call for.

    The learner is native (``Inquiries``). Python holds the caller's names for its codes: each reading and action as
    it was first seen.
    """

    largest, keep, price = (property(attrgetter(f"_rule.{name}")) for name in ("largest", "keep", "price"))
    limit, shortlist, odds = (property(attrgetter(f"_rule.{name}")) for name in ("limit", "shortlist", "odds"))
    pairs, coarsest, sheds = (property(attrgetter(f"_rule.{name}")) for name in ("pairs", "coarsest", "sheds"))
    alike, steady = (property(attrgetter(f"_rule.{name}")) for name in ("alike", "steady"))

    def __init__(self, probes: Sequence[Hashable], read: Callable[[Any, Hashable], Hashable], *, largest: int,
                 keep: float = 0.0, price: float = 1.0, limit: int | None = None,
                 shortlist: int | None = None, turns: Sequence[Sequence[int]] = (), sheds: bool = False,
                 alike: bool = False, steady: bool = False, pairs: bool = False,
                 coarsest: bool = False, odds: bool = False, coded: bool = False) -> None:
        """``read`` gives a probe's value in a situation; the view holds at most ``limit`` probes.

        With ``pairs``, where no probe alone lowers the cost two are taken up together if they do: what is bad
        only where two readings meet shows in neither alone. It costs a pass over the judgements for each probe.

        With ``coded``, every reading is a non-negative integer, used as its own code: rows of readings may then be
        judged as arrays (``judge_rows``) with nothing to translate.
        """
        if len(set(probes)) != len(probes):
            raise ValueError("the probes are distinct")
        if not price >= 0 or (limit is not None and limit < 0):
            raise ValueError("the price of a class and the limit of the view are non-negative")
        if shortlist is not None and shortlist < 1:
            raise ValueError("a shortlist holds at least one probe")
        if type(largest) is not int or largest < 0:
            raise ValueError("counts of components are non-negative integers")
        if not 0 <= keep < 1:
            raise ValueError("a contradicted set keeps a share below one")
        self.probes, self.read, self.turns = tuple(probes), read, _turns(len(probes), turns)
        self._rule = _Rule(largest, keep, price, limit, shortlist, odds, pairs, coarsest, sheds, alike, steady)
        self.looked = 0
        self._names: dict[Hashable, int] = SelfCodes() if coded else {}
        self._numbers = _ActionCodes()
        self._begin()

    def _begin(self) -> None:
        """A learner without judgements."""
        kernel = native.required("inquiry")
        largest, keep, price, limit, shortlist, *ways = self._rule
        try:
            learner = kernel.create(len(self.probes), -1, largest, float(keep), float(price),
                                    -1 if limit is None else limit, -1 if shortlist is None else shortlist,
                                    *map(bool, ways), [place for turn in self.turns for place in turn], (), 0)
        except kernel.EpisodeError as error:
            raise ValueError("a learner cannot look and judge by this rule") from error
        self._take(kernel, learner)

    def _take(self, kernel: Any, learner: Any) -> None:
        self._kernel, self._learner = kernel, learner
        self._catalog: tuple[InquiryActionCatalog, np.ndarray] | None = None
        self._candidates: tuple[tuple[Sequence[int], ...], np.ndarray, np.ndarray] | None = None
        self._ask_anew()

    def _ask_anew(self) -> None:
        """What is looked at may have changed."""
        self._view: list[int] | None = None
        self._looks: dict[Hashable, tuple[tuple[Hashable, ...], bool]] = {}

    def __getstate__(self) -> dict[str, Any]:
        """What is saved: the learner as bytes, and the caller's names for its codes."""
        return {"probes": self.probes, "read": self.read, "turns": self.turns, "rule": tuple(self._rule),
                "looked": self.looked, "names": self._names, "numbers": dict(self._numbers),
                "learner": bytes(self._kernel.saved(self._learner))}

    def __setstate__(self, state: dict[str, Any]) -> None:
        if "learner" not in state:
            self._resume(state)
            return
        self.probes, self.read, self.turns = state["probes"], state["read"], state["turns"]
        self._rule, self.looked = _Rule(*state["rule"]), state["looked"]
        self._names, self._numbers = state["names"], _ActionCodes(state["numbers"])
        kernel = native.required("inquiry")
        try:
            self._take(kernel, kernel.resumed(state["learner"]))
        except kernel.SavedLearnerError as error:
            raise ValueError("the saved learner is damaged") from error

    def _resume(self, state: dict[str, Any]) -> None:
        """Take up a learner saved before its state was native, from its judgements, its view and its joins."""
        self.probes, self.read = tuple(state["probes"]), state["read"]
        self.turns = _turns(len(self.probes), state.get("turns", ()))
        absent: dict[str, Any] = dict.fromkeys(_Rule._fields[5:], False) | {"shortlist": None}
        self._rule = _Rule(*map((absent | state).__getitem__, _Rule._fields))
        self.looked, self._names, self._numbers = state["looked"], state["_names"], _ActionCodes()
        self._begin()
        actions = [self._numbers[action] for _, action, _ in state["cases"]]
        frames, same, pivots = (state.get(name, {}) for name in ("frames", "same", "pivot"))
        joined = [frames.get(action, (action, 0)) for action in self._numbers]
        self._kernel.restore(
            self._learner, [code for codes in state["_codes"] for code in codes], actions,
            bytes(bool(good) for _, _, good in state["cases"]), list(state["view"]),
            [value for group, turn in joined for value in (self._numbers[group], turn)],
            bytes(turn in same.get(action, ()) for action in self._numbers for turn in range(len(self.turns))),
            [pivots.get(action, -1) for action in self._numbers])

    @property
    def judgements(self) -> int:
        return self._kernel.judgements(self._learner)

    @property
    def studied(self) -> int:
        """How many readings the judgements took: every probe in each."""
        return self.judgements * len(self.probes)

    @property
    def cases(self) -> list[Case]:
        """The judgements in order, as a list of its own: readings, action and verdict."""
        judged = self._kernel.judged(self._learner, 0)
        width, actions, names = len(self.probes), list(self._numbers), list(self._names)
        codes = judged["codes"]
        readings = codes if isinstance(self._names, SelfCodes) else [names[code] for code in codes]
        return [(tuple(readings[row * width:(row + 1) * width]), actions[action], bool(good))
                for row, (action, good) in enumerate(zip(judged["actions"], judged["good"], strict=True))]

    @property
    def view(self) -> list[int]:
        """The numbers of the probes looked at, in the order they were taken up."""
        if self._view is None:
            self._view = self._kernel.looking(self._learner)
        return list(self._view)

    @property
    def looking_at(self) -> tuple[Hashable, ...]:
        """The probes of the view, in the order they were taken up."""
        return tuple(self.probes[index] for index in self.view)

    @property
    def frames(self) -> dict[Hashable, tuple[Hashable, int]]:
        """For each action judged, the one whose judgements it shares and the turn it is read through. Empty without
        turns."""
        if len(self.turns) == 1:
            return {}
        labels, joins = list(self._numbers), self._kernel.joins(self._learner)
        judged = [labels[name] for name in joins["names"]]
        return {action: (judged[joins["frames"][2 * place]], joins["frames"][2 * place + 1])
                for place, action in enumerate(judged)}

    @property
    def same(self) -> dict[Hashable, tuple[int, ...]]:
        """For each shared action that has any, the turns that leave its judgements as they are."""
        labels, joins, turns = list(self._numbers), self._kernel.joins(self._learner), len(self.turns)
        found = {labels[name]: tuple(turn for turn in range(turns) if joins["same"][place * turns + turn])
                 for place, name in enumerate(joins["names"])}
        return {action: alike for action, alike in found.items() if alike}

    @property
    def pivot(self) -> dict[Hashable, int]:
        """The probe that tells the alike images of a shared action's situations apart."""
        labels, joins = list(self._numbers), self._kernel.joins(self._learner)
        return {labels[name]: pivot for name, pivot in zip(joins["names"], joins["pivots"], strict=True) if pivot >= 0}

    def frame(self, action: Hashable) -> tuple[Hashable, int]:
        """The action whose judgements ``action`` shares, and the turn it is read through."""
        return self.frames.get(action, (action, 0))

    def looking_for(self, action: Hashable) -> tuple[Hashable, ...]:
        """The probes read for ``action``: the view through the action's turn."""
        turn = self.turns[self.frame(action)[1]]
        return tuple(self.probes[turn[index]] for index in self.view)

    def _looking(self, action: Hashable) -> tuple[tuple[Hashable, ...], bool]:
        """The probes to read for ``action``, and whether the situation has alike images to tell apart."""
        looked = self._looks.get(action)
        if looked is None:
            looks = self._kernel.looks(self._learner, self._numbers.get(action, -1))
            looked = self._looks[action] = tuple(self.probes[index] for index in looks["probes"]), looks["images"] > 1
        return looked

    def _read(self, situation: Any, probes: Sequence[Hashable]) -> list[Hashable]:
        self.looked += len(probes)
        return [self.read(situation, probe) for probe in probes]

    def _coded(self, readings: Iterable[Hashable]) -> list[int]:
        names = self._names
        return [names.setdefault(reading, len(names)) for reading in readings]

    def observe(self, situation: Any, action: Hashable = None) -> tuple[Hashable, ...]:
        """The situation as the view shows it for ``action``."""
        probes, several = self._looking(action)
        readings = self._read(situation, probes)
        if not several:
            return tuple(readings)
        seen = dict(zip(probes, readings, strict=True))
        first = self._kernel.first_look(self._learner, self._numbers.get(action, -1), self._coded(readings))
        return tuple(seen[self.probes[index]] for index in first)

    def votes(self, situation: Any, action: Hashable) -> tuple[float, float]:
        """The weight judging ``action`` in ``situation`` good, and the weight judging it bad."""
        codes = self._coded(self._read(situation, self._looking(action)[0]))
        good, bad = self._kernel.votes(self._learner, self._numbers.get(action, -1), codes)
        return good, bad

    def choose(self, pairs: Sequence[tuple[Any, Hashable]], guesses: Random) -> int:
        """The index of a pair believed good, or failing any a guess that avoids bad majorities."""
        if not pairs:
            raise ValueError("there is nothing to choose from")
        looks = [self._looking(action) for _, action in pairs]
        readings = [self._read(situation, probes) for (situation, _), (probes, _) in zip(pairs, looks, strict=True)]
        # New readings are numbered first where they tell images apart.
        for (_, several), row in zip(looks, readings, strict=True):
            if several:
                self._coded(row)
        numbers = [self._numbers.get(action, -1) for _, action in pairs]
        guessed, *options = self._kernel.choices(self._learner, numbers, self._coded(sum(readings, [])))
        return guesses.choice(options) if guessed else options[0]

    def unmet(self, situation: Any, action: Hashable, together: int = 1) -> int:
        """How many sets of at most ``together`` probes read in ``situation`` what they have read in no situation
        where ``action`` was judged good."""
        codes = [self._names.get(self.read(situation, probe), -1) for probe in self.probes]
        return self._kernel.unmet(self._learner, codes, self._numbers.get(action, -1), max(together, 0))

    def judge(self, situation: Any, action: Hashable, good: bool) -> None:
        """Record that ``action`` in ``situation`` is good or bad, and take up probes the judgements now call for."""
        codes = self._coded([self.read(situation, probe) for probe in self.probes])
        self._judged(codes, [self._numbers[action]], b"\1" if good else b"\0")

    def judge_many(self, judged: Sequence[tuple[Any, Hashable, bool]]) -> None:
        """``judge`` for each of ``judged`` in order. All are read first: where a reading fails none is learned from."""
        readings = [self.read(situation, probe) for situation, _, _ in judged for probe in self.probes]
        self._judged(self._coded(readings), [self._numbers[action] for _, action, _ in judged],
                     bytes(bool(good) for _, _, good in judged))

    def _judged(self, codes: Sequence[int] | np.ndarray, actions: Sequence[int] | np.ndarray,
                good: bytes | np.ndarray) -> None:
        try:
            changed = self._kernel.judge(self._learner, codes, actions, good)
        except self._kernel.EpisodeError as error:
            raise ValueError("a judgement has a non-negative code for each probe") from error
        if changed:
            self._ask_anew()

    def judge_rows(self, rows: np.ndarray, actions: Sequence[Hashable], good: Sequence[bool] | np.ndarray) -> None:
        """Judge coded readings, with one column per probe and one verdict per row."""
        self._expect_codes()
        rows = np.asarray(rows)
        if rows.ndim != 2 or rows.shape != (len(actions), len(self.probes)) or len(good) != len(actions):
            raise ValueError(f"each situation is a row of {len(self.probes)} readings, one per judged action")
        _check_readings(rows)
        rows = np.array(rows, dtype=np.int64, order="C")
        labels, flags = tuple(actions), bytes(map(bool, good))
        if len(labels) != len(rows) or len(flags) != len(rows):
            raise ValueError("judgements changed during admission")
        numbers = np.fromiter(map(self._numbers.__getitem__, labels), dtype=np.int64, count=len(labels))
        self._judged(rows.ravel(), numbers, flags)

    def judge_indexed_rows(self, rows: np.ndarray, actions: np.ndarray, good: np.ndarray, *,
                           catalog: InquiryActionCatalog) -> None:
        """Judge numeric rows with int64 action IDs and a boolean verdict column. IDs index the action catalog."""
        self._expect_codes()
        rows, actions, good = map(np.asarray, (rows, actions, good))
        if rows.ndim != 2 or rows.shape[1] != len(self.probes) or actions.shape != (len(rows),) or good.shape != actions.shape:
            raise ValueError("expected one indexed action and verdict per coded observation")
        if rows.dtype != np.int64 or actions.dtype != np.int64 or good.dtype != np.bool_:
            raise TypeError("expected int64 readings and action IDs and boolean verdicts")
        self._judged(np.ascontiguousarray(rows).ravel(), self._numbered(actions, catalog),
                     np.ascontiguousarray(good).view(np.uint8))

    def votes_indexed_rows(self, rows: np.ndarray, actions: np.ndarray, *,
                           catalog: InquiryActionCatalog) -> np.ndarray:
        """Vote on coded observations already projected onto the current view.

        Each row is in the same order and coding as the result of observing the
        requested action. Action IDs index the supplied catalog.
        """
        self._expect_codes()
        rows, actions = np.asarray(rows), np.asarray(actions)
        if actions.ndim != 1 or rows.shape != (len(actions), len(self.view)):
            raise ValueError("expected one row over the current view per indexed action")
        if rows.dtype != np.int64 or actions.dtype != np.int64:
            raise TypeError("expected int64 readings and action IDs")
        votes = np.empty((len(actions), 2))
        try:
            self._kernel.votes_viewed(self._learner, np.ascontiguousarray(rows).ravel(), self._numbered(actions, catalog),
                                      votes.ravel())
        except self._kernel.EpisodeError as error:
            raise ValueError("invalid coded relevance query") from error
        return votes

    def _expect_codes(self) -> None:
        if not isinstance(self._names, SelfCodes):
            raise ValueError("only a coded learner is given rows of readings")

    def _numbered(self, actions: np.ndarray, catalog: InquiryActionCatalog) -> np.ndarray:
        """The learner's numbers for a catalog's."""
        if len(actions) and (actions.min() < 0 or actions.max() >= len(catalog.actions)):
            raise ValueError("action ID outside the inquiry catalog")
        if self._catalog is None or self._catalog[0] is not catalog:
            self._catalog = catalog, np.array([self._numbers[action] for action in catalog.actions], dtype=np.int64)
        return self._catalog[1][actions]

    def cost(self, subset: Sequence[int], action: Hashable) -> float:
        """What the set leaves unexplained of the judgements ``action`` shares: those outside their class's majority,
        and ``price`` a class."""
        members = np.arange(len(self.probes), dtype=np.int64)[list(subset)]
        return self._kernel.costs(self._learner, members, [0, len(members)], self._numbers.get(action, -1))[0]

    def costs(self, subsets: Sequence[Sequence[int]], action: Hashable) -> np.ndarray:
        """Score candidate probe sets in order, sharing one projection of the history."""
        members, ends = self._candidate_columns(subsets)
        return np.array(self._kernel.costs(self._learner, members, ends, self._numbers.get(action, -1)), dtype=np.float64)

    def _candidate_columns(self, subsets: Sequence[Sequence[int]]) -> tuple[np.ndarray, np.ndarray]:
        """Reuse only the last immutable index layout. Scores always use current judgements."""
        rows = tuple(subsets)
        cached = self._candidates
        if cached is not None:
            previous, members, ends = cached
            if len(rows) == len(previous) and all(map(is_, rows, previous)):
                return members, ends
        probes = range(len(self.probes))
        packed: list[int] = []
        offsets = [0]
        reusable = True
        for row in rows:
            indices = tuple(row)
            if indices and isinstance(indices[0], (bool, np.bool_)):
                reusable = False
                packed.extend(np.arange(len(probes), dtype=np.int64)[list(indices)].tolist())
            else:
                reusable = reusable and type(row) is tuple
                for index in indices:
                    reusable = reusable and type(index) is int
                    packed.append(probes[index])
            offsets.append(len(packed))
        members = np.asarray(packed, dtype=np.int64)
        ends = np.asarray(offsets, dtype=np.int64)
        self._candidates = (rows, members, ends) if reusable else None
        return members, ends


class WorldRun(NamedTuple):
    """What an inquiring learner did against a world library: each step's action and verdict, and its view."""

    actions: list[int]
    verdicts: list[bool]
    view: list[int]


class World:
    """A world library, exporting ``nca_world_v1`` (``InquiryLoop``), that an inquiring
    learner is run against. The path is resolved once, so repeated runs pay no file-system lookups."""

    def __init__(self, library: Path) -> None:
        self.library = Path(library)
        self._path = native.library_path(self.library)

    def inquire(self, *, steps: int, probes: int, largest: int, seed: int = 0, keep: float = 0.0, odds: bool = False,
                price: float = 1.0, limit: int | None = None, pairs: bool = False, coarsest: bool = False,
                turns: Sequence[Sequence[int]] = (), sheds: bool = False, alike: bool = False,
                shortlist: int | None = None, steady: bool = False) -> WorldRun:
        """Run a coded ``Inquiry``, growing by pairs and the coarsest probe if asked and joining actions under
        ``turns``, shedding probes and taking likenesses told apart by pivots if asked, as ``Inquiry`` does, against the world
        without Python in the loop.

        Each step the world offers actions with one code per probe; the learner chooses as ``Inquiry.choose``
        does, guessing by SplitMix64 from ``seed``, and the world's verdict is judged as ``Inquiry.judge`` does.
        Runs at most ``steps`` steps, fewer if the world ends.
        """
        if (steps < 0 or not 0 <= seed < 1 << 63 or probes < 1 or largest < 1 or price < 0 or not 0 <= keep < 1
                or (limit is not None and limit < 0) or (shortlist is not None and shortlist < 1)):
            raise ValueError("an inquiry runs a non-negative number of steps over probes with a valid view")
        placed = _turns(probes, turns)
        kernel = native.required("inquiry")
        actions, verdicts = np.zeros(steps, dtype=np.int64), np.zeros(steps, dtype=np.uint8)
        learner = kernel.create(probes, -1, largest, float(keep), float(price), -1 if limit is None else limit,
                                -1 if shortlist is None else shortlist, bool(odds), bool(pairs), bool(coarsest), bool(sheds),
                                bool(alike), bool(steady), [place for turn in placed for place in turn], (), seed)
        ran = kernel.run(learner, self._path, 0, actions, verdicts)
        return WorldRun(actions[:ran].tolist(), verdicts[:ran].astype(bool).tolist(), kernel.looking(learner))
