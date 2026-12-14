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

from collections.abc import Callable, Hashable, Sequence
from itertools import combinations
from pathlib import Path
from random import Random
from typing import Any, NamedTuple

import numpy as np

from nca import native

from .relevance import ReplayedRelevance


def _episodes() -> Any:
    module = native.load("episodes")
    if module is None or not hasattr(module, "probe_costs"):
        raise RuntimeError("an inquiring learner requires a compiled episodes extension with probe_costs")
    return module

Case = tuple[tuple[Hashable, ...], Hashable, bool]


class SelfCodes(dict):
    """Codes for readings that are already non-negative integers: each reading is its own code."""

    def setdefault(self, reading: Hashable, default: int | None = None) -> int:
        if type(reading) is not int or reading < 0:
            raise ValueError(f"a coded learner reads non-negative integers, not {reading!r}")
        return reading


class Inquiry:
    """Judged actions over a view that grows by the probes the judgements call for."""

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
        if price < 0 or (limit is not None and limit < 0):
            raise ValueError("the price of a class and the limit of the view are non-negative")
        if shortlist is not None and shortlist < 1:
            raise ValueError("a shortlist holds at least one probe")
        self.probes, self.read = tuple(probes), read
        self.largest, self.keep, self.price, self.limit = largest, keep, price, limit
        self.shortlist, self.sheds, self.alike, self.steady = shortlist, sheds, alike, steady
        self.pairs, self.coarsest, self.odds = pairs, coarsest, odds
        self.same: dict[Hashable, tuple[int, ...]] = {}
        self.pivot: dict[Hashable, int] = {}
        still = tuple(range(len(self.probes)))
        self.turns = (still, *(tuple(turn) for turn in turns if tuple(turn) != still))
        if any(sorted(turn) != list(still) for turn in self.turns):
            raise ValueError("a turn puts each probe in one place")
        self.frames: dict[Hashable, tuple[Hashable, int]] = {}
        self.view: list[int] = []
        self.cases: list[Case] = []
        self.looked = self.studied = 0
        self._relevance = ReplayedRelevance(0, largest=largest, keep=keep, odds=odds)
        self._codes: list[list[int]] = []
        self._good: list[bool] = []
        self._names: dict[Hashable, int] = SelfCodes() if coded else {}

    def __getstate__(self) -> dict[str, Any]:
        """What is saved: the judgements and the view, from which the learner over the view is made again."""
        return {name: value for name, value in self.__dict__.items() if name not in ("_relevance", "_met", "_plained")}

    def __setstate__(self, state: dict[str, Any]) -> None:
        self.__dict__.update({"shortlist": None, "frames": {}, "sheds": False, "alike": False, "steady": False,
                              "same": {}, "pivot": {}, "pairs": False, "coarsest": False,
                              "odds": False} | state)
        self.__dict__.setdefault("turns", (tuple(range(len(self.probes))),))
        self._learn()

    @property
    def judgements(self) -> int:
        return len(self.cases)

    @property
    def looking_at(self) -> tuple[Hashable, ...]:
        """The probes of the view, in the order they were taken up."""
        return tuple(self.probes[index] for index in self.view)

    def frame(self, action: Hashable) -> tuple[Hashable, int]:
        """The action whose judgements ``action`` shares, and the turn it is read through."""
        return self.frames.get(action, (action, 0))

    def looking_for(self, action: Hashable) -> tuple[Hashable, ...]:
        """The probes read for ``action``: the view through the action's turn."""
        turn = self.turns[self.frame(action)[1]]
        return tuple(self.probes[turn[index]] for index in self.view)

    def observe(self, situation: Any, action: Hashable = None) -> tuple[Hashable, ...]:
        """The situation as the view shows it for ``action``."""
        images = self._images(action)
        if len(images) == 1:
            self.looked += len(self.view)
            return tuple(self.read(situation, self.probes[index]) for index in images[0])
        readings = {index: self.read(situation, self.probes[index]) for index in dict.fromkeys(sum(images, ()))}
        self.looked += len(readings)
        names = self._names
        first = min(images, key=lambda image: [names.setdefault(readings[index], len(names)) for index in image])
        return tuple(readings[index] for index in first[len(first) - len(self.view):])

    def votes(self, situation: Any, action: Hashable) -> tuple[float, float]:
        """The weight judging ``action`` in ``situation`` good, and the weight judging it bad."""
        return self._relevance.votes(self.observe(situation, action), self.frame(action)[0])

    def unmet(self, situation: Any, action: Hashable, together: int = 1) -> int:
        """How many sets of at most ``together`` probes read in ``situation`` what they have read in no situation
        where ``action`` was judged good."""
        met = self.__dict__.setdefault("_met", {})
        if (action, together) not in met:
            met[action, together] = set()
            for readings, judged, good in self.cases:
                if good and judged == action:
                    met[action, together].update(self._sets(readings, together))
        readings = tuple(self.read(situation, probe) for probe in self.probes)
        return sum(key not in met[action, together] for key in self._sets(readings, together))

    @staticmethod
    def _sets(readings: Sequence[Hashable], together: int) -> list[tuple[Hashable, ...]]:
        """Each set of at most ``together`` probes with what it reads."""
        return [(*chosen, *(readings[index] for index in chosen))
                for size in range(1, together + 1) for chosen in combinations(range(len(readings)), size)]

    def choose(self, pairs: Sequence[tuple[Any, Hashable]], guesses: Random) -> int:
        """The index of a pair believed good, or failing any a guess that avoids bad majorities."""
        return self._relevance.choose([(self.observe(situation, action), self.frame(action)[0])
                                       for situation, action in pairs], guesses)

    def judge(self, situation: Any, action: Hashable, good: bool) -> None:
        """Record that ``action`` in ``situation`` is good or bad, and take up probes the judgements now call for."""
        self._learned(self._recorded(situation, action, good), action, good)

    def _learned(self, readings: tuple[Hashable, ...], action: Hashable, good: bool) -> None:
        """What ``judge`` does once the judgement of ``readings`` is kept."""
        turned = len(self.turns) > 1 and self._align()
        turned = (self.alike and len(self.turns) > 1 and self._liken()) or turned
        told = bool(self.same or self.pivot) and self._pivot()
        if not (turned or told):
            self._relevance.judge(self._first(readings, self._codes[-1], action), self.frame(action)[0], good)
        if turned and self.sheds:
            self._shed()
        if self._grow() or turned or told:
            self._learn()

    def judge_many(self, judged: Sequence[tuple[Any, Hashable, bool]]) -> None:
        """``judge`` for each of ``judged`` in order. Where only the plain growth of the view applies, no turns,
        likenesses, pivots, shedding, pairs, coarsest choice or shortlist, the growth after every judgement is
        replayed in one native call (``ViewGrowth``); otherwise each is judged in turn."""
        if not judged:
            return
        if not self._plainly_grown():
            for situation, action, good in judged:
                self.judge(situation, action, good)
            return
        start = len(self.cases)
        for situation, action, good in judged:
            self._recorded(situation, action, good)
        self._replayed(start)

    def _replayed(self, start: int) -> None:
        """Grows the view after each judgement past the first ``start`` natively, then learns over it."""
        held = list(self.view)
        if self.largest >= 1:
            codes, actions, good = self._plain()[:3]
            view = np.zeros(len(self.probes), dtype=np.int64)
            view[:len(held)] = held
            length = _episodes().view_replay(np.ascontiguousarray(codes).ravel(), np.ascontiguousarray(actions),
                                             np.ascontiguousarray(good, dtype=np.uint8), start, len(self.probes),
                                             view, len(held), self.largest, float(self.price),
                                             -1 if self.limit is None else self.limit, np.empty(len(self.probes)))
            self.view = view[:length].tolist()
        if self.view != held:
            self._learn()
        else:
            for (readings, action, good), codes in zip(self.cases[start:], self._codes[start:], strict=True):
                self._relevance.judge(self._first(readings, codes, action), self.frame(action)[0], good)

    def judge_rows(self, rows: np.ndarray, actions: Sequence[Hashable], good: Sequence[bool]) -> None:
        """``judge_many`` for a coded learner given each situation as its row of readings, one per probe."""
        if not isinstance(self._names, SelfCodes):
            raise ValueError("only a coded learner is given rows of readings")
        rows = np.asarray(rows)
        if rows.ndim != 2 or rows.shape != (len(actions), len(self.probes)) or len(good) != len(actions):
            raise ValueError(f"each situation is a row of {len(self.probes)} readings, one per judged action")
        if rows.dtype.kind not in "iu" or (rows.size and int(rows.min()) < 0):
            raise ValueError("a coded learner reads non-negative integers")
        start, listed = len(self.cases), rows.tolist()
        if not self._plainly_grown() or self.__dict__.get("_met"):
            for readings, action, verdict in zip(map(tuple, listed), actions, map(bool, good), strict=True):
                self._learned(self._kept(readings, action, verdict), action, verdict)
            return
        self.studied += len(self.probes) * len(listed)
        self.cases.extend(zip(map(tuple, listed), actions, map(bool, good), strict=True))
        self._codes.extend(listed)
        self._good.extend(map(bool, good))
        self._replayed(start)

    def _recorded(self, situation: Any, action: Hashable, good: bool) -> tuple[Hashable, ...]:
        """Reads every probe in ``situation`` and keeps the judgement; returns the readings."""
        return self._kept(tuple(self.read(situation, probe) for probe in self.probes), action, good)

    def _kept(self, readings: tuple[Hashable, ...], action: Hashable, good: bool) -> tuple[Hashable, ...]:
        """Keeps the judgement of ``readings``, one per probe; returns them."""
        self.studied += len(self.probes)
        self.cases.append((readings, action, good))
        for (judged, together), met in self.__dict__.get("_met", {}).items():
            if good and judged == action:
                met.update(self._sets(readings, together))
        names = self._names
        self._codes.append([names.setdefault(reading, len(names)) for reading in readings])
        self._good.append(good)
        return readings

    def _plainly_grown(self) -> bool:
        """Whether the view only grows plainly, so that ``judge_many`` may replay its growth natively."""
        return (len(self.turns) == 1 and not (self.alike or self.sheds or self.pairs or self.coarsest)
                and (self.shortlist is None or self.largest <= 2 or len(self.probes) <= self.shortlist))

    def cost(self, subset: Sequence[int], action: Hashable) -> float:
        """What the set leaves unexplained of the judgements ``action`` shares: those outside their class's majority,
        and ``price`` a class."""
        classes: dict[tuple[int, ...], list[int]] = {}
        codes, actions, verdicts = self._shared()
        groups = self._plain()[3]
        for row, kind, good in zip(codes[:, list(subset)].tolist(), actions.tolist(), verdicts.tolist(), strict=True):
            if groups[kind] == action:
                classes.setdefault(tuple(row), [0, 0])[good] += 1
        return sum(min(counts) for counts in classes.values()) + self.price * len(classes)

    def _single(self, codes: np.ndarray, good: np.ndarray) -> float:
        """The least cost of explaining judgements by one probe or by none."""
        offers = np.empty(codes.shape[1])
        _episodes().probe_costs(np.ascontiguousarray(codes, dtype=np.int64).ravel(), np.zeros(len(good), dtype=np.int64),
                                np.ascontiguousarray(good, dtype=np.uint8), codes.shape[1], np.empty(0, dtype=np.int64),
                                1, float(self.price), offers)
        return float(offers.min())

    def _align(self) -> bool:
        """Let each action join an earlier one under the turn that explains the two most cheaply together.
        Searched natively (``TurnAlignment``)."""
        order = list(dict.fromkeys(action for _, action, _ in self.cases))
        number = {action: index for index, action in enumerate(order)}
        held = np.array([value for action in order for value in (
            (number.get(self.frames[action][0], -1), self.frames[action][1]) if action in self.frames else (-1, -1))],
            dtype=np.int64)
        frames = np.empty(2 * len(order), dtype=np.int64)
        _episodes().turn_alignment(np.ascontiguousarray(self._codes, dtype=np.int64).ravel(), len(self.probes),
                                   np.array([number[action] for _, action, _ in self.cases], dtype=np.int64),
                                   np.array(self._good, dtype=np.uint8), np.array(self.turns, dtype=np.int64).ravel(),
                                   bool(self.alike or self.steady), float(self.price), held, frames)
        aligned = {action: (order[int(frames[2 * index])], int(frames[2 * index + 1])) for index, action in enumerate(order)}
        changed, self.frames = aligned != self.frames, aligned
        return changed

    def _images(self, action: Hashable) -> list[tuple[int, ...]]:
        """The probes read for ``action`` in the situation as it stands and in each image judged alike: the pivot in
        every image, by which the images are told apart, and then the view."""
        group, turn = self.frame(action)
        through, places = self.turns[turn], (0, *self.same.get(group, ()))
        told = [self.turns[place][self.pivot[group]] for place in places] if group in self.pivot else []
        return [tuple(through[self.turns[place][index]] for index in (*told, *self.view)) for place in places]

    def _first(self, readings: Sequence[Hashable], codes: Sequence[int], action: Hashable) -> tuple[Hashable, ...]:
        """A judged situation as the view shows the alike image that reads first."""
        first = min(self._images(action), key=lambda image: [codes[index] for index in image])
        return tuple(readings[index] for index in first[len(first) - len(self.view):])

    def _plain(self) -> tuple[np.ndarray, np.ndarray, np.ndarray, list[Hashable]]:
        """The judgements as their actions share them, as read-only views: readings through each action's turn, the
        action shared, the verdict; and the shared actions as numbered. Kept between calls while the frames stand, in
        buffers that double as the judgements made since are added."""
        frames, done = self.frames, self.__dict__.get("_plained")
        if done is None or done[0] is not frames or done[1] > len(self._codes):
            empty = (np.empty((0, len(self.probes)), dtype=np.int64), np.empty(0, dtype=np.int64),
                     np.empty(0, dtype=bool))
            done = (frames, 0, *empty, {})
        _, counted, codes, actions, good, names = done
        if counted < len(self._codes):
            if len(self._codes) > len(actions):
                room = max(2 * len(actions), len(self._codes), 64)
                codes, actions, good = (np.resize(buffer, (room, *buffer.shape[1:])) for buffer in (codes, actions, good))
            turns = np.array(self.turns)
            fresh = [self.frame(action) for _, action, _ in self.cases[counted:]]
            raw = np.array(self._codes[counted:], dtype=np.int64)
            codes[counted:len(self._codes)] = np.take_along_axis(raw, turns[[turn for _, turn in fresh]], axis=1)
            actions[counted:len(self._codes)] = [names.setdefault(group, len(names)) for group, _ in fresh]
            good[counted:len(self._codes)] = self._good[counted:]
            self.__dict__["_plained"] = done = (frames, len(self._codes), codes, actions, good, names)
        views = tuple(buffer[:len(self._codes)] for buffer in (codes, actions, good))
        for view in views:
            view.flags.writeable = False
        return (*views, list(names))

    def _shared(self) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """The judgements, each in the alike image that reads first."""
        codes, actions, good, groups = self._plain()
        if any(self.same.get(group) for group in groups):
            codes = codes.copy()
        for kind, group in enumerate(groups):
            if self.same.get(group):
                rows = actions == kind
                codes[rows] = self._imaged(codes[rows], self.same[group], self.pivot.get(group))
        return codes, actions, good

    def _imaged(self, codes: np.ndarray, same: Sequence[int], pivot: int | None) -> np.ndarray:
        """Each row in its alike image that reads first: by ``pivot`` in every image, then through the view."""
        turns = np.ascontiguousarray(np.array(self.turns, dtype=np.int64)[[0, *same]])
        order = np.ascontiguousarray(np.hstack((turns[:, [] if pivot is None else turns[:, pivot]], turns[:, self.view]))
                                     .astype(np.int64))
        codes = np.ascontiguousarray(codes, dtype=np.int64)
        turned = np.empty_like(codes)
        _episodes().first_images(codes.ravel(), codes.shape[1], turns.ravel(), order.ravel(), order.shape[1],
                                 turned.ravel())
        return turned

    def _ranked(self, codes: np.ndarray, good: np.ndarray) -> np.ndarray:
        """The cost of explaining judgements by each probe alone."""
        values, probes = int(codes.max()) + 1, codes.shape[1]
        keys = codes + np.arange(probes) * values
        counts = [np.bincount(keys[verdict].ravel(), minlength=probes * values).reshape(probes, values)
                  for verdict in (good, ~good)]
        return np.minimum(*counts).sum(axis=1) + self.price * np.count_nonzero(counts[0] + counts[1], axis=1)

    def _pivot(self) -> bool:
        """For each shared action with a likeness, tell the alike images apart by the probe that leaves its
        judgements cheapest to explain by one probe. Searched natively (``TurnAlignment::pivot``)."""
        codes, actions, good, groups = self._plain()
        pivots: dict[Hashable, int] = {}
        for kind, group in enumerate(groups):
            same = self.same.get(group)
            if not same:
                continue
            mine, verdicts = codes[actions == kind], good[actions == kind]
            candidates = (range(len(self.probes)) if self.shortlist is None
                          else np.argsort(self._ranked(mine, verdicts), kind="stable")[:self.shortlist].tolist())
            held = self.pivot.get(group)
            best = _episodes().turn_pivot(np.ascontiguousarray(mine, dtype=np.int64).ravel(), len(self.probes),
                                          np.ascontiguousarray(verdicts, dtype=np.uint8),
                                          np.array(self.turns, dtype=np.int64)[[0, *same]].ravel(),
                                          np.array(self.view, dtype=np.int64), np.array(list(candidates), dtype=np.int64),
                                          -1 if held is None else held, float(self.price))
            if best >= 0:
                pivots[group] = int(best)
        changed, self.pivot = pivots != self.pivot, pivots
        return changed

    def _liken(self) -> bool:
        """For each shared action, take each turn for a likeness unless its judgements and their turned copies cost
        more together than twice apart by more than chance allows (54.10). Searched natively
        (``TurnAlignment::likenesses``)."""
        codes, actions, good, groups = self._plain()
        alike = np.zeros((len(groups), len(self.turns)), dtype=np.uint8)
        _episodes().turn_likenesses(np.ascontiguousarray(codes, dtype=np.int64).ravel(), len(self.probes),
                                    np.ascontiguousarray(actions, dtype=np.int64),
                                    np.ascontiguousarray(good, dtype=np.uint8), np.array(self.turns, dtype=np.int64).ravel(),
                                    float(self.price), alike.ravel())
        likenesses = {group: tuple(np.flatnonzero(alike[kind]).tolist()) for kind, group in enumerate(groups)
                      if alike[kind].any()}
        changed, self.same = likenesses != self.same, likenesses
        return changed

    def _shed(self) -> None:
        """Keep only the probes of each action's cheapest set of the view; among equals the smallest, then first.
        Searched natively (``ProbeCosts::shed``)."""
        if self.largest < 1:
            self.view = []
            return
        codes, actions, good = self._shared()
        view = np.zeros(len(self.probes), dtype=np.int64)
        view[:len(self.view)] = self.view
        length = _episodes().view_shed(np.ascontiguousarray(codes, dtype=np.int64).ravel(),
                                       np.ascontiguousarray(actions, dtype=np.int64),
                                       np.ascontiguousarray(good, dtype=np.uint8), len(self.probes), view,
                                       len(self.view), self.largest, float(self.price))
        self.view = view[:length].tolist()

    def _offers(self) -> tuple[float, np.ndarray]:
        """The cost the view leaves, and for each probe the cost the view would leave with it."""
        codes, actions, good = self._shared()
        if self.shortlist is None or self.largest <= 2 or codes.shape[1] <= self.shortlist + len(self.view):
            return self._costs(codes, actions, good, self.largest)
        _, rough = self._costs(codes, actions, good, 2)
        rough[self.view] = np.inf
        listed = np.array([*self.view, *np.argsort(rough, kind="stable")[:self.shortlist]])
        least, exact = self._costs(codes[:, listed], actions, good, self.largest, range(len(self.view)))
        offers = np.full(codes.shape[1], np.inf)
        offers[listed] = exact
        return least, offers

    def _costs(self, codes: np.ndarray, actions: np.ndarray, good: np.ndarray, largest: int,
               view: Sequence[int] | None = None) -> tuple[float, np.ndarray]:
        """Each action's least cost over sets of at most ``largest``, summed: within the view, and with each probe.
        Counted natively (``ProbeCosts``)."""
        offers = np.empty(codes.shape[1])
        least = _episodes().probe_costs(np.ascontiguousarray(codes, dtype=np.int64).ravel(),
                                        np.ascontiguousarray(actions, dtype=np.int64),
                                        np.ascontiguousarray(good, dtype=np.uint8), codes.shape[1],
                                        np.asarray(self.view if view is None else list(view), dtype=np.int64),
                                        largest, float(self.price), offers)
        return float(least), offers

    def _grow(self) -> bool:
        if self.largest < 1:
            return False
        if self._listed() is None:
            return self._grown_natively()
        grown = False
        while True:
            current, offers = self._offers()
            offers[self.view] = np.inf
            best = int(offers.argmin())
            if self.coarsest and offers[best] < current:
                codes = np.array(self._codes)
                best = min(np.flatnonzero(offers <= offers[best] + 1e-9).tolist(),
                           key=lambda index: len(np.unique(codes[:, index])))
            if self.limit is not None and len(self.view) >= self.limit:
                break
            if offers[best] < current:
                self.view.append(best)
            elif not self.pairs or not self._pair(current):
                break
            grown = True
        return grown

    def _listed(self) -> int | None:
        """The shortlist ``_offers`` would use now, or ``None`` when it counts every probe exactly."""
        if self.shortlist is None or self.largest <= 2 or len(self.probes) <= self.shortlist + len(self.view):
            return None
        return self.shortlist

    def _grown_natively(self) -> bool:
        """``_grow`` without a shortlist, the loop, pairs and coarsest choice included, run in Elisa (``ViewGrowth``)."""
        codes, actions, good = self._shared()
        view = np.zeros(len(self.probes), dtype=np.int64)
        view[:len(self.view)] = self.view
        limit = -1 if self.limit is None else self.limit
        length = _episodes().view_growth_by(np.ascontiguousarray(codes, dtype=np.int64).ravel(),
                                            np.ascontiguousarray(actions, dtype=np.int64),
                                            np.ascontiguousarray(good, dtype=np.uint8), len(self.probes), view,
                                            len(self.view), self.largest, float(self.price), limit,
                                            bool(self.pairs), bool(self.coarsest), np.empty(len(self.probes)))
        grown = length > len(self.view)
        self.view = view[:length].tolist()
        return grown

    def _pair(self, current: float) -> bool:
        """Take up the two probes that together lower the cost most, if any two do."""
        held, least, found = list(self.view), current, None
        for first in range(len(self.probes)):
            if first not in held:
                self.view = [*held, first]
                offers = self._offers()[1]
                offers[self.view] = np.inf
                if offers.min() < least:
                    least, found = float(offers.min()), (first, int(offers.argmin()))
        self.view = [*held, *(found or ())]
        return found is not None

    def _learn(self) -> None:
        """Learn over the view afresh from the judgements kept, each read through its action's turn."""
        self._relevance = ReplayedRelevance(len(self.view), largest=self.largest, keep=self.keep, odds=self.odds,
                                            values=self._names)
        if len(self.turns) == 1 and self.cases:
            codes, _, good = self._plain()[:3]
            self._relevance.judge_coded(codes[:, self.view], [action for _, action, _ in self.cases], good.tolist())
            return
        for (readings, action, good), codes in zip(self.cases, self._codes, strict=True):
            self._relevance.judge(self._first(readings, codes, action), self.frame(action)[0], good)


class WorldRun(NamedTuple):
    """What an inquiring learner did against a world library: each step's action and verdict, and its view."""

    actions: list[int]
    verdicts: list[bool]
    view: list[int]


class World:
    """A world library, exporting ``nca_world_v1`` (``InquiryLoop`` in the episodes kernel), that an inquiring
    learner is run against. The path is resolved once, so repeated runs pay no file-system lookups."""

    def __init__(self, library: Path) -> None:
        self.library = Path(library)
        self._path = native.library_path(self.library)

    def inquire(self, *, steps: int, probes: int, largest: int, seed: int = 0, keep: float = 0.0, odds: bool = False,
                price: float = 1.0, limit: int | None = None, pairs: bool = False, coarsest: bool = False,
                turns: Sequence[Sequence[int]] = (), sheds: bool = False, alike: bool = False) -> WorldRun:
        """Run a coded ``Inquiry``, growing by pairs and the coarsest probe if asked and joining actions under
        ``turns``, shedding probes and taking likenesses told apart by pivots if asked, as ``Inquiry`` does, against the world in one native call.

        Each step the world offers actions with one code per probe; the learner chooses as ``Inquiry.choose``
        does, guessing by SplitMix64 from ``seed``, and the world's verdict is judged as ``Inquiry.judge`` does.
        Runs at most ``steps`` steps, fewer if the world ends.
        """
        if (steps < 0 or not 0 <= seed < 1 << 63 or probes < 1 or largest < 1 or price < 0 or not 0 <= keep < 1
                or (limit is not None and limit < 0)):
            raise ValueError("an inquiry runs a non-negative number of steps over probes with a valid view")
        still = tuple(range(probes))
        turned = np.array([still, *(tuple(turn) for turn in turns if tuple(turn) != still)], dtype=np.int64)
        if turned.shape != (len(turned), probes) or sorted(map(sorted, turned.tolist())) != [list(still)] * len(turned):
            raise ValueError("each turn places every probe once")
        view, actions = np.zeros(probes, dtype=np.int64), np.zeros(steps, dtype=np.int64)
        verdicts, taken = np.zeros(steps, dtype=np.uint8), np.zeros(1, dtype=np.int64)
        length = _episodes().inquire(self._path, seed, probes, largest, float(keep), bool(odds), float(price),
                                     -1 if limit is None else limit, bool(pairs), bool(coarsest), bool(sheds), bool(alike),
                                     turned.ravel(),
                                     view, 0,
                                     actions,
                                     verdicts, taken)
        ran = int(taken[0])
        return WorldRun(actions[:ran].tolist(), verdicts[:ran].astype(bool).tolist(), view[:length].tolist())
