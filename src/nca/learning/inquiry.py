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

from array import array
from collections.abc import Callable, Hashable, Sequence
from dataclasses import dataclass
from functools import cached_property
from itertools import combinations
from operator import index, is_
from pathlib import Path
from random import Random
from threading import Lock
from types import ModuleType
from typing import Any, NamedTuple, NoReturn, Self, SupportsIndex

import numpy as np

from nca import native

from .relevance import ReplayedRelevance, _ActionCodes, _check_readings


def _episodes() -> Any:
    module = native.load("episodes")
    if module is None or not hasattr(module, "probe_costs") or not hasattr(module, "pack_judgements"):
        raise RuntimeError("an inquiring learner requires a compiled episodes extension with probe_costs and pack_judgements")
    return module

_History = tuple[np.ndarray, np.ndarray, np.ndarray, list[Hashable]]
Case = tuple[tuple[Hashable, ...], Hashable, bool]


class InquiryActionCatalog:
    """Stable action IDs for repeated indexed inquiry batches."""

    def __init__(self, actions: Sequence[Hashable]) -> None:
        labels = tuple(actions)
        indices = {label: position for position, label in enumerate(labels)}
        if len(indices) != len(labels):
            raise ValueError("indexed inquiry action labels must be distinct")
        self._labels, self._indices = labels, indices

    @cached_property
    def _text_labels(self) -> tuple[Hashable, ...] | None:
        labels = self._labels
        return labels if 0 < len(labels) <= 8 and all(type(label) is str for label in labels) else None

    @property
    def actions(self) -> tuple[Hashable, ...]:
        return self._labels

    def prepare(self, actions: Sequence[Hashable]) -> "PreparedInquiryActions":
        """Encode a reusable action column, raising KeyError for an unknown label."""
        kernel = native.load("episodes") if type(actions) is tuple and actions else None
        encode = getattr(kernel, "encode_catalog_actions", None)
        text_labels = self._text_labels
        match = getattr(kernel, "match_text_catalog_actions", None) if text_labels is not None else None
        if encode is None:
            codes = np.fromiter(map(self._indices.__getitem__, actions), dtype=np.int64)
        else:
            codes = np.empty(len(actions), dtype=np.int64)
            # Identity runs no Python code; labels from the first miss on are looked up in order.
            matched = match(actions, text_labels, codes) if match is not None else 0
            if matched < 0:
                raise ValueError("invalid inquiry action column")
            if matched < len(actions):
                rest = actions[matched:] if matched else actions
                if not encode(rest, self._indices, codes[matched:]):
                    raise ValueError("invalid inquiry action column")
        codes.flags.writeable = False
        return PreparedInquiryActions(self, codes)


@dataclass(frozen=True, slots=True, eq=False)
class PreparedInquiryActions:
    """A read-only column made by an InquiryActionCatalog for repeated use."""

    _catalog: InquiryActionCatalog
    _codes: np.ndarray


@dataclass(slots=True)
class _IndexedJudgements:
    rows: np.ndarray
    actions: np.ndarray
    good: np.ndarray
    catalog: InquiryActionCatalog
    view: np.ndarray
    held: int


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
        self._deferred_actions: list[Hashable] | None = [] if coded else None
        self._indexed_catalog: InquiryActionCatalog | None = None
        self.looked = self.studied = 0
        self._relevance = ReplayedRelevance(0, largest=largest, keep=keep, odds=odds)
        if not coded:
            self._materialize()
        self._names: dict[Hashable, int] = SelfCodes() if coded else {}

    def _materialize(self) -> tuple[list[Case], list[list[int]], list[bool]]:
        """Expose live lists once, retaining the original action objects for coded cases."""
        labels = self._deferred_actions
        codes: list[list[int]] = []
        good: list[bool] = []
        cases: list[Case] = []
        if labels or self._indexed_catalog is not None:
            readings, indices, verdicts = self.__dict__["_plained"][-1]
            codes = readings.tolist()
            good = verdicts.tolist()
            original = labels or []
            if self._indexed_catalog is not None:
                catalog = self._indexed_catalog.actions
                original = [*original, *(catalog[index] for index in indices[len(original):])]
            cases = list(zip(map(tuple, codes), original, good, strict=True))
        self.__dict__.update(cases=cases, _codes=codes, _good=good)
        self._deferred_actions = None
        self._indexed_catalog = None
        return cases, codes, good

    @cached_property
    def cases(self) -> list[Case]:
        """Recorded readings, actions and verdicts in judgement order."""
        return self._materialize()[0]

    @cached_property
    def _codes(self) -> list[list[int]]:
        return self._materialize()[1]

    @cached_property
    def _good(self) -> list[bool]:
        return self._materialize()[2]

    def __getstate__(self) -> dict[str, Any]:
        """What is saved: the judgements and the view, from which the learner over the view is made again."""
        if self._deferred_actions is not None:
            self._materialize()
        derived = ("_deferred_actions", "_indexed_catalog", "_relevance", "_met", "_plained", "_candidates", "_projection")
        return {name: value for name, value in self.__dict__.items() if name not in derived}

    def __setstate__(self, state: dict[str, Any]) -> None:
        self.__dict__.update({"_deferred_actions": None, "_indexed_catalog": None, "shortlist": None, "frames": {}, "sheds": False, "alike": False, "steady": False,
                              "same": {}, "pivot": {}, "pairs": False, "coarsest": False,
                              "odds": False} | state)
        self.__dict__.setdefault("turns", (tuple(range(len(self.probes))),))
        self._learn()

    @property
    def judgements(self) -> int:
        if self._indexed_catalog is not None:
            return int(self.__dict__["_plained"][1])
        return len(self.cases) if self._deferred_actions is None else len(self._deferred_actions)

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
        self._replayed(start, self._plain())

    def _replayed(self, start: int, history: _History) -> None:
        """Grows the view after each judgement past the first ``start`` natively, then learns over it."""
        held = list(self.view)
        selected: np.ndarray | None = None
        if self.largest >= 1 and self.probes:
            codes, actions, good, _ = history
            view = np.zeros(len(self.probes), dtype=np.int64)
            view[:len(held)] = held
            length = _episodes().view_replay(codes.ravel(), actions, good.view(np.uint8), start, len(self.probes),
                                             view, len(held), self.largest, float(self.price),
                                             -1 if self.limit is None else self.limit, np.empty(len(self.probes)))
            selected = view[:length]
            self.view = selected.tolist()
        changed = self.view != held
        # Keep scalar judgements and their appended rows in one pending replay.
        if self.same or (not changed and self._relevance._pending[2]):
            selected = None
        self._relearn(start, history, view_changed=changed, selected=selected)

    def _relearn(self, start: int, history: _History, *, view_changed: bool,
                 selected: np.ndarray | None = None) -> None:
        if view_changed:
            self._learn(history, selected=selected)
        else:
            codes, actions, good, groups = history
            if selected is None:
                rows = self._project(codes[start:], actions[start:], groups, episodes=self._relevance._native)
                self._relevance._append_columns(rows, actions[start:], good[start:], groups)
            else:
                self._relevance._retain_projection(codes, actions, good, groups, start, selected)

    def judge_rows(self, rows: np.ndarray, actions: Sequence[Hashable], good: Sequence[bool] | np.ndarray) -> None:
        """Judge coded readings, with one column per probe and one verdict per row.

        A one-dimensional NumPy boolean column can be staged directly.
        """
        if not isinstance(self._names, SelfCodes):
            raise ValueError("only a coded learner is given rows of readings")
        rows = np.asarray(rows)
        if rows.ndim != 2 or rows.shape != (len(actions), len(self.probes)) or len(good) != len(actions):
            raise ValueError(f"each situation is a row of {len(self.probes)} readings, one per judged action")
        typed_verdicts = good if type(good) is np.ndarray and good.ndim == 1 and good.dtype == np.bool_ else None
        plain = self._plainly_grown() and not (self.__dict__.get("_met") or self.frames)
        stage = None
        if (len(rows) and typed_verdicts is not None and plain
                and self._deferred_actions is not None and self._indexed_catalog is None
                and type(actions) in (tuple, list)
                and rows.dtype == np.int64 and rows.flags.c_contiguous and rows.flags.aligned):
            stage = getattr(_episodes(), "stage_typed_judgements", None)
        if stage is None:
            _check_readings(rows)
        if not len(rows):
            return
        if self._indexed_catalog is not None:
            self._materialize()
        if not plain:
            for readings, action, verdict in zip(map(tuple, rows.tolist()), actions, map(bool, good), strict=True):
                self._learned(self._kept(readings, action, verdict), action, verdict)
            return
        start = self.judgements
        labels = tuple(actions)
        verdicts = tuple(good) if typed_verdicts is None else typed_verdicts
        if len(labels) != len(rows) or len(verdicts) != len(rows):
            raise ValueError("judgements changed during admission")
        if self._deferred_actions is None and start:
            # Flush earlier scalar updates before validating the incoming action column.
            self._plain()
        history = self._plain((rows, labels, verdicts), stage=stage)
        if self._deferred_actions is not None:
            self._deferred_actions.extend(labels)
        else:
            listed = history[0][start:].tolist()
            flags = history[2][start:].tolist()
            self.cases.extend(zip(map(tuple, listed), labels, flags, strict=True))
            self._codes.extend(listed)
            self._good.extend(flags)
        self.studied += len(self.probes) * len(rows)
        self._replayed(start, history)

    def judge_indexed_rows(self, rows: np.ndarray, actions: np.ndarray, good: np.ndarray, *,
                           catalog: InquiryActionCatalog) -> None:
        """Judge numeric rows with int64 action IDs and a boolean verdict column.

        IDs index the supplied action catalog. Keep the catalog stable across
        batches to retain the numeric history. Exposing the history as Python
        cases or enabling action transforms uses ordinary label admission.
        """
        if not isinstance(self._names, SelfCodes):
            raise ValueError("only a coded learner is given rows of readings")
        rows, actions, good = map(np.asarray, (rows, actions, good))
        if rows.ndim != 2 or rows.shape[1] != len(self.probes) or actions.shape != (len(rows),) or good.shape != actions.shape:
            raise ValueError("expected one indexed action and verdict per coded observation")
        if rows.dtype != np.int64 or actions.dtype != np.int64 or good.dtype != np.bool_:
            raise TypeError("expected int64 readings and action IDs and boolean verdicts")
        if not len(rows):
            return
        held = self.__dict__.get("_plained")
        compatible = self._indexed_catalog is catalog or held is None or held[1] == 0
        if (self._deferred_actions is None or not compatible or self.frames or
                self.__dict__.get("_met") or not self._plainly_grown()):
            if actions.min() < 0 or actions.max() >= len(catalog.actions):
                raise ValueError("action ID outside the inquiry catalog")
            self.judge_rows(rows, [catalog.actions[index] for index in actions], good)
            return
        start = self.judgements
        held = len(self.view)
        view = np.empty(len(self.probes), dtype=np.int64)
        view[:held] = self.view
        incoming = _IndexedJudgements(rows, actions, good, catalog, view, held)
        history = self._plain(incoming)
        self._indexed_catalog = catalog
        self.studied += len(self.probes) * len(rows)
        selected = view[:incoming.held]
        if incoming.held != held:
            self.view = selected.tolist()
        self._relearn(start, history, view_changed=incoming.held != held, selected=None if self.same else selected)

    def votes_indexed_rows(self, rows: np.ndarray, actions: np.ndarray, *,
                           catalog: InquiryActionCatalog) -> np.ndarray:
        """Vote on coded observations already projected onto the current view.

        Each row is in the same order and coding as the result of observing the
        requested action. Action IDs index the supplied catalog.
        """
        if not isinstance(self._names, SelfCodes):
            raise ValueError("only a coded learner is given rows of readings")
        rows, actions = np.asarray(rows), np.asarray(actions)
        if actions.ndim != 1 or rows.shape != (len(actions), len(self.view)):
            raise ValueError("expected one row over the current view per indexed action")
        if rows.dtype != np.int64 or actions.dtype != np.int64:
            raise TypeError("expected int64 readings and action IDs")
        if len(actions) and (actions.min() < 0 or actions.max() >= len(catalog.actions)):
            raise ValueError("action ID outside the inquiry catalog")
        if self._indexed_catalog is catalog and not self.frames:
            return self._relevance._votes_indexed(rows, actions)
        return self._relevance.votes_many([(row, self.frame(catalog.actions[index])[0])
                                           for row, index in zip(rows.tolist(), actions, strict=True)])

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
        members = np.arange(len(self.probes), dtype=np.int64)[list(subset)]
        codes, actions, verdicts, groups = self._plain()
        kind = next((index for index, group in enumerate(groups) if group == action), None)
        if kind is None:
            return 0.0
        codes = self._shared_readings(codes, actions, groups)
        return float(_episodes().probe_set_cost(codes.ravel(), actions, verdicts.view(np.uint8),
                                                len(self.probes), members, kind, self.price))

    def costs(self, subsets: Sequence[Sequence[int]], action: Hashable) -> np.ndarray:
        """Score candidate probe sets in order, sharing one projection of the history."""
        members, ends = self._candidate_columns(subsets)
        result = np.zeros(len(ends) - 1)
        if not result.size:
            return result
        codes, actions, verdicts, groups = self._plain()
        kind = next((index for index, group in enumerate(groups) if group == action), None)
        if kind is None:
            return result
        same = self.same.get(action)
        if same:
            turns = np.asarray([self.turns[0], *(self.turns[index] for index in same)], dtype=np.int64)
            _episodes().image_set_costs(codes.ravel(), actions, verdicts.view(np.uint8), len(self.probes),
                                        members, kind, self.price, ends, turns.ravel(),
                                        np.asarray(self.view, dtype=np.int64), self.pivot.get(action, -1), result)
        else:
            _episodes().probe_set_costs(codes.ravel(), actions, verdicts.view(np.uint8), len(self.probes),
                                        members, kind, self.price, ends, result)
        return result

    def _candidate_columns(self, subsets: Sequence[Sequence[int]]) -> tuple[np.ndarray, np.ndarray]:
        """Reuse only the last immutable index layout. Scores always use current judgements."""
        rows = tuple(subsets)
        cached = self.__dict__.get("_candidates")
        if cached is not None:
            width, previous, members, ends = cached
            if (width == len(self.probes) and len(rows) == len(previous)
                    and all(map(is_, rows, previous))):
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
        self._candidates = (len(probes), rows, members, ends) if reusable else None
        return members, ends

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

    def _plain(self, incoming: tuple[np.ndarray, tuple[Hashable, ...], tuple[bool, ...] | np.ndarray] | _IndexedJudgements | None = None,
               *, stage: Callable[..., bool] | None = None) -> _History:
        """The judgements as their actions share them, as read-only views: readings through each action's turn, the
        action shared, the verdict; and the shared actions as numbered. Kept between calls while the frames stand, in
        buffers that double as the judgements made since are added."""
        frames, done = self.frames, self.__dict__.get("_plained")
        if (self._deferred_actions or self._indexed_catalog is not None) and done is not None:
            if frames:
                self._materialize()
                done = None
            else:
                # A replacement empty frame map leaves the retained raw rows unchanged.
                frames = done[0]
        stop = self.judgements
        if done is None or done[0] is not frames or done[1] > stop:
            empty = (np.empty((0, len(self.probes)), dtype=np.int64), np.empty(0, dtype=np.int64),
                     np.empty(0, dtype=bool))
            done = (frames, 0, *empty, _ActionCodes(), None)
        _, counted, codes, actions, good, names, published = done
        if isinstance(incoming, _IndexedJudgements):
            stop += len(incoming.rows)
        elif incoming is not None:
            stop += len(incoming[0])
        if counted == stop and published is not None:
            return (*published, list(names))
        if stop > len(actions):
            room = max(2 * len(actions), stop, 64)
            readings = np.empty((room, len(self.probes)), dtype=np.int64)
            kinds = np.empty(room, dtype=np.int64)
            verdicts = np.empty(room, dtype=bool)
            if counted:
                readings[:counted] = codes[:counted]
                kinds[:counted] = actions[:counted]
                verdicts[:counted] = good[:counted]
            codes, actions, good = readings, kinds, verdicts
        if isinstance(incoming, _IndexedJudgements):
            if self._indexed_catalog is not incoming.catalog:
                names = _ActionCodes(incoming.catalog._indices)
            length = _episodes().stage_indexed_judgements(
                incoming.rows.ravel(), np.ascontiguousarray(incoming.actions),
                np.ascontiguousarray(incoming.good).view(np.uint8), len(names),
                codes[:stop].ravel(), actions[:stop], good[:stop].view(np.uint8), len(self.probes),
                incoming.view, incoming.held, self.largest, float(self.price),
                -1 if self.limit is None else self.limit,
            )
            if length < 0:
                raise ValueError("indexed inquiry requires nonnegative readings and action IDs in the catalog")
            incoming.held = length
        elif counted < stop:
            if incoming is not None:
                rows, labels, flags = incoming
                if stage is None:
                    codes[counted:stop] = rows
            else:
                fresh = self.cases[counted:]
                if frames and self.probes:
                    aligned = [self.frame(action) for _, action, _ in fresh]
                    turns = np.asarray(self.turns, dtype=np.int64)
                    chosen = np.asarray([turn for _, turn in aligned], dtype=np.int64)
                    raw = np.asarray(self._codes[counted:], dtype=np.int64)
                    _episodes().apply_turns(raw.ravel(), len(self.probes), turns.ravel(), chosen,
                                            codes[counted:stop].ravel())
                    groups = [group for group, _ in aligned]
                else:
                    codes[counted:stop] = self._codes[counted:]
                    groups = [self.frame(action)[0] if frames else action for _, action, _ in fresh]
                labels = tuple(groups)
                flags = tuple(self._good[counted:])
            known = len(names)
            try:
                destination = good[counted:stop].view(np.uint8)
                if stage is not None:
                    admitted = stage(rows.ravel(), labels, np.ascontiguousarray(flags).view(np.uint8),
                                     names, codes[counted:stop].ravel(), actions[counted:stop], destination)
                    if not admitted:
                        _check_readings(rows)
                else:
                    kernel = _episodes()
                    admitted = (kernel.pack_typed_judgements(labels, np.ascontiguousarray(flags).view(np.uint8),
                                                            names, actions[counted:stop], destination)
                                if isinstance(flags, np.ndarray)
                                else kernel.pack_judgements(labels, flags, names, actions[counted:stop], destination))
                if not admitted:
                    raise ValueError("judgements changed during admission")
            except BaseException:
                while len(names) > known:
                    names.popitem()
                raise
        views = codes[:stop], actions[:stop], good[:stop]
        for view in views:
            view.flags.writeable = False
        self.__dict__["_plained"] = (frames, stop, codes, actions, good, names, views)
        return (*views, list(names))

    def _shared(self) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """The judgements in their first alike images."""
        codes, actions, good, groups = self._plain()
        return self._shared_readings(codes, actions, groups), actions, good

    def _shared_readings(self, codes: np.ndarray, actions: np.ndarray, groups: Sequence[Hashable]) -> np.ndarray:
        if self.same and any(self.same.get(group) for group in groups):
            projected = self._project(codes, actions, groups, full=True)
            codes = np.frombuffer(projected, dtype=np.int64).reshape(codes.shape)
        return codes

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
            candidates = np.arange(len(self.probes), dtype=np.int64)
            if self.shortlist is not None:
                candidates = candidates[:_episodes().pivot_candidates(
                    np.ascontiguousarray(mine, dtype=np.int64).ravel(), len(self.probes),
                    np.ascontiguousarray(verdicts, dtype=np.uint8), float(self.price),
                    candidates[:min(self.shortlist, len(self.probes))])]
            held = self.pivot.get(group)
            best = _episodes().turn_pivot(np.ascontiguousarray(mine, dtype=np.int64).ravel(), len(self.probes),
                                          np.ascontiguousarray(verdicts, dtype=np.uint8),
                                          np.array(self.turns, dtype=np.int64)[[0, *same]].ravel(),
                                          np.array(self.view, dtype=np.int64), candidates,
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
        """Take up the probes the judgements call for, the loop with pairs, the coarsest choice and the shortlist run in
        Elisa (``ViewGrowth``); whether the view grew."""
        if self.largest < 1:
            return False
        codes, actions, good = self._shared()
        view = np.zeros(len(self.probes), dtype=np.int64)
        view[:len(self.view)] = self.view
        limit = -1 if self.limit is None else self.limit
        length = _episodes().view_growth_by(np.ascontiguousarray(codes, dtype=np.int64).ravel(),
                                            np.ascontiguousarray(actions, dtype=np.int64),
                                            np.ascontiguousarray(good, dtype=np.uint8), len(self.probes), view,
                                            len(self.view), self.largest, float(self.price), limit,
                                            bool(self.pairs), bool(self.coarsest),
                                            -1 if self.shortlist is None else self.shortlist, np.empty(len(self.probes)))
        grown = length > len(self.view)
        self.view = view[:length].tolist()
        return grown

    def _project(self, codes: np.ndarray, actions: np.ndarray, groups: Sequence[Hashable], *,
                 full: bool = False, episodes: ModuleType | None = None) -> array:
        """Project equivalent images without gathering and scattering a matrix per group."""
        if not self.same and full:
            result = array("q")
            result.frombytes(memoryview(np.ascontiguousarray(codes).reshape(-1)).cast("B"))
            return result
        width = len(self.probes) if full else len(self.view)
        result = array("q", [0]) * (len(actions) * width)
        if not width and not self.same:
            return result
        kernel = _episodes() if episodes is None else episodes
        selected = np.asarray(self.view, dtype=np.int64)
        if self.same:
            turns, offsets, pivots = self._projection_columns(groups)
            kernel.project_images(codes.ravel(), len(self.probes), actions, turns, offsets, pivots,
                                  selected, result, full)
        else:
            kernel.project_readings(codes.ravel(), len(self.probes), selected, result)
        return result

    def _projection_columns(self, groups: Sequence[Hashable]) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Keep the group transformations independent of the changing probe view."""
        layout = tuple((tuple(self.same.get(group, ())), self.pivot.get(group, -1)) for group in groups)
        cached = self.__dict__.get("_projection")
        if cached is not None and cached[0] is self.turns and cached[1] == layout:
            return cached[2]
        turns: list[tuple[int, ...]] = []
        offsets = [0]
        pivots = []
        for same, pivot in layout:
            if same:
                turns.append(self.turns[0])
                turns.extend(self.turns[index] for index in same)
            offsets.append(len(turns) * len(self.probes))
            pivots.append(pivot)
        columns = (np.asarray(turns, dtype=np.int64).ravel(), np.asarray(offsets, dtype=np.int64),
                   np.asarray(pivots, dtype=np.int64))
        self._projection = self.turns, layout, columns
        return columns

    def _learn(self, history: _History | None = None, *, selected: np.ndarray | None = None) -> None:
        """Learn over the view afresh from the judgements kept, each read through its action's turn."""
        learner = ReplayedRelevance(len(self.view), largest=self.largest, keep=self.keep, odds=self.odds,
                                    values=self._names)
        if self.judgements:
            codes, actions, good, groups = self._plain() if history is None else history
            if selected is None:
                rows = self._project(codes, actions, groups, episodes=learner._native)
                learner._append_columns(rows, actions, good, groups)
            else:
                learner._retain_projection(codes, actions, good, groups, 0, selected)
        self._relevance = learner


class IndexedInquiryRound(NamedTuple):
    """The current view and the votes for one online batch."""

    view: np.ndarray
    votes: np.ndarray


class IndexedInquiryReplay(NamedTuple):
    """The final probe order, its length at each batch, and the query votes."""

    view: np.ndarray
    lengths: np.ndarray
    votes: np.ndarray


class IndexedInquiryScheduleError(ValueError):
    """The completed prefix of a rejected retained schedule, if any."""

    def __init__(self, completed: IndexedInquiryReplay | None) -> None:
        super().__init__("invalid or exhausted indexed inquiry schedule")
        self.completed = completed


_PROBE_DTYPE = np.dtype(np.int64)
_VOTE_DTYPE = np.dtype(np.float64)
_SIGNED_64_FORMATS = ("q", "l") if array("l").itemsize == 8 else ("q",)


def _probe_capacity(width: int, limit: int | None) -> tuple[int, int]:
    bound = -1 if limit is None else index(limit)
    return bound, width if bound < 0 else min(width, bound)


class IndexedInquirySession:
    """An online inquiry whose history and counts are owned by Elisa."""

    __slots__ = ("_kernel", "_handle", "_probes", "_capacity", "_lock", "_catalog")

    def __init__(self, probes: int, *, largest: int, action_count: int | None = None,
                 catalog: InquiryActionCatalog | None = None, keep: float = 0.,
                 odds: bool = False, price: float = 1., limit: int | None = None) -> None:
        if (action_count is None) == (catalog is None):
            raise ValueError("supply an action count or an action catalog")
        self._catalog = catalog
        if catalog is not None:
            action_count = len(catalog.actions)
        self._kernel = _episodes()
        if not all(hasattr(self._kernel, entry) for entry in
                   ("open_indexed_inquiry", "step_retained_inquiry", "close_indexed_inquiry")):
            raise RuntimeError("indexed inquiry sessions require a compiled episodes extension with retained inquiry")
        self._lock = Lock()
        self._probes = index(probes)
        bound, self._capacity = _probe_capacity(self._probes, limit)
        try:
            self._handle = self._kernel.open_indexed_inquiry(
                self._probes, action_count, largest, float(keep), bool(odds), float(price),
                bound,
            )
        except self._kernel.EpisodeError as error:
            raise ValueError("invalid indexed inquiry configuration") from error

    def _action_codes(self, actions: np.ndarray | PreparedInquiryActions) -> np.ndarray:
        if isinstance(actions, PreparedInquiryActions):
            if actions._catalog is not self._catalog:
                raise ValueError("prepared actions must use the session's catalog")
            return actions._codes
        return actions

    def step(self, rows: np.ndarray, actions: np.ndarray | PreparedInquiryActions, good: np.ndarray,
             queries: np.ndarray, asked: np.ndarray | PreparedInquiryActions) -> IndexedInquiryRound:
        """Admit a batch, then answer full-width queries over the resulting view."""
        rows, action_codes, good, queries, query_codes = _indexed_columns(
            rows, self._action_codes(actions), good, queries, self._action_codes(asked),
        )
        if rows.shape[1] != self._probes:
            raise ValueError("inquiry readings must use the session's probe width")
        view, votes = self._step(
            np.ascontiguousarray(rows), np.ascontiguousarray(action_codes),
            np.ascontiguousarray(good).view(np.uint8), np.ascontiguousarray(queries),
            np.ascontiguousarray(query_codes),
        )
        return IndexedInquiryRound(view, votes)

    def step_packed(self, rows: memoryview, actions: memoryview, good: memoryview,
                    queries: memoryview, asked: memoryview) -> tuple[np.ndarray, np.ndarray]:
        """Return owned (view, votes) immediately for one flat, contiguous round.

        Supply native signed 64-bit readings and action IDs, and unsigned byte
        verdicts (0 or 1). Flatten both reading matrices in row-major order
        using the session's probe width. Inputs are borrowed only for this call.
        """
        if (type(rows) is not memoryview or type(actions) is not memoryview or type(good) is not memoryview
                or type(queries) is not memoryview or type(asked) is not memoryview):
            raise TypeError("expected packed memoryviews")
        if (rows.format not in _SIGNED_64_FORMATS or actions.format not in _SIGNED_64_FORMATS
                or good.format != "B" or queries.format not in _SIGNED_64_FORMATS or asked.format not in _SIGNED_64_FORMATS):
            raise TypeError("expected native int64 columns and unsigned byte verdicts")
        if (rows.ndim != 1 or actions.ndim != 1 or good.ndim != 1 or queries.ndim != 1 or asked.ndim != 1
                or not (rows.c_contiguous and actions.c_contiguous and good.c_contiguous
                        and queries.c_contiguous and asked.c_contiguous)):
            raise ValueError("expected flat contiguous inquiry columns")
        return self._step(rows, actions, good, queries, asked)

    def _step(self, rows: np.ndarray | memoryview, actions: np.ndarray | memoryview,
              good: np.ndarray | memoryview, queries: np.ndarray | memoryview,
              asked: np.ndarray | memoryview) -> tuple[np.ndarray, np.ndarray]:
        view = np.empty(self._capacity, _PROBE_DTYPE)
        votes = np.empty((len(asked), 2), _VOTE_DTYPE)
        with self._lock:
            if self._handle is None:
                raise RuntimeError("indexed inquiry session is closed")
            try:
                held = self._kernel.step_retained_inquiry(self._handle, rows, actions, good, queries, asked, votes, view)
            except self._kernel.EpisodeError as error:
                raise ValueError("invalid indexed inquiry round") from error
        return (view if held == self._capacity else view[:held]), votes

    def replay(self, rows: np.ndarray, actions: np.ndarray | PreparedInquiryActions, good: np.ndarray,
               ends: np.ndarray, queries: np.ndarray, asked: np.ndarray | PreparedInquiryActions,
               query_ends: np.ndarray) -> IndexedInquiryReplay:
        """Admit and answer several ready batches without resetting the learner.

        Each pair of cumulative ends delimits one batch of judgments and
        full-width queries. The final view's prefixes reconstruct the view at
        each batch. A malformed schedule admits nothing. A recoverable solver
        failure exposes the admitted prefix in `IndexedInquiryScheduleError.completed`.
        """
        rows, action_codes, good, queries, query_codes = _indexed_columns(
            rows, self._action_codes(actions), good, queries, self._action_codes(asked),
        )
        ends, query_ends = _indexed_ends(ends, query_ends)
        if rows.shape[1] != self._probes:
            raise ValueError("inquiry readings must use the session's probe width")
        view = np.empty(self._capacity, _PROBE_DTYPE)
        lengths = np.empty(len(ends), dtype=np.int64)
        votes = np.empty((len(query_codes), 2), dtype=np.float64)
        with self._lock:
            if self._handle is None:
                raise RuntimeError("indexed inquiry session is closed")
            kernel = self._kernel
            if not hasattr(kernel, "replay_retained_inquiry"):
                raise RuntimeError("indexed inquiry schedules require a compiled episodes extension with retained replay")
            try:
                held = kernel.replay_retained_inquiry(
                    self._handle, rows.ravel(), np.ascontiguousarray(action_codes),
                    np.ascontiguousarray(good).view(np.uint8), np.ascontiguousarray(ends),
                    queries.ravel(), np.ascontiguousarray(query_codes), np.ascontiguousarray(query_ends),
                    view, lengths, votes.ravel(),
                )
            except kernel.EpisodeError as error:
                count = np.count_nonzero(lengths >= 0)
                completed = None
                if count:
                    completed = IndexedInquiryReplay(view[:lengths[count - 1]], lengths[:count],
                                                     votes[:query_ends[count - 1]])
                raise IndexedInquiryScheduleError(completed) from error
        return IndexedInquiryReplay(view if held == self._capacity else view[:held], lengths, votes)

    def close(self) -> None:
        """Release the retained native state now. Later calls raise RuntimeError."""
        with self._lock:
            handle, self._handle = self._handle, None
            if handle is not None:
                self._kernel.close_indexed_inquiry(handle)

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *exc: object) -> None:
        self.close()

    def __reduce_ex__(self, protocol: SupportsIndex) -> NoReturn:
        raise TypeError("indexed inquiry sessions own native state and cannot be copied or pickled")


def _indexed_columns(rows: np.ndarray, actions: np.ndarray, good: np.ndarray,
                     queries: np.ndarray, asked: np.ndarray) -> tuple[np.ndarray, ...]:
    rows, actions, good, queries, asked = map(np.asarray, (rows, actions, good, queries, asked))
    if (rows.ndim != 2 or queries.ndim != 2 or rows.shape[1] != queries.shape[1]
            or actions.shape != (len(rows),) or good.shape != actions.shape
            or asked.shape != (len(queries),)):
        raise ValueError("expected aligned judgment and query columns")
    if (good.dtype != np.bool_ or rows.dtype != np.int64 or actions.dtype != np.int64
            or queries.dtype != np.int64 or asked.dtype != np.int64):
        raise TypeError("expected int64 inquiry columns and boolean verdicts")
    return rows, actions, good, queries, asked


def _indexed_ends(ends: np.ndarray, query_ends: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    ends, query_ends = np.asarray(ends), np.asarray(query_ends)
    if ends.ndim != 1 or query_ends.shape != ends.shape:
        raise ValueError("judgment and query batch ends must have the same shape")
    if ends.dtype != np.int64 or query_ends.dtype != np.int64:
        raise TypeError("expected int64 batch ends")
    return ends, query_ends


def replay_indexed_inquiry(rows: np.ndarray, actions: np.ndarray, good: np.ndarray, ends: np.ndarray,
                           queries: np.ndarray, asked: np.ndarray, query_ends: np.ndarray, *,
                           action_count: int, largest: int, keep: float = 0., odds: bool = False,
                           price: float = 1., limit: int | None = None) -> IndexedInquiryReplay:
    """Run a plain coded inquiry from an empty view over a numeric batch schedule.

    Each pair of cumulative ends delimits judgments followed by queries over
    those judgments. Queries contain all probes, in the same order as the
    judgment rows. Action IDs index a catalog of size action_count.
    """
    rows, actions, good, queries, asked = _indexed_columns(rows, actions, good, queries, asked)
    ends, query_ends = _indexed_ends(ends, query_ends)
    width = rows.shape[1]
    bound, capacity = _probe_capacity(width, limit)
    view, lengths = np.empty(capacity, _PROBE_DTYPE), np.empty(len(ends), np.int64)
    votes = np.empty((len(asked), 2), _VOTE_DTYPE)
    kernel = _episodes()
    try:
        held = kernel.replay_indexed_inquiry(
            rows.ravel(), np.ascontiguousarray(actions), np.ascontiguousarray(good).view(np.uint8),
            np.ascontiguousarray(ends), queries.ravel(), np.ascontiguousarray(asked),
            np.ascontiguousarray(query_ends), action_count, width, largest, float(keep), bool(odds),
            float(price), bound, view, lengths, votes.ravel(),
        )
    except kernel.EpisodeError as error:
        raise ValueError("invalid indexed inquiry schedule") from error
    return IndexedInquiryReplay(view if held == capacity else view[:held], lengths, votes)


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
                turns: Sequence[Sequence[int]] = (), sheds: bool = False, alike: bool = False,
                shortlist: int | None = None) -> WorldRun:
        """Run a coded ``Inquiry``, growing by pairs and the coarsest probe if asked and joining actions under
        ``turns``, shedding probes and taking likenesses told apart by pivots if asked, as ``Inquiry`` does, against the world in one native call.

        Each step the world offers actions with one code per probe; the learner chooses as ``Inquiry.choose``
        does, guessing by SplitMix64 from ``seed``, and the world's verdict is judged as ``Inquiry.judge`` does.
        Runs at most ``steps`` steps, fewer if the world ends.
        """
        if (steps < 0 or not 0 <= seed < 1 << 63 or probes < 1 or largest < 1 or price < 0 or not 0 <= keep < 1
                or (limit is not None and limit < 0) or (shortlist is not None and shortlist < 0)):
            raise ValueError("an inquiry runs a non-negative number of steps over probes with a valid view")
        still = tuple(range(probes))
        turned = np.array([still, *(tuple(turn) for turn in turns if tuple(turn) != still)], dtype=np.int64)
        if turned.shape != (len(turned), probes) or sorted(map(sorted, turned.tolist())) != [list(still)] * len(turned):
            raise ValueError("each turn places every probe once")
        view, actions = np.zeros(probes, dtype=np.int64), np.zeros(steps, dtype=np.int64)
        verdicts, taken = np.zeros(steps, dtype=np.uint8), np.zeros(1, dtype=np.int64)
        length = _episodes().inquire(self._path, seed, probes, largest, float(keep), bool(odds), float(price),
                                     -1 if limit is None else limit, bool(pairs), bool(coarsest), bool(sheds), bool(alike),
                                     -1 if shortlist is None else shortlist, turned.ravel(),
                                     view, 0,
                                     actions,
                                     verdicts, taken)
        ran = int(taken[0])
        return WorldRun(actions[:ran].tolist(), verdicts[:ran].astype(bool).tolist(), view[:length].tolist())
