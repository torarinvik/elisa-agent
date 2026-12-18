"""Judgements that carry across observations agreeing on the components that matter (THEORY §53).

An observation is a sequence of components. A judgement says that an action at
an observation is good or bad. The learner keeps every set of at most
``largest`` components and, for each, the judgements in each of its classes:
the observations that agree on the set. A set predicts the verdict its
judgements of an action in a class lean to, and a new judgement the other way
contradicts it. Each set votes with weight ``keep`` raised to its
contradictions (§53.5). With ``keep`` zero a contradicted set is dropped: a set
the target depends on is never contradicted by a correct teacher
(``NCA.sufficient_set_consistent``), and takeovers are bounded by the classes of
that set and the number of sets, not by the number of observations (§53.3–53.4).
With ``keep`` above zero a teacher who contradicts themselves loses no set, and
one contradicted less often outweighs one contradicted more often
(``NCA.weight_le_pow``). A set whose weight falls below ``negligible`` times
the best in its context is dropped.

With ``odds`` a set votes by its record instead: with the logarithm of the odds that it predicts rightly, one
more than its right predictions to one more than its contradictions (§53.9). A set that predicts seldom is
then not favoured for being seldom contradicted, one as often wrong as right has no say, and no set is dropped.

Components named ``ordered`` have comparable values (§53.7). They are left out
of the sets, and each carries two hypotheses instead: that larger values are
preferred, and that smaller ones are. A choice of one candidate over the others
counts against each by the share of them it would have ranked above the choice.
Among the pairs it believes good, the learner chooses the one furthest along
the ordered components, each weighed by its two hypotheses
(``NCA.fewer_contradictions_weigh_more``). It is not told the direction.

Components named ``always`` split the problem instead: each of their values is
a context with its own family of sets. With ``apart`` each action is a context
too: the components one action's verdict depends on need not be another's
(§53.8). The components and their meanings are the caller's; the learner only
finds which of them matter.
"""

from array import array
from collections.abc import Callable, Hashable, Sequence
from contextlib import nullcontext
from functools import lru_cache, wraps
from itertools import combinations, islice
from math import comb, log
from operator import itemgetter
from random import Random
from threading import Lock
from types import ModuleType
from typing import Any, Concatenate, ParamSpec, TypeVar

import numpy as np

from nca import native

Observation = Sequence[Hashable]
Judgement = tuple[tuple[Hashable, ...], Hashable, bool]


def _nothing(_: Observation) -> Hashable:
    return ()


def _reader(subset: tuple[int, ...]) -> Callable[[Observation], Hashable]:
    """What an observation shows on ``subset``, the key of its class."""
    return itemgetter(*subset) if subset else _nothing


class _Context:
    """The sets of one context, the counts of good and bad judgements in their classes, and their contradictions."""

    def __init__(self, family: tuple[tuple[int, ...], ...]) -> None:
        self.tables: dict[tuple[int, ...], dict[tuple[Hashable, Hashable], list[int]]] = {
            subset: {} for subset in family}
        self.contradicted = dict.fromkeys(family, 0)
        self.weight = dict.fromkeys(family, 1.0)
        self.right = dict.fromkeys(family, 0)
        """How often each set's prediction was borne out."""
        self.predicted: set[tuple[int, ...]] = set()
        """The sets that have predicted a verdict: a judgement fell in a class of theirs that leaned one way."""
        self.votes: dict[tuple[tuple[Hashable, ...], Hashable], tuple[float, float]] = {}

    def __setstate__(self, state: dict[str, Any]) -> None:
        """Take up a saved context; one saved before predictions were kept counts every set as having predicted."""
        self.__dict__.update({"predicted": set(state["tables"]), "right": dict.fromkeys(state["tables"], 0)} | state)


class Relevance:
    """Judged actions, carried to every observation that agrees on a set of components, weighted by its record."""

    def __init__(self, components: int, *, largest: int, always: Sequence[int] = (), keep: float = 0.0,
                 negligible: float = 1e-9, ordered: Sequence[int] = (), apart: bool = False,
                 odds: bool = False) -> None:
        """``components`` per observation, sets of at most ``largest`` of them, ``always`` read as the context.

        The values of the ``ordered`` components can be compared with one another.
        """
        if type(components) is not int or type(largest) is not int or components < 0 or largest < 0:
            raise ValueError("counts of components are non-negative integers")
        if any(index not in range(components) for index in always) or len(set(always)) != len(always):
            raise ValueError("the context components are distinct components")
        if any(index not in range(components) for index in ordered) or len(set(ordered)) != len(ordered):
            raise ValueError("the ordered components are distinct components")
        if not 0 <= keep < 1 or not 0 < negligible < 1:
            raise ValueError("a contradicted set keeps a share below one, and a negligible share is below one")
        self.components, self.largest, self.always = components, largest, tuple(always)
        self.keep, self.negligible, self.apart, self.odds = keep, negligible, apart, odds
        free = [index for index in range(components) if index not in self.always and index not in ordered]
        self.family = tuple(subset for size in range(min(largest, len(free)) + 1)
                            for subset in combinations(free, size))
        self.readers = {subset: _reader(subset) for subset in self.family}
        self.ordered = tuple(ordered)
        self.preferences = 0
        self._against = {(index, larger): 0.0 for index in self.ordered for larger in (True, False)}
        self.history: list[Judgement] = []
        self._contexts: dict[tuple[Hashable, ...], _Context] = {}

    def __setstate__(self, state: dict[str, Any]) -> None:
        """Take up a saved learner; one saved before actions could be kept apart keeps them together."""
        self.__dict__.update({"apart": False, "odds": False} | state)

    @property
    def judgements(self) -> int:
        """Verdicts and preferences recorded so far."""
        return len(self.history) + self.preferences

    def prefer(self, better: Observation, others: Sequence[Observation], action: Hashable) -> None:
        """Record that the teacher chose ``action`` at ``better`` over it at each of ``others``.

        Each direction of an ordered component loses the share of the others,
        among those not believed bad that differ from ``better`` on the
        component, that it would have ranked above the teacher's choice.
        """
        rivals = [other for other in others if (lambda good, bad: bad <= good)(*self.votes(other, action))]
        self.preferences += 1
        for index in self.ordered:
            beyond = sum(other[index] > better[index] for other in rivals)
            short = sum(other[index] < better[index] for other in rivals)
            if beyond + short:
                self._against[index, True] += beyond / (beyond + short)
                self._against[index, False] += short / (beyond + short)

    def direction(self, index: int) -> float:
        """The weight that larger values of an ordered component are preferred, minus the weight that smaller are."""
        larger, smaller = self._against[index, True], self._against[index, False]
        least = min(larger, smaller)
        return self.keep ** (larger - least) - self.keep ** (smaller - least)

    def _context(self, observation: Observation, action: Hashable = None) -> _Context:
        if len(observation) != self.components:
            raise ValueError(f"an observation has {self.components} components")
        key = (*(observation[index] for index in self.always), *((action,) if self.apart else ()))
        context = self._contexts.get(key)
        if context is None:
            context = self._contexts[key] = _Context(self.family)
            if self.odds:
                context.weight = dict.fromkeys(self.family, 0.0)
        return context

    def judge(self, observation: Observation, action: Hashable, good: bool) -> None:
        """Record that ``action`` at ``observation`` is good or bad, counting it against every set it contradicts.

        Unless the sets vote by their odds, a set is dropped once its weight is a negligible share of the best
        set's among those that have predicted. A set that has never predicted, as one
        over components whose values never recur, is contradicted by nothing and
        votes on nothing; it is not a measure of the others.
        """
        context = self._context(observation, action)
        self.history.append((tuple(observation), action, good))
        context.votes.clear()
        readers = self.readers
        for subset, table in context.tables.items():
            counts = table.setdefault((readers[subset](observation), action), [0, 0])
            if counts[0] != counts[1]:
                context.predicted.add(subset)
                if (counts[0] > counts[1]) != good:
                    context.contradicted[subset] += 1
                else:
                    context.right[subset] += 1
                context.weight[subset] = (log((context.right[subset] + 1) / (context.contradicted[subset] + 1))
                                          if self.odds else self.keep ** context.contradicted[subset])
            counts[not good] += 1
        if self.odds:
            return
        least = min(map(context.contradicted.__getitem__, context.predicted), default=0)
        for subset, misses in list(context.contradicted.items()):
            if misses and (self.keep == 0 or self.keep ** (misses - least) < self.negligible):
                del context.tables[subset], context.contradicted[subset], context.weight[subset]
                context.predicted.discard(subset)

    def votes(self, observation: Observation, action: Hashable) -> tuple[float, float]:
        """The weight of the sets that judge ``action`` at ``observation`` good, and of those that judge it bad."""
        context = self._context(observation, action)
        remembered = context.votes.get((tuple(observation), action))
        if remembered is not None:
            return remembered
        good = bad = 0.0
        readers, weights = self.readers, context.weight
        for subset, table in context.tables.items():
            counts = table.get((readers[subset](observation), action))
            if counts is not None and counts[0] != counts[1]:
                weight = weights[subset]
                if (counts[0] > counts[1]) == (weight > 0):
                    good += abs(weight)
                else:
                    bad += abs(weight)
        context.votes[tuple(observation), action] = good, bad
        return good, bad

    def surviving(self, observation: Observation, action: Hashable = None) -> int:
        """The sets of the observation's context still voting."""
        return len(self._context(observation, action).tables)

    def choose(self, pairs: Sequence[tuple[Observation, Hashable]], guesses: Random) -> int:
        """The index of a pair believed good, or failing any a guess that avoids bad majorities.

        Among those pairs the one furthest along the ordered components is
        taken, by the directions learned; with no direction learned, the widest
        good majority, or any of the guesses.
        """
        if not pairs:
            raise ValueError("there is nothing to choose from")
        tallies = [self.votes(observation, action) for observation, action in pairs]
        believed = [index for index, (good, bad) in enumerate(tallies) if good > bad]
        kept = believed or [index for index, (good, bad) in enumerate(tallies) if bad <= good] or range(len(pairs))
        along = dict.fromkeys(kept, 0.0)
        for component in self.ordered:
            direction = self.direction(component)
            if direction:
                places = {value: place for place, value in enumerate(sorted({pairs[index][0][component]
                                                                             for index in kept}))}
                for index in kept:
                    along[index] += direction * places[pairs[index][0][component]]
        furthest = max(along.values())
        kept = [index for index in kept if along[index] == furthest]
        if believed:
            return max(kept, key=lambda index: (tallies[index][0] - tallies[index][1], -index))
        return guesses.choice(kept)


class _ActionCodes(dict[Hashable, int]):
    """Number shared actions densely in first-seen order."""

    def __missing__(self, action: Hashable) -> int:
        code = len(self)
        self[action] = code
        return code


def _check_readings(rows: np.ndarray) -> None:
    kind = rows.dtype.kind
    if kind not in "iu" or (kind == "i" and rows.size and rows.min() < 0):
        raise ValueError("a coded learner reads non-negative integers")
    # Narrow unsigned types fit in a signed 64-bit reading by construction.
    if kind == "u" and rows.dtype.itemsize >= 8 and rows.size and int(rows.max()) > np.iinfo(np.int64).max:
        raise ValueError("coded readings must fit in signed 64-bit integers")


@lru_cache
def _replay_layout(components: int, largest: int) -> tuple[int, int]:
    """Maximum members per key and number of records per action."""
    members = min(largest, components)
    return members, sum(comb(components, size) for size in range(members + 1))


@lru_cache
def _replay_table_slots(kernel: ModuleType, current: int, used: int, sets: int, rows: int, members: int) -> int:
    return int(kernel.relevance_table_slots(current, used, sets, rows, members))


_RelevanceArguments = ParamSpec("_RelevanceArguments")
_RelevanceResult = TypeVar("_RelevanceResult")


def _relevance_operation(
    operation: Callable[Concatenate["ReplayedRelevance", _RelevanceArguments], _RelevanceResult],
) -> Callable[Concatenate["ReplayedRelevance", _RelevanceArguments], _RelevanceResult]:
    """Keep callbacks outside other operations on the same pending columns."""
    @wraps(operation)
    def run(learner: "ReplayedRelevance", /, *args: _RelevanceArguments.args,
            **kwargs: _RelevanceArguments.kwargs) -> _RelevanceResult:
        if learner._in_operation:
            raise RuntimeError("relevance is already processing another operation")
        learner._in_operation = True
        try:
            return operation(learner, *args, **kwargs)
        finally:
            learner._in_operation = False

    return run


class ReplayedRelevance:
    """``Relevance`` with each action apart and no ordered or context components, counted in Elisa.

    Readings and actions are coded in the order first seen. Judgements wait in a buffer and are counted
    natively (``RelevanceState``) before the next votes: each action has a record per set of components,
    and an open-addressed table holds every class's counts. Its votes equal ``Relevance``'s with ``apart``.
    """

    _JUDGED = 0

    def __init__(self, components: int, *, largest: int, keep: float = 0.0, negligible: float = 1e-9,
                 odds: bool = False, values: dict[Hashable, int] | None = None) -> None:
        """``values`` codes the readings, shared with a caller that judges coded rows (``judge_coded``)."""
        if type(components) is not int or type(largest) is not int or components < 0 or largest < 0:
            raise ValueError("counts of components are non-negative integers")
        if not 0 <= keep < 1 or not 0 < negligible < 1:
            raise ValueError("a contradicted set keeps a share below one, and a negligible share is below one")
        module = native.load("episodes")
        if module is None or not hasattr(module, "relevance_replay"):
            raise RuntimeError("replayed relevance requires a compiled episodes extension with relevance_replay")
        self._native, self.components, self.largest = module, components, largest
        self.keep, self.negligible, self.odds = keep, negligible, odds
        self._member_limit, self._sets = _replay_layout(components, largest)
        self._values: dict[Hashable, int] = {} if values is None else values
        self._actions = _ActionCodes()
        self._judgements = 0
        self._in_operation = False
        self._pending: tuple[array, array, array] = (array("q"), array("q"), array("B"))
        self._projected: tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray] | None = None
        self._records: tuple[np.ndarray, ...] = ()
        self._classes: tuple[np.ndarray, ...] = ()

    @property
    def judgements(self) -> int:
        return self._judgements

    def _record_arrays(self, actions: int) -> tuple[np.ndarray, ...]:
        size = actions * self._sets
        return (np.empty(size, np.uint8), np.empty(size, np.uint8), np.empty(size, np.int64),
                np.empty(size, np.int64), np.empty(size, np.float64))

    def _fresh_records(self, actions: int, previous: tuple[np.ndarray, ...] = ()) -> tuple[np.ndarray, ...]:
        """Copy any published prefix and initialize the new action slots in place."""
        records = self._record_arrays(actions)
        self._native.relevance_expand_records(*records, self.odds, *(previous or ((),) * len(records)))
        return records

    def _fresh_classes(self, slots: int) -> tuple[np.ndarray, ...]:
        return (np.full(slots * (2 + self._member_limit), -1, dtype=np.int64), np.zeros(2 * slots, dtype=np.int64),
                np.zeros(1, dtype=np.int64))

    def _coded(self, observation: Observation) -> list[int]:
        # Check the readings we actually encode, even if a sequence changes during iteration.
        if type(observation) is not tuple:
            observation = tuple(islice(observation, self.components + 1))
        if len(observation) != self.components:
            raise ValueError(f"an observation has {self.components} components")
        return [self._values.setdefault(reading, len(self._values)) for reading in observation]

    @_relevance_operation
    def judge(self, observation: Observation, action: Hashable, good: bool) -> None:
        """Record that ``action`` at ``observation`` is good or bad."""
        self._flush_projection()
        codes, actions, goods = self._pending
        verdict = 1 if good else 0
        row = self._coded(observation)
        previous, known = len(goods), len(self._actions)
        try:
            index = self._actions.setdefault(action, known)
            codes.extend(row)
            actions.append(index)
            goods.append(verdict)
        except BaseException:
            self._rollback(previous, known)
            raise
        self._judgements += 1

    def _rollback(self, previous: int, known: int) -> None:
        """Discard a partially appended judgement or batch and its new action IDs."""
        codes, actions, goods = self._pending
        del codes[previous * self.components:]
        del actions[previous:]
        del goods[previous:]
        while len(self._actions) > known:
            self._actions.popitem()

    @_relevance_operation
    def _append_columns(self, rows: array, actions: np.ndarray, good: np.ndarray,
                        groups: Sequence[Hashable]) -> None:
        """Append Inquiry columns in first-seen group order, taking ownership of fresh rows."""
        if (actions.ndim != 1 or len(rows) != len(actions) * self.components or good.shape != actions.shape
                or rows.typecode != "q" or actions.dtype != np.int64 or good.dtype != np.bool_):
            raise ValueError("expected aligned reading, action and verdict columns")
        self._flush_projection()
        codes, judged, verdicts = self._pending
        previous, known = len(verdicts), len(self._actions)
        try:
            for index in range(known, len(groups)):
                self._actions[groups[index]] = index
            judged.frombytes(memoryview(actions).cast("B"))
            verdicts.frombytes(memoryview(good).cast("B"))
            if previous:
                codes.extend(rows)
            else:
                self._pending = rows, judged, verdicts
        except BaseException:
            self._rollback(previous, known)
            raise
        self._judgements += len(actions)

    @_relevance_operation
    def _retain_projection(self, rows: np.ndarray, actions: np.ndarray, good: np.ndarray,
                           groups: Sequence[Hashable], start: int, selected: np.ndarray) -> None:
        """Borrow the pending replay range from Inquiry's read-only history.

        The new history covers the pending prefix even if its buffers grew.
        """
        if self._pending[2]:
            empty = array("q")
            self._evaluate_columns(empty, empty, np.empty(0))
        pending = start if self._projected is None else start - len(self._projected[1])
        known = len(self._actions)
        try:
            for index in range(known, len(groups)):
                self._actions[groups[index]] = index
        except BaseException:
            while len(self._actions) > known:
                self._actions.popitem()
            raise
        self._projected = rows[pending:], actions[pending:], good[pending:], selected
        self._judgements += len(actions) - start

    def _flush_projection(self) -> None:
        if self._projected is not None:
            empty = array("q")
            self._evaluate_columns(empty, empty, np.empty(0))

    @_relevance_operation
    def judge_coded(self, rows: np.ndarray, actions: Sequence[Hashable], good: Sequence[bool]) -> None:
        """``judge`` for rows already coded by the shared ``values``, one row of components per action."""
        # Replay stores every reading. Subclass reductions can ignore masked
        # entries even though the buffer copied below includes those entries.
        rows = np.asarray(rows)
        count = len(actions)
        if rows.shape != (count, self.components) or len(good) != count:
            raise ValueError(f"each judgement is a coded row of {self.components} components")
        if rows.size:
            _check_readings(rows)
        self._flush_projection()
        codes, judged, goods = self._pending
        coded = self._actions
        previous, known = len(goods), len(coded)
        try:
            if rows.size:
                values = np.ascontiguousarray(rows, dtype=np.int64)
                codes.frombytes(values.data.cast("B"))
            numbered = array("q", [0]) * count
            flags = array("B", [0]) * count
            if not self._native.pack_judgements(tuple(actions), tuple(good), coded, numbered, flags):
                raise ValueError("judgements changed while being coded")
            if previous:
                judged.extend(numbered)
                goods.extend(flags)
            else:
                self._pending = codes, numbered, flags
        except BaseException:
            self._rollback(previous, known)
            raise
        self._judgements += count

    def _reserve(self, rows: int, action_count: int) -> tuple[tuple[np.ndarray, ...], tuple[np.ndarray, ...]]:
        """Keep new storage private until Elisa has checked and initialized it."""
        records, classes = self._records, self._classes
        used = int(classes[2][0]) if classes else 0
        held = len(classes[1]) // 2 if classes else 0
        if 2 * (used + self._sets * rows) > held or not classes:
            slots = _replay_table_slots(self._native, max(64, held), used, self._sets, rows, self._member_limit)
            classes = (np.empty(slots * (2 + self._member_limit), np.int64), np.empty(2 * slots, np.int64),
                       np.empty(1, np.int64))
        if not records:
            # The first native replay initializes every column after validation.
            return self._record_arrays(action_count), classes
        if len(records[0]) < action_count * self._sets:
            records = self._fresh_records(action_count, records)
        return records, classes

    def votes_many(self, pairs: Sequence[tuple[Observation, Hashable]]) -> np.ndarray:
        """For each pair, the weight judging its action good there and the weight judging it bad."""
        if not self._judgements or (not pairs and not self._pending[2] and self._projected is None):
            return np.zeros((len(pairs), 2))
        votes = np.empty((len(pairs), 2))
        self._evaluate(pairs, votes.ravel(), None)
        return votes

    @_relevance_operation
    def _evaluate(self, pairs: Sequence[tuple[Observation, Hashable]], tallies: np.ndarray,
                  guesses: Random | None) -> int | None:
        """Flush pending rows, fill tallies and optionally select an alternative."""
        # Consecutive alternatives often share an immutable observation.
        previous: Observation | None = None
        row: list[int] = []
        readings: list[int] | None = None
        alternatives: list[int] = []
        actions_by_name = self._actions
        unknown = len(actions_by_name)
        for observation, action in pairs:
            if previous is None or observation is not previous:
                if readings is None and alternatives:
                    # Expand the common prefix only when a different row arrives.
                    readings = row * len(alternatives)
                row = self._coded(observation)
                previous = observation if type(observation) is tuple else None
            if readings is not None:
                readings.extend(row)
            alternatives.append(actions_by_name.get(action, unknown))
        shared = readings is None and bool(alternatives)
        queries = array("q", row if readings is None else readings)
        asked = array("q", alternatives)
        return self._evaluate_columns(queries, asked, tallies, shared=shared, guesses=guesses)

    @_relevance_operation
    def _votes_indexed(self, rows: np.ndarray, actions: np.ndarray) -> np.ndarray:
        """Query already-coded columns in this learner's action numbering."""
        if not self._judgements or (not len(actions) and not self._pending[2] and self._projected is None):
            return np.zeros((len(actions), 2))
        votes = np.empty((len(actions), 2))
        try:
            self._evaluate_columns(rows.ravel(), np.ascontiguousarray(actions), votes.ravel())
        except self._native.EpisodeError as error:
            raise ValueError("invalid coded relevance query") from error
        return votes

    def _evaluate_columns(self, queries: array | np.ndarray, asked: array | np.ndarray, tallies: np.ndarray,
                          *, shared: bool = False, guesses: Random | None = None) -> int | None:
        codes, actions, goods = self._pending
        settings = (self.components, self._member_limit, float(self.keep), float(self.negligible), bool(self.odds))
        count = None
        if self._projected is not None:
            rows, actions, verdicts, selected = self._projected
            records, classes = self._reserve(len(actions), len(self._actions))
            old = self._classes if self._classes and classes is not self._classes else (array("q"),) * 3
            status = self._native.relevance_projected_replay(
                *old, *records, *classes, *settings, rows.ravel(), actions, verdicts.view(np.uint8),
                rows.shape[1], selected, queries, asked, tallies, not self._classes, shared,
            )
            if status != self._JUDGED:
                raise RuntimeError(f"reserved relevance storage rejected with status {status}")
            self._records, self._classes = records, classes
            self._projected = None
        elif goods:
            records, classes = self._reserve(len(goods), len(self._actions))
            batch = (*records, *classes, *settings, codes, actions, goods, queries, asked, tallies)
            if self._classes and classes is not self._classes:
                status = self._native.relevance_grow_replay(*self._classes, *batch, shared)
            elif guesses is not None:
                count = self._native.relevance_replay_choice(*batch, not self._classes, shared)
                status = self._JUDGED
            else:
                status = self._native.relevance_replay(*batch, not self._classes, shared)
            if status != self._JUDGED:
                raise RuntimeError(f"reserved relevance storage rejected with status {status}")
            self._records, self._classes = records, classes
            del codes[:], actions[:], goods[:]
        else:
            self._native.relevance_votes(*self._records, *self._classes, *settings, queries, asked, tallies, shared)
        if guesses is None:
            return None
        if count is None:
            count = self._native.relevance_options(tallies, asked)
        return asked[0] if not count else guesses.choice(memoryview(asked)[:count])

    def votes(self, observation: Observation, action: Hashable) -> tuple[float, float]:
        """The weight of the sets that judge ``action`` at ``observation`` good, and of those that judge it bad."""
        good, bad = self.votes_many([(observation, action)])[0]
        return float(good), float(bad)

    def choose(self, pairs: Sequence[tuple[Observation, Hashable]], guesses: Random) -> int:
        """The index of a pair believed good, the widest majority first; failing any, a guess avoiding bad ones."""
        if not pairs:
            raise ValueError("there is nothing to choose from")
        if not self._judgements:
            return guesses.choice(range(len(pairs)))
        selected = self._evaluate(pairs, np.empty(2 * len(pairs)), guesses)
        assert selected is not None
        return selected


class RelevanceReplayWorkspace:
    """Reuse one native class table and record set across independent replay calls.

    A different layout replaces the storage. Results own their arrays, and
    calls sharing one workspace serialize access to its scratch buffers.
    """

    def __init__(self) -> None:
        self._lock = Lock()
        self._cache: tuple[tuple[object, ...], ModuleType, tuple[object, ...]] | None = None


def replay_histories(rows: np.ndarray, actions: np.ndarray, good: np.ndarray, queries: np.ndarray,
                     asked: np.ndarray, *, action_count: int, largest: int, keep: float = 0.0,
                     negligible: float = 1e-9, odds: bool = False, choice_seeds: np.ndarray | None = None,
                     workspace: RelevanceReplayWorkspace | None = None) -> np.ndarray:
    """Judge independent coded histories and return good/bad weights per question.

    Supply int64 rows shaped (histories, steps, components), int64 actions
    and boolean verdicts shaped (histories, steps). Each history uses its own
    action IDs from zero to action_count - 1. Unknown query actions get zero
    votes. Supply int64 asked IDs shaped (histories, questions) and int64
    queries with one observation per question or one per history. Inputs
    are borrowed for the call. The default result has shape (histories, questions, 2).

    With one int64 choice seed per history, return one selected question
    index per history instead. Tied positive margins favor the first question.
    Fallback guesses use the native inquiry loop's SplitMix64 draw.
    Pass a workspace to retain storage between calls with the same layout.
    """
    if type(action_count) is not int or action_count < 0:
        raise ValueError("action_count must be a nonnegative integer")
    rows, actions, good, queries, asked = map(np.asarray, (rows, actions, good, queries, asked))
    if rows.ndim != 3 or not rows.shape[0] or rows.shape[:2] != actions.shape or good.shape != actions.shape:
        raise ValueError("expected one action and verdict per row in each history")
    histories, steps, width = rows.shape
    if asked.ndim != 2 or asked.shape[0] != histories:
        raise ValueError("expected one sequence of questions per history")
    shared = queries.shape == (histories, width)
    if not shared and queries.shape != (*asked.shape, width):
        raise ValueError("expected one observation per history or per question")
    if good.dtype != np.bool_ or any(column.dtype != np.int64 for column in (rows, actions, queries, asked)):
        raise TypeError("expected int64 codes and boolean verdicts")
    choices = None
    if choice_seeds is not None:
        seeds = np.asarray(choice_seeds)
        if not asked.shape[1] or seeds.shape != (histories,):
            raise ValueError("selection requires questions and one seed per history")
        if seeds.dtype != np.int64:
            raise TypeError("expected int64 choice seeds")
        choices = seeds.copy()
    if type(largest) is not int or largest < 0:
        raise ValueError("counts of components are non-negative integers")
    if not 0 <= keep < 1 or not 0 < negligible < 1:
        raise ValueError("a contradicted set keeps a share below one, and a negligible share is below one")
    keep, negligible, odds = float(keep), float(negligible), bool(odds)
    votes = np.empty((*asked.shape, 2) if choices is None else (asked.shape[1], 2), dtype=np.float64)
    inputs = (rows.ravel(), actions.ravel(), good.view(np.uint8).ravel(), queries.ravel(), asked.ravel(), votes.ravel())
    key = width, largest, steps, action_count
    with workspace._lock if workspace is not None else nullcontext():
        cached = workspace._cache if workspace is not None else None
        if cached is None or cached[0] != key:
            learner = ReplayedRelevance(width, largest=largest, keep=keep, negligible=negligible, odds=odds)
            records, classes = learner._reserve(steps, action_count)
            kernel, state = learner._native, (*records, *classes, width, learner._member_limit)
            if workspace is not None:
                workspace._cache = key, kernel, state
        else:
            _, kernel, state = cached
        batch = (*state, keep, negligible, odds, *inputs)
        try:
            if choices is None:
                status = kernel.relevance_replay(*batch, True, shared, histories)
            else:
                status = kernel.relevance_choices(*batch, choices, shared)
        except kernel.EpisodeError as error:
            raise ValueError("invalid coded replay history") from error
    if status != ReplayedRelevance._JUDGED:
        raise ValueError("judged action outside the reserved action range")
    return votes if choices is None else choices
