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

from collections.abc import Hashable, Iterable, Sequence
from itertools import pairwise
from random import Random
from types import ModuleType
from typing import Any

import numpy as np

from nca import native
from nca.held import Held

Observation = Sequence[Hashable]
Judgement = tuple[tuple[Hashable, ...], Hashable, bool]


def _nothing(_: Observation) -> Hashable:
    """Named by learners saved before their state was native, and not used otherwise."""
    return ()


class _Context:
    """What a learner saved before its state was native kept of a context. Its judgements tell the same."""


class _ActionCodes(dict[Hashable, int]):
    """Number shared actions densely in first-seen order."""

    def __missing__(self, action: Hashable) -> int:
        code = len(self)
        self[action] = code
        return code


class SelfCodes(dict[Hashable, int]):
    """Codes for readings that are already non-negative integers: each reading is its own code."""

    def __missing__(self, reading: Hashable) -> int:
        if type(reading) is not int or reading < 0:
            raise ValueError(f"a coded learner reads non-negative integers, not {reading!r}")
        return reading

    def setdefault(self, reading: Hashable, default: int | None = None) -> int:
        return self[reading]

    def get(self, reading: Hashable, default: Any = None) -> Any:
        return reading if type(reading) is int and reading >= 0 else default


class Relevance(Held,
                settled=("always", "apart", "components", "keep", "largest", "negligible", "odds", "ordered"),
                decided=("direction", "votes")):
    """Judged actions, carried to every observation that agrees on a set of components, weighted by its record.

    The judgements, the sets and all that is counted live in a native learner. This class numbers the caller's
    readings and actions in the order they are first judged, and compares the values of ordered components, which only
    the caller's objects can tell.
    """

    def __init__(self, components: int, *, largest: int, always: Sequence[int] = (), keep: float = 0.0,
                 negligible: float = 1e-9, ordered: Sequence[int] = (), apart: bool = False,
                 odds: bool = False, coded: bool = False) -> None:
        """``components`` per observation, sets of at most ``largest`` of them, ``always`` read as the context.

        The values of the ``ordered`` components can be compared with one another.

        With ``coded``, readings and actions are non-negative integers, each its own code: rows of them may then be
        judged and asked about as arrays (``judge_rows``, ``votes_rows``) with nothing to translate.
        """
        if type(components) is not int or type(largest) is not int or components < 0 or largest < 0:
            raise ValueError("counts of components are non-negative integers")
        if any(index not in range(components) for index in always) or len(set(always)) != len(always):
            raise ValueError("the context components are distinct components")
        if any(index not in range(components) for index in ordered) or len(set(ordered)) != len(ordered):
            raise ValueError("the ordered components are distinct components")
        if not 0 <= keep < 1 or not 0 < negligible < 1:
            raise ValueError("a contradicted set keeps a share below one, and a negligible share is below one")
        self.components, self.largest, self.always, self.ordered = components, largest, tuple(always), tuple(ordered)
        self.keep, self.negligible, self.apart, self.odds = keep, negligible, apart, odds
        self._names: dict[Hashable, int] = SelfCodes() if coded else _ActionCodes()
        self._numbers: dict[Hashable, int] = SelfCodes() if coded else _ActionCodes()
        kernel = native.required("relevance")
        self._take(kernel, kernel.create(components, largest, float(keep), float(negligible), bool(odds), bool(apart),
                                         self.always, self.ordered, 0))

    def _take(self, kernel: ModuleType, learner: Any) -> None:
        self._kernel, self._learner = kernel, learner
        self._directions: list[float] = kernel.directions(learner)

    def __getstate__(self) -> dict[str, Any]:
        """What is saved: the learner as bytes, and the caller's names for its codes."""
        kept = {name: value for name, value in self.__dict__.items() if name not in ("_kernel", "_learner", "_directions")}
        return kept | {"_names": dict(self._names), "_numbers": dict(self._numbers), "coded": self.coded,
                       "learner": bytes(self._kernel.saved(self._learner))}

    def __setstate__(self, state: dict[str, Any]) -> None:
        if "learner" not in state:
            self._resume(state)
            return
        image, coded = state.pop("learner"), state.pop("coded", False)
        self.__dict__.update(state)
        self._names, self._numbers = ((SelfCodes(), SelfCodes()) if coded else
                                      (_ActionCodes(state["_names"]), _ActionCodes(state["_numbers"])))
        kernel = native.required("relevance")
        try:
            self._take(kernel, kernel.resumed(image))
        except kernel.SavedLearnerError as error:
            raise ValueError("the saved learner is damaged") from error

    def _resume(self, state: dict[str, Any]) -> None:
        """Take up a learner saved before its state was native, from its judgements and what it held of directions."""
        Relevance.__init__(self, state["components"], largest=state["largest"], always=state["always"],
                           keep=state["keep"], negligible=state["negligible"], ordered=state["ordered"],
                           apart=state.get("apart", False), odds=state.get("odds", False))
        self._judge(state["history"])
        against = [state["_against"][index, larger] for index in self.ordered for larger in (True, False)]
        self._kernel.restore(self._learner, against, state["preferences"])
        self._directions = self._kernel.directions(self._learner)

    @property
    def coded(self) -> bool:
        """Whether readings and actions are their own codes."""
        return isinstance(self._names, SelfCodes)

    @property
    def family(self) -> tuple[tuple[int, ...], ...]:
        """The sets of components that are weighed, by size and then in order."""
        sets = self._kernel.family(self._learner)
        return tuple(tuple(sets["members"][start:stop]) for start, stop in pairwise(sets["ends"]))

    @property
    def preferences(self) -> int:
        """How often a teacher's choice of one candidate over others was recorded."""
        return int(self._kernel.taught(self._learner)["preferences"])

    @property
    def judgements(self) -> int:
        """Verdicts and preferences recorded so far."""
        return sum(self._kernel.taught(self._learner).values())

    @property
    def history(self) -> list[Judgement]:
        """The verdicts in order, equal readings and actions as they were first named. A copy: adding to it changes nothing here."""
        rows = self._kernel.judged(self._learner)
        readings, actions = rows["codes"], rows["actions"]
        if not self.coded:
            names, labels = list(self._names), list(self._numbers)
            readings, actions = [names[code] for code in readings], [labels[number] for number in actions]
        return [(tuple(readings[place * self.components:(place + 1) * self.components]), action, bool(good))
                for place, (action, good) in enumerate(zip(actions, rows["good"], strict=True))]

    def _asked(self, pairs: Iterable[tuple[Observation, Hashable]]) -> tuple[list[int], list[int]]:
        """The codes of each pair, -1 where a reading or an action was never judged."""
        codes: list[int] = []
        actions: list[int] = []
        for observation, action in pairs:
            codes.extend(self._names.get(reading, -1) for reading in self._whole(observation))
            actions.append(self._numbers.get(action, -1))
        return codes, actions

    def _whole(self, observation: Observation) -> Observation:
        # What is counted is what is read, also of a sequence that tells another length.
        readings = tuple(observation)
        if len(readings) != self.components:
            raise ValueError(f"an observation has {self.components} components")
        return readings

    def _judge(self, judged: Sequence[Judgement]) -> None:
        codes = [self._names[reading] for observation, _, _ in judged for reading in self._whole(observation)]
        actions = [self._numbers[action] for _, action, _ in judged]
        self._kernel.judge(self._learner, codes, actions, bytes(bool(good) for _, _, good in judged))

    def judge(self, observation: Observation, action: Hashable, good: bool) -> None:
        """Record that ``action`` at ``observation`` is good or bad, counting it against every set it contradicts.

        Unless the sets vote by their odds, a set is dropped once its weight is a negligible share of the best
        set's among those that have predicted. A set that has never predicted, as one
        over components whose values never recur, is contradicted by nothing and
        votes on nothing; it is not a measure of the others.
        """
        self._judge([(observation, action, good)])

    def judge_rows(self, rows: np.ndarray, actions: np.ndarray, good: np.ndarray) -> None:
        """``judge`` for each of many coded judgements in order: a row of readings, an int64 action and a boolean verdict."""
        codes, actions, good = self._columns(rows, actions), np.ascontiguousarray(actions), np.asarray(good)
        if good.shape != actions.shape or good.dtype != np.bool_:
            raise ValueError("each judgement has a boolean verdict")
        try:
            self._kernel.judge(self._learner, codes, actions, np.ascontiguousarray(good).view(np.uint8))
        except self._kernel.EpisodeError as error:
            raise ValueError("a judgement has a non-negative action and a non-negative code for each component") from error

    def votes_rows(self, rows: np.ndarray, actions: np.ndarray) -> np.ndarray:
        """``votes`` for each of many coded questions: a row of readings and an int64 action."""
        codes, tallies = self._columns(rows, actions), np.empty((len(actions), 2))
        self._kernel.votes_into(self._learner, codes, np.ascontiguousarray(actions), tallies.ravel())
        return tallies

    def _columns(self, rows: np.ndarray, actions: np.ndarray) -> np.ndarray:
        if not self.coded:
            raise ValueError("only a coded learner is given rows of readings")
        codes = _coded_rows(rows, self.components)
        if np.asarray(actions).dtype != np.int64 or np.shape(actions) != (len(codes),):
            raise ValueError("each row of readings has an int64 action")
        return codes.ravel()

    def votes(self, observation: Observation, action: Hashable) -> tuple[float, float]:
        """The weight of the sets that judge ``action`` at ``observation`` good, and of those that judge it bad."""
        good, bad = self._kernel.votes(self._learner, *self._asked([(observation, action)]))
        return good, bad

    def prefer(self, better: Observation, others: Sequence[Observation], action: Hashable) -> None:
        """Record that the teacher chose ``action`` at ``better`` over it at each of ``others``.

        Each direction of an ordered component loses the share of the others,
        among those not believed bad that differ from ``better`` on the
        component, that it would have ranked above the teacher's choice.
        """
        rivals = [others[place] for place in self._kernel.rivals(self._learner, *self._asked((other, action) for other in others))]
        self._kernel.prefer(self._learner, [1 if other[index] > better[index] else -1 if other[index] < better[index] else 0
                                            for other in rivals for index in self.ordered])
        self._directions = self._kernel.directions(self._learner)

    def direction(self, index: int) -> float:
        """The weight that larger values of an ordered component are preferred, minus the weight that smaller are."""
        return dict(zip(self.ordered, self._directions, strict=True))[index]

    def surviving(self, observation: Observation, action: Hashable = None) -> int:
        """The sets of the observation's context still voting."""
        codes, actions = self._asked([(observation, action)])
        return self._kernel.surviving(self._learner, codes, actions[0])

    def choose(self, pairs: Sequence[tuple[Observation, Hashable]], guesses: Random) -> int:
        """The index of a pair believed good, or failing any a guess that avoids bad majorities.

        Among those pairs the one furthest along the ordered components is
        taken, by the directions learned; with no direction learned, the widest
        good majority, or any of the guesses.
        """
        if not pairs:
            raise ValueError("there is nothing to choose from")
        guessed, *places = self._kernel.choices(self._learner, *self._asked(pairs), self._ranks(pairs))
        return guesses.choice(places) if guessed else places[0]

    def _ranks(self, pairs: Sequence[tuple[Observation, Hashable]]) -> list[int]:
        """The rank of each pair's value on each ordered component, or nothing where no direction is learned."""
        if not any(self._directions):
            return []
        orders = [{value: place for place, value in enumerate(sorted({observation[index] for observation, _ in pairs}))}
                  if towards else {} for index, towards in zip(self.ordered, self._directions, strict=True)]
        return [order.get(observation[index], 0) for observation, _ in pairs
                for index, order in zip(self.ordered, orders, strict=True)]


def _coded_rows(rows: np.ndarray, width: int) -> np.ndarray:
    """A copy of rows of codes. A code beyond the range of int64 is below zero there, and refused like any other."""
    rows = np.asarray(rows)
    if rows.ndim != 2 or rows.shape[1] != width:
        raise ValueError(f"coded judgements and questions are rows of {width} readings")
    codes = np.array(rows, dtype=np.int64, order="C") if rows.dtype.kind in "iu" else None
    if codes is None or (codes.size and codes.min() < 0):
        raise ValueError("a coded learner reads non-negative integers")
    return codes


class RelevanceReplayWorkspace:
    """The native memory of independent replays, kept from one call to the next that weighs the same way."""

    def __init__(self) -> None:
        self._replay: tuple[tuple[int, int, float, float, bool], Any] | None = None

    def _for(self, *rule: Any) -> Any:
        if self._replay is None or self._replay[0] != rule:
            self._replay = rule, native.required("relevance").replay(*rule)
        return self._replay[1]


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
    if any(type(count) is not int or count < 0 for count in (action_count, largest)):
        raise ValueError("counts of actions and components are non-negative integers")
    if not 0 <= keep < 1 or not 0 < negligible < 1:
        raise ValueError("a contradicted set keeps a share below one, and a negligible share is below one")
    rows, actions, good, queries, asked = map(np.asarray, (rows, actions, good, queries, asked))
    if rows.ndim != 3 or not rows.shape[0] or rows.shape[:2] != actions.shape or good.shape != actions.shape:
        raise ValueError("expected one action and verdict per row in each history")
    histories, _, width = rows.shape
    if asked.ndim != 2 or asked.shape[0] != histories:
        raise ValueError("expected one sequence of questions per history")
    if queries.shape not in ((histories, width), (*asked.shape, width)):
        raise ValueError("expected one observation per history or per question")
    if good.dtype != np.bool_ or any(column.dtype != np.int64 for column in (rows, actions, queries, asked)):
        raise TypeError("expected int64 codes and boolean verdicts")
    if choice_seeds is None:
        answers = np.empty((*asked.shape, 2))
    else:
        answers = np.array(choice_seeds)
        if not asked.shape[1] or answers.shape != (histories,):
            raise ValueError("selection requires questions and one seed per history")
        if answers.dtype != np.int64:
            raise TypeError("expected int64 choice seeds")
    kernel = native.required("relevance")
    replay = (workspace or RelevanceReplayWorkspace())._for(width, largest, float(keep), float(negligible), bool(odds))
    answer = kernel.replayed_votes if choice_seeds is None else kernel.replayed_choices
    try:
        answer(replay, histories, action_count, rows.ravel(), actions.ravel(), good.view(np.uint8).ravel(), queries.ravel(),
               asked.ravel(), answers.ravel())
    except kernel.EpisodeError as error:
        raise ValueError("a history has a reading below zero or an action outside the action range") from error
    return answers
