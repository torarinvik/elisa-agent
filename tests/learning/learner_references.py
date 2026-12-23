"""The learners of THEORY §51, §53, §54 and §62 as plain Python over dictionaries and NumPy counts, which the native ones are
compared with. Each works out everything afresh, so nothing here is quick."""

from collections.abc import Callable, Hashable, Iterable, Sequence
from itertools import combinations
from math import log
from operator import itemgetter
from random import Random
from typing import Any

import numpy as np

from nca.learning.state_machine import Machine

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


class ReferenceRelevance:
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


def _alone(codes: np.ndarray, good: np.ndarray, price: float) -> np.ndarray:
    """The cost of explaining judgements by each probe alone."""
    values, probes = int(codes.max(initial=0)) + 1, codes.shape[1]
    keys = codes + np.arange(probes) * values
    counts = [np.bincount(keys[verdict].ravel(), minlength=probes * values).reshape(probes, values)
              for verdict in (good, ~good)]
    return np.minimum(*counts).sum(axis=1) + price * np.count_nonzero(counts[0] + counts[1], axis=1)


class ReferenceInquiry:
    """``Inquiry``, its searches written as the theory states them."""

    def __init__(self, probes: Sequence[Hashable], read: Callable[[Any, Hashable], Hashable], *, largest: int,
                 keep: float = 0.0, price: float = 1.0, limit: int | None = None, shortlist: int | None = None,
                 turns: Iterable[Sequence[int]] = (), sheds: bool = False, alike: bool = False, steady: bool = False,
                 pairs: bool = False, coarsest: bool = False, odds: bool = False) -> None:
        self.probes, self.read, self.largest, self.keep, self.price = tuple(probes), read, largest, keep, price
        self.limit, self.shortlist, self.sheds, self.alike, self.steady = limit, shortlist, sheds, alike, steady
        self.pairs, self.coarsest, self.odds = pairs, coarsest, odds
        still = tuple(range(len(self.probes)))
        self.turns = (still, *(tuple(turn) for turn in turns if tuple(turn) != still))
        self.cases: list[tuple[tuple[Hashable, ...], Hashable, bool]] = []
        self.codes: list[list[int]] = []
        self.names: dict[Hashable, int] = {}
        self.view: list[int] = []
        self.frames: dict[Hashable, tuple[Hashable, int]] = {}
        self.same: dict[Hashable, tuple[int, ...]] = {}
        self.pivot: dict[Hashable, int] = {}
        self.relevance = self._relearned()

    def frame(self, action: Hashable) -> tuple[Hashable, int]:
        return self.frames.get(action, (action, 0))

    def _images(self, action: Hashable) -> list[tuple[int, ...]]:
        group, turn = self.frame(action)
        through, places = self.turns[turn], (0, *self.same.get(group, ()))
        told = [self.turns[place][self.pivot[group]] for place in places] if group in self.pivot else []
        return [tuple(through[self.turns[place][index]] for index in (*told, *self.view)) for place in places]

    def _coded(self, reading: Hashable) -> int:
        return self.names.setdefault(reading, len(self.names))

    def observe(self, situation: Any, action: Hashable) -> tuple[Hashable, ...]:
        images = self._images(action)
        readings = {index: self.read(situation, self.probes[index]) for index in dict.fromkeys(sum(images, ()))}
        first = (images[0] if len(images) == 1 else
                 min(images, key=lambda image: [self._coded(readings[index]) for index in image]))
        return tuple(readings[index] for index in first[len(first) - len(self.view):])

    def votes(self, situation: Any, action: Hashable) -> tuple[float, float]:
        seen = self.observe(situation, action)
        for reading in seen:
            self._coded(reading)
        return self.relevance.votes(seen, self.frame(action)[0])

    def choose(self, pairs: Sequence[tuple[Any, Hashable]], guesses: Random) -> int:
        seen = [(self.observe(situation, action), self.frame(action)[0]) for situation, action in pairs]
        for observation, _ in seen:
            for reading in observation:
                self._coded(reading)
        return self.relevance.choose(seen, guesses)

    def judge(self, situation: Any, action: Hashable, good: bool) -> None:
        readings = tuple(self.read(situation, probe) for probe in self.probes)
        self.cases.append((readings, action, good))
        self.codes.append([self._coded(reading) for reading in readings])
        turned = len(self.turns) > 1 and self._changed("frames", self._joined())
        turned = (len(self.turns) > 1 and self.alike and self._changed("same", self._likenesses())) or turned
        self.pivot = self._pivots() if self.same or self.pivot else {}
        if turned and self.sheds:
            self.view = self._shed()
        if self.largest >= 1:
            self.view = self._grown()
        self.relevance = self._relearned()

    def _changed(self, name: str, value: Any) -> bool:
        changed = getattr(self, name) != value
        setattr(self, name, value)
        return changed

    def _relearned(self) -> ReferenceRelevance:
        learner = ReferenceRelevance(len(self.view), largest=self.largest, keep=self.keep, odds=self.odds, apart=True)
        for (readings, action, good), codes in zip(self.cases, self.codes, strict=True):
            first = min(self._images(action), key=lambda image: [codes[index] for index in image])
            learner.judge(tuple(readings[index] for index in first[len(first) - len(self.view):]),
                          self.frame(action)[0], good)
        return learner

    def _columns(self) -> tuple[np.ndarray, np.ndarray, np.ndarray, list[Hashable]]:
        """The judgements through their actions' turns, each shared action numbered."""
        framed = [self.frame(action) for _, action, _ in self.cases]
        groups = list(dict.fromkeys(group for group, _ in framed))
        codes = np.array([[row[place] for place in self.turns[turn]] for row, (_, turn) in zip(self.codes, framed, strict=True)],
                         dtype=np.int64).reshape(len(framed), len(self.probes))
        return codes, np.array([groups.index(group) for group, _ in framed]), np.array(
            [good for *_, good in self.cases], dtype=bool), groups

    def _imaged(self, codes: np.ndarray, same: Sequence[int], pivot: int | None) -> np.ndarray:
        """Each row in the alike image that reads first."""
        turns = np.array(self.turns, dtype=np.int64)[[0, *same]]
        order = [*([] if pivot is None else turns[:, pivot]), *self.view]
        return np.array([row[min(turns, key=lambda turn: row[turn[order]].tolist())] for row in codes]).reshape(codes.shape)

    def _shared(self) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        codes, actions, good, groups = self._columns()
        for kind, group in enumerate(groups):
            if group in self.same:
                codes[actions == kind] = self._imaged(codes[actions == kind], self.same[group], self.pivot.get(group))
        return codes, actions, good

    def _single(self, codes: np.ndarray, good: np.ndarray) -> float:
        """The least cost of explaining judgements by one probe or by none."""
        return min(float(_alone(codes, good, self.price).min()), min(good.sum(), (~good).sum()) + self.price)

    def _costs(self, largest: int, view: Sequence[int], codes: np.ndarray, actions: np.ndarray,
               good: np.ndarray) -> tuple[float, np.ndarray]:
        """Each action's least cost over sets of at most ``largest``, summed: within ``view``, and with each probe."""
        values, probes, kinds = int(codes.max()) + 1, codes.shape[1], int(actions.max()) + 1
        least, offers = np.full(kinds, np.inf), np.full((probes, kinds), np.inf)
        for size in range(min(largest, len(view) + 1)):
            for subset in combinations(view, size):
                _, classes = np.unique(codes[:, subset], axis=0, return_inverse=True)
                classes = classes.reshape(-1) * kinds + actions
                span = (int(classes.max()) // kinds + 1) * kinds
                if not size:
                    counts = [np.bincount(actions[verdict], minlength=kinds) for verdict in (good, ~good)]
                    least = np.minimum(*counts) + self.price * (counts[0] + counts[1] > 0)
                keys = classes[:, None] + span * codes + np.arange(probes) * (span * values)
                counts = [np.bincount(keys[verdict].ravel(), minlength=probes * span * values)
                          .reshape(probes, values, span // kinds, kinds) for verdict in (good, ~good)]
                offers = np.minimum(offers, np.minimum(*counts).sum(axis=(1, 2))
                                    + self.price * np.count_nonzero(counts[0] + counts[1], axis=(1, 2)))
        least = np.minimum(least, offers[list(view)].min(axis=0, initial=np.inf))
        return float(least.sum()), np.minimum(offers, least).sum(axis=1)

    def _offers(self, view: list[int]) -> tuple[float, np.ndarray]:
        """The cost ``view`` leaves and what each further probe would leave, a shortlist's counted exactly."""
        codes, actions, good = self._shared()
        if self.shortlist is None or self.largest <= 2 or codes.shape[1] <= self.shortlist + len(view):
            least, offers = self._costs(self.largest, view, codes, actions, good)
        else:
            _, rough = self._costs(2, view, codes, actions, good)
            rough[view] = np.inf
            listed = np.array([*view, *np.argsort(rough, kind="stable")[:self.shortlist]])
            least, exact = self._costs(self.largest, range(len(view)), codes[:, listed], actions, good)
            offers = np.full(codes.shape[1], np.inf)
            offers[listed] = exact
        offers[view] = np.inf
        return least, offers

    def _grown(self) -> list[int]:
        view, codes = list(self.view), self._shared()[0]
        while len(view) < len(self.probes) and (self.limit is None or len(view) < self.limit):
            current, offers = self._offers(view)
            best = int(offers.argmin())
            if offers[best] < current:
                if self.coarsest:
                    best = min(np.flatnonzero(offers <= offers[best] + 1e-9).tolist(),
                               key=lambda index: len(np.unique(codes[:, index])))
                view.append(best)
                continue
            found, least = None, current
            for first in range(len(self.probes)) if self.pairs else ():
                if first not in view and len(view) + 2 <= len(self.probes):
                    widened = self._offers([*view, first])[1]
                    if widened.min() < least:
                        least, found = float(widened.min()), (first, int(widened.argmin()))
            if found is None:
                break
            view.extend(found)
        return view

    def _shed(self) -> list[int]:
        """Only the probes of each action's cheapest set of the view; among equals the smallest, then the first."""
        codes, actions, good = self._shared()
        kinds = int(actions.max()) + 1
        least, kept = np.full(kinds, np.inf), [()] * kinds
        for size in range(min(self.largest, len(self.view)) + 1):
            for subset in combinations(self.view, size):
                _, classes = np.unique(codes[:, subset], axis=0, return_inverse=True)
                keys = classes.reshape(-1) * kinds + actions
                counts = [np.bincount(keys[verdict], minlength=(int(keys.max()) // kinds + 1) * kinds)
                          .reshape(-1, kinds) for verdict in (good, ~good)]
                costs = np.minimum(*counts).sum(axis=0) + self.price * np.count_nonzero(counts[0] + counts[1], axis=0)
                for kind in np.flatnonzero(costs < least):
                    least[kind], kept[kind] = costs[kind], subset
        used = {index for subset in kept for index in subset}
        return [index for index in self.view if index in used]

    def _joined(self) -> dict[Hashable, tuple[Hashable, int]]:
        """Each action joined to an earlier one under the turn that explains the two most cheaply together."""
        raw, good = np.array(self.codes), np.array([good for *_, good in self.cases], dtype=bool)
        labels, turns = [action for _, action, _ in self.cases], np.array(self.turns)
        frames: dict[Hashable, tuple[Hashable, int]] = {}
        groups: dict[Hashable, tuple[np.ndarray, np.ndarray, float]] = {}
        for action in dict.fromkeys(labels):
            rows = np.array([label == action for label in labels])
            mine, verdicts = raw[rows], good[rows]
            alone = self._single(mine, verdicts)
            offers = [(apart + alone - self._single(np.vstack((codes, mine[:, turns[place]])),
                                                    np.concatenate((others, verdicts))),
                       (len(others) + len(verdicts)) ** 0.5 if self.alike or self.steady else 0.0, other, place)
                      for other, (codes, others, apart) in groups.items() for place in range(len(turns))]
            group, turn = action, 0
            if offers:
                best = max(offers, key=itemgetter(0))
                held = self.frames.get(action)
                stays = (offer for offer in offers if offer[2:] == held and offer[0] >= best[0] - offer[1])
                gain, weight, *joined = next(stays, best)
                if gain > -weight:
                    group, turn = joined
            frames[action] = group, turn
            if group != action:
                mine = np.vstack((groups[group][0], mine[:, turns[turn]]))
                verdicts = np.concatenate((groups[group][1], verdicts))
                alone = self._single(mine, verdicts)
            groups[group] = mine, verdicts, alone
        return frames

    def _likenesses(self) -> dict[Hashable, tuple[int, ...]]:
        """The turns whose copies of an action's judgements cost no more with them than chance allows."""
        codes, actions, good, groups = self._columns()
        found = {}
        for kind, group in enumerate(groups):
            mine, verdicts = codes[actions == kind], good[actions == kind]
            most = 2 * self._single(mine, verdicts) + len(verdicts) ** 0.5
            found[group] = tuple(place for place in range(1, len(self.turns)) if self._single(
                np.vstack((mine, mine[:, self.turns[place]])), np.tile(verdicts, 2)) < most)
        return {group: same for group, same in found.items() if same}

    def _pivots(self) -> dict[Hashable, int]:
        """The probe that tells the alike images apart and leaves the judgements cheapest to explain by one probe."""
        codes, actions, good, groups = self._columns()
        pivots: dict[Hashable, int] = {}
        for kind, group in enumerate(groups):
            if group in self.same:
                mine, verdicts = codes[actions == kind], good[actions == kind]
                best = self.pivot.get(group)
                least = self._single(self._imaged(mine, self.same[group], best), verdicts)
                ranked = (range(len(self.probes)) if self.shortlist is None else
                          np.argsort(_alone(mine, verdicts, self.price), kind="stable")[:self.shortlist].tolist())
                for pivot in ranked:
                    offer = self._single(self._imaged(mine, self.same[group], pivot), verdicts)
                    if offer < least:
                        least, best = offer, pivot
                if best is not None:
                    pivots[group] = best
        return pivots


def reference_composed(paid: Sequence[tuple[tuple[Hashable, ...], Any]], refused: Sequence[tuple[tuple[Hashable, ...], Any]] = (), *,
             budget: int = 20000) -> Machine | None:
    """The machine ``nca.learning.state_machine.composed`` finds, by trying the moves in turn (§62)."""
    answers = list(dict.fromkeys(answer for _, answer in paid))
    state = {answer: index + 1 for index, answer in enumerate(answers)}
    cases = sorted(((tuple(word), state[answer]) for word, answer in paid), key=lambda case: len(case[0]))
    barred = [(tuple(word), state[answer]) for word, answer in refused if answer in state]
    table: dict[tuple[int, Hashable], int] = {}
    left = [budget]

    def open_move() -> tuple[tuple[int, Hashable], list[int]] | bool:
        for word, answer in cases:
            current = 0
            for place, symbol in enumerate(word):
                if (current, symbol) not in table:
                    last = place == len(word) - 1
                    return (current, symbol), [answer] if last else sorted(state.values(), key=lambda s: s != current)
                current = table[current, symbol]
            if current != answer:
                return False
        for word, answer in barred:
            current = 0
            for symbol in word:
                current = table.get((current, symbol), -1)
                if current < 0:
                    break
            if current == answer:
                return False
        return True

    def fits() -> bool:
        left[0] -= 1
        if left[0] < 0:
            return False
        met = open_move()
        if isinstance(met, bool):
            return met
        key, moves = met
        for move in moves:
            table[key] = move
            if fits():
                return True
            del table[key]
        return False

    return Machine(dict(table), (None, *answers)) if fits() else None


class _Exhausted(Exception):
    """A query or state limit was reached, or the answers contradict each other."""


def reference_learned(query: Callable[[tuple[Hashable, ...]], Any], alphabet: Sequence[Hashable], sample: Sequence[tuple[tuple[Hashable, ...], Any]], *,
                  rng: Random, max_length: int, max_queries: int, max_states: int, checks: int = 100,
                  answers: dict[tuple[Hashable, ...], Any] | None = None) -> Machine | None:
    """The machine ``nca.learning.state_machine.learn_machine`` learns, asking the same in the same order (§51)."""
    if not alphabet or any(type(limit) is not int or limit < 1 for limit in (max_queries, max_states)):
        raise ValueError("an alphabet and positive limits are required")
    known = answers if answers is not None else {}

    def ask(word: tuple[Hashable, ...]) -> Any:
        if word not in known:
            if len(known) >= max_queries:
                raise _Exhausted
            known[word] = query(word)
        return known[word]

    suffixes: list[tuple[Hashable, ...]] = [()]
    prefixes: list[tuple[Hashable, ...]] = [()]
    first_limit = len({label for _, label in sample}) + 1

    def row(word: tuple[Hashable, ...]) -> tuple[Any, ...]:
        return tuple(ask(word + suffix) for suffix in suffixes)

    try:
        while True:
            limit = min(max_states, first_limit) if len(suffixes) == 1 else max_states
            index = {row(prefix): position for position, prefix in enumerate(prefixes)}
            pending = list(prefixes)
            while pending:
                prefix = pending.pop()
                for symbol in alphabet:
                    extended = (*prefix, symbol)
                    if row(extended) not in index:
                        if len(prefixes) >= limit:
                            raise _Exhausted
                        index[row(extended)] = len(prefixes)
                        prefixes.append(extended)
                        pending.append(extended)
            machine = Machine({(position, symbol): index[row((*prefix, symbol))]
                               for position, prefix in enumerate(prefixes) for symbol in alphabet},
                              tuple(ask(prefix) for prefix in prefixes))
            known_symbols = set(alphabet)
            wrong = next((word for word, label in sample
                          if known_symbols.issuperset(word) and machine.run(word) != label), None)
            if wrong is None:
                for _ in range(checks):
                    word = tuple(rng.choice(alphabet) for _ in range(rng.randint(0, max_length)))
                    if machine.run(word) != ask(word):
                        wrong = word
                        break
            if wrong is None:
                return machine
            previous = ask(wrong)
            for cut in range(1, len(wrong) + 1):
                answer = ask(prefixes[machine.state(wrong[:cut])] + wrong[cut:])
                if answer != previous:
                    if wrong[cut:] in suffixes:
                        raise _Exhausted
                    suffixes.append(wrong[cut:])
                    break
                previous = answer
            else:
                raise _Exhausted
    except _Exhausted:
        return None
