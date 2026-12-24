"""Asking while unsure as it was in Python (§76.13 to §76.23), to compare the ``asking`` kernel with."""
from __future__ import annotations

import math
import random
from array import array
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from types import MappingProxyType

import numpy as np

from nca.abi import Request
from nca.asking import OVER, Inquiry
from nca.memory.working import WorkingMemory
from nca.thinking import Opinion
from reference import asking_numbers


WITHIN = 1e-9
"""How far an asking may be valued above answering in its band and still count as worth no more."""


def _chance(chance: float) -> float:
    if not 0.0 <= chance <= 1.0:
        raise ValueError("a chance must lie between nought and one")
    return float(chance)


class Askings:

    def __init__(self, bands: int = 50,
                 counts: Mapping[tuple[Hashable, Hashable, Hashable], np.ndarray] | None = None) -> None:
        if type(bands) is not int or bands < 1:
            raise ValueError("the chances must be divided into a positive number of bands")
        self.bands = bands
        # Places, askings at places and ways from those to later places, numbered as they are first recorded.
        self._places: dict[Hashable, int] = {}
        self._options: dict[tuple[Hashable, Hashable], int] = {}
        self._ways: dict[tuple[Hashable, Hashable, Hashable], int] = {}
        self._option_places, self._way_ends = array("q"), array("q")
        self._counts, self._answers = array("d"), array("d")
        self._judged: dict[Hashable, None] = {}  # the places where an answer was judged, in order
        for key, table in (counts or {}).items():
            table = np.array(table, dtype=np.float64)
            if len(key) != 3 or table.shape != (bands, bands) or not np.isfinite(table).all() or (table < 0).any():
                raise ValueError("a record of askings needs a square table of counts for a place, an asking and a later place")
            at = self._way(*key) * bands * bands
            self._counts[at:at + bands * bands] = array("d", table.tobytes())
        self.noted = 0

    def _place(self, place: Hashable) -> int:
        number = self._places.setdefault(place, len(self._places))
        if 2 * number * self.bands == len(self._answers):
            self._answers.frombytes(bytes(8 * 2 * self.bands))
        return number

    def _way(self, place: Hashable, asking: Hashable, then: Hashable) -> int:
        number = self._ways.get((place, asking, then))
        if number is None:
            at, later = self._place(place), self._place(then)
            option = self._options.setdefault((place, asking), len(self._options))
            if option == len(self._option_places):
                self._option_places.append(at)
            number = self._ways[place, asking, then] = len(self._ways)
            self._way_ends.extend((option, later))
            self._counts.frombytes(bytes(8 * self.bands * self.bands))
        return number

    def _tables(self) -> dict[str, object]:
        return dict(bands=self.bands, places=len(self._places), options=self._option_places, ways=self._way_ends,
                    counts=self._counts, answers=self._answers)

    @property
    def counts(self) -> dict[tuple[Hashable, Hashable, Hashable], np.ndarray]:
        tables = np.array(self._counts).reshape(-1, self.bands, self.bands)
        return dict(zip(self._ways, tables))

    @property
    def answers(self) -> dict[Hashable, np.ndarray]:
        tables = np.array(self._answers).reshape(-1, self.bands, 2)
        return {place: tables[self._places[place]] for place in self._judged}

    def band(self, chance: float | np.ndarray) -> np.ndarray:
        chance = np.asarray(chance, dtype=np.float64)
        if not ((chance >= 0.0) & (chance <= 1.0)).all():
            raise ValueError("a chance must lie between nought and one")
        return np.minimum((chance * self.bands).astype(np.int64), self.bands - 1)

    def note(self, place: Hashable, chance: float | np.ndarray, asking: Hashable, then: Hashable,
             after: float | np.ndarray) -> None:
        before, later = (np.atleast_1d(np.asarray(chances, dtype=np.float64)) for chances in (chance, after))
        if not all(((chances >= 0.0) & (chances <= 1.0)).all() for chances in (before, later)):
            raise ValueError("a chance must lie between nought and one")
        if before.shape != later.shape or before.ndim != 1:
            raise ValueError("each asking recorded needs one chance before and one after")
        size = self.bands * self.bands
        at = self._way(place, asking, then) * size
        with memoryview(self._counts) as counts:
            asking_numbers.asking_note(counts[at:at + size], self.bands, np.ascontiguousarray(before), np.ascontiguousarray(later))
        self.noted += len(before)

    def judged(self, place: Hashable, chance: float, paid: float) -> None:
        if not 0.0 <= paid <= 1.0:
            raise ValueError("an answer is paid a share between nought and one")
        chance = _chance(chance)
        at = 2 * self._place(place) * self.bands
        with memoryview(self._answers) as answers:
            asking_numbers.asking_judge(answers[at:at + 2 * self.bands], self.bands, chance, float(paid))
        self._judged[place] = None
        self.noted += 1

    def seen(self, place: Hashable, chance: float, asking: Hashable) -> float:
        chance, option = _chance(chance), self._options.get((place, asking))
        return 0.0 if option is None else float(asking_numbers.asking_times(self._tables(), option, chance))

    def visits(self, place: Hashable, chance: float) -> float:
        chance, number = _chance(chance), self._places.get(place)
        return 0.0 if number is None else float(asking_numbers.asking_visits(self._tables(), number, chance))

    def worth(self, charge: float | Mapping[Hashable, float]) -> Worth:
        return Worth(self, charge)


class Worth:

    def __init__(self, askings: Askings, charge: float | Mapping[Hashable, float],
                 read: Callable[[np.ndarray], np.ndarray] | None = None, price: Mapping[Hashable, float] | None = None,
                 pull: float = 8.0, sweeps: int = 1000, told: float | None = None) -> None:
        own = dict(charge) if isinstance(charge, Mapping) else None
        if not all(0.0 <= share <= 1.0 for share in ([charge] if own is None else own.values())):
            raise ValueError("the charge for an asking must be a share between nought and one")
        if own is not None and any(asking not in own for _, asking in askings._options):
            raise ValueError("each recorded asking needs its charge")
        if not all(cost >= 0.0 for cost in (price or {}).values()):
            raise ValueError("the price of an asking is not negative")
        if not pull > 0.0:
            raise ValueError("judged answers are pulled toward the chance with a positive weight")
        if type(sweeps) is not int or sweeps < 1:
            raise ValueError("the record is swept a positive number of times")
        if told is not None and not told >= 0.0:
            raise ValueError("options are told apart by a number of standard errors that is not negative")
        self.told = told
        self.bands, self.charge, self.price = askings.bands, float(charge) if own is None else own, dict(price or {})
        self.read, self.pull, self._askings = read, float(pull), askings
        middles = (np.arange(self.bands) + 0.5) / self.bands
        if read is not None:  # the stated chance of a band read as the chance it stands for (§76.16)
            middles = np.ascontiguousarray(read(middles), dtype=np.float64)
        places, options = len(askings._places), len(askings._options)
        cells = np.empty((places + 3 * options) * self.bands)
        asking_numbers.asking_value(askings._tables(), array("d", (self.charged(asking) for _, asking in askings._options)),
                             array("d", (self.price.get(asking, 0.0) for _, asking in askings._options)),
                             middles, self.pull, sweeps, cells)
        self._valued = dict(bands=self.bands, places=places, options=options, pull=self.pull, cells=cells)

    def charged(self, asking: Hashable) -> float:
        return self.charge[asking] if isinstance(self.charge, dict) else self.charge

    def _standing(self, place: Hashable, chance: float) -> tuple[dict[str, object], int, float, float]:
        chance = _chance(chance)
        return ({**self._valued, "answers": self._askings._answers},
                self._askings._places.get(place, len(self._askings._places)), chance,
                chance if self.read is None else float(self.read(np.array(chance))))

    def _option(self, place: Hashable, asking: Hashable) -> int | None:
        option = self._askings._options.get((place, asking))
        return option if option is not None and option < self._valued["options"] else None

    def _cell(self, part: int, option: int, chance: float) -> float:
        """Of an option its worth, what it is paid at the charges alone, or the squared standard error of its worth."""
        row = self._valued["places"] + part * self._valued["options"] + option
        return float(self._valued["cells"][row * self.bands + int(self._askings.band(chance))])

    def of(self, place: Hashable, chance: float, asking: Hashable) -> float | None:
        option, chance = self._option(place, asking), _chance(chance)
        worth = math.nan if option is None else self._cell(0, option, chance)
        if math.isnan(worth):
            return None
        leaf = float(self._valued["cells"][self._askings._places[place] * self.bands + int(self._askings.band(chance))])
        return min(worth, self.answer(place, chance)) if worth <= leaf + WITHIN else worth

    def answer(self, place: Hashable, chance: float) -> float:
        return float(asking_numbers.asking_answer(*self._standing(place, chance)))

    def had(self, place: Hashable, chance: float) -> float:
        there = [asking for (at, asking), option in self._askings._options.items() if at == place and option < self._valued["options"]]
        offer, answer = self.offer(place, chance, there), self.answer(place, chance)
        return answer if offer is None or offer[0] <= answer else self._cell(1, self._askings._options[place, offer[1]], chance)

    def offer(self, place: Hashable, chance: float, open: Iterable[Hashable]) -> tuple[float, Hashable] | None:  # noqa: A002
        known = [(worth, asking) for asking in open if (worth := self.of(place, chance, asking)) is not None]
        if self.told is None or not known:
            return max(known, key=lambda one: one[0], default=None)
        held, taken = self.answer(place, chance), None
        cell = 2 * (self._askings._places[place] * self.bands + int(self._askings.band(chance)))
        wide = held * (1.0 - held) / (self._askings._answers[cell] + self.pull)
        for worth, asking in known:
            scatter = self._cell(2, self._askings._options[place, asking], chance)
            if worth - held > self.told * math.sqrt(wide + scatter):
                held, wide, taken = worth, scatter, asking
        return None if taken is None else (held, taken)


class Sureness:

    def __init__(self, shrink: float = 1.0, errors: float = 2.0) -> None:
        if not 0.0 <= shrink <= 1.0:
            raise ValueError("the shrink must lie between nought and one")
        if not errors >= 0.0:
            raise ValueError("a drift is held against a number of standard errors that is not negative")
        self.shrink, self.errors = float(shrink), float(errors)
        self.before: list[float] = []
        self.after: list[float] = []

    def note(self, before: float, after: float) -> None:
        if not (0.0 <= before <= 1.0 and 0.0 <= after <= 1.0):
            raise ValueError("a chance must lie between nought and one")
        self.before.append(before)
        self.after.append(after)

    def drift(self, power: float = 1.0) -> tuple[float, float]:
        found = asking_numbers.sureness_drift(array("d", self.before), array("d", self.after), power)
        return found["mean"], found["deviation"]

    def power(self) -> float:
        return float(asking_numbers.sureness_power(array("d", self.before), array("d", self.after), self.errors))

    def reading(self) -> Callable[[np.ndarray], np.ndarray]:
        power = self.power() ** self.shrink

        def read(chance: np.ndarray) -> np.ndarray:
            stated = np.ascontiguousarray(chance, dtype=np.float64)
            output = np.empty(np.shape(chance))
            asking_numbers.sureness_read(stated.reshape(-1), power, output.reshape(-1))
            return output

        return read


class Trust:

    STEPS, TOLERANCE = 25, 1e-6

    def __init__(self, namer: Hashable, believed: float, start: float = 0.0, pull: float = 1.0, coin: float = 0.0,
                 every: int = 1, seed: int = 0) -> None:
        if not 0.0 < believed < 1.0:
            raise ValueError("the namer's word is believed to a share strictly between nought and one")
        if not pull > 0.0:
            raise ValueError("the pull toward the starting weight must be positive")
        if not 0.0 <= coin <= 1.0:
            raise ValueError("the coin names a share of inquiries between nought and one")
        if type(every) is not int or every < 1:
            raise ValueError("the weights are fitted again after a positive number of names")
        self.namer, self.believed, self.start, self.pull = namer, float(believed), float(start), float(pull)
        self.coin, self.every, self.learns = float(coin), every, True
        # The weights the latest fit left, one per column, or the weights given since then; the view of the
        # fitted ones is made when they are first read.
        self._weights = array("d")
        self._given: Mapping[Hashable, float] | None = None
        self._view: Mapping[Hashable, float] | None = None
        # The names kept, packed as they come: each source's column, and per entry its column and word.
        self._columns: dict[Hashable, int] = {}
        self._entries, self._words, self._ends, self._named = array("q"), array("d"), array("q"), array("q")
        self._answers = 0
        # What every native fit passes: the names (whose arrays only grow in place), the pull, and working space.
        self._fitted, self._tosses = 0, random.Random(seed)

    @property
    def weights(self) -> Mapping[Hashable, float]:
        if self._view is None:
            self._view = MappingProxyType(dict(zip(self._columns, self._weights)))
        return self._view

    @weights.setter
    def weights(self, weights: Mapping[Hashable, float]) -> None:
        self._given = dict(weights)
        self._view = MappingProxyType(self._given)

    @property
    def named(self) -> array:
        return self._named

    def tossed(self) -> bool:
        return self.learns and self._tosses.random() < self.coin

    def chances(self, said: Mapping[Hashable, Sequence[float]]) -> list[float]:
        words = [np.asarray(word, dtype=np.float64) for word in said.values()]
        if not words or any(word.shape != words[0].shape or word.ndim != 1 or not len(word) for word in words):
            raise ValueError("each source says one number for each of the same answers")
        answers = len(words[0])
        namer = math.log(self.believed * max(1, answers - 1) / (1.0 - self.believed))
        weights = array("d", (namer if source == self.namer else self.weights.get(source, self.start) for source in said))
        chances = np.empty(answers)
        try:
            asking_numbers.sources_chances(weights, np.concatenate(words), chances)
        except asking_numbers.TrustError:
            return [math.nan] * answers  # an infinite score has no chance beside the others
        result: list[float] = chances.tolist()
        return result

    def note(self, said: Mapping[Hashable, Sequence[float]], named: int) -> None:
        if not self.learns:
            return
        words = [(source, word) for source, word in said.items() if source != self.namer]
        answers = self._answers or (len(words[0][1]) if words else 0)
        if any(len(word) != answers or not answers for _, word in words) or named < 0 or 0 < answers <= named:
            raise ValueError("each source says one number for each of the same answers, and one of them is named")
        self._answers = answers
        for source, word in words:
            self._entries.append(self._columns.setdefault(source, len(self._columns)))
            self._words.extend(word)
        self._ends.append(len(self._entries))
        self._named.append(named)
        if len(self._named) - self._fitted >= self.every:
            self.fit()

    def fit(self) -> None:
        self._fitted = len(self._named)
        if not self._columns:
            return
        count = len(self._columns)
        if self._given is not None or len(self._weights) != count:
            # Start from the weights given, or carry the last fit's over to sources noted since.
            known = self.weights
            self._weights = array("d", [known.get(source, self.start) for source in self._columns])
            self._given = None
        self._view = None
        self._weights = array("d", self._newton())

    def _newton(self) -> list[float]:
        words = np.zeros((len(self._named), len(self._columns), self._answers))
        first = 0
        for name, end in enumerate(self._ends):
            for entry in range(first, end):
                words[name, self._entries[entry]] = self._words[entry * self._answers:(entry + 1) * self._answers]
            first = end
        picked, fitted = np.array(self._named), np.array(self._weights)
        for _ in range(self.STEPS):
            score = np.einsum("s,isk->ik", fitted, words)
            chance = np.exp(score - score.max(1, keepdims=True))
            chance /= chance.sum(1, keepdims=True)
            mean = np.einsum("ik,isk->is", chance, words)
            slope = (words[np.arange(len(picked)), :, picked] - mean).sum(0) - self.pull * (fitted - self.start)
            spread = np.einsum("ik,isk,itk->st", chance, words, words) - mean.T @ mean
            step = np.linalg.solve(spread + self.pull * np.eye(len(fitted)), slope)
            fitted = fitted + step
            if np.abs(step).max() < self.TOLERANCE:
                break
        weights: list[float] = fitted.tolist()
        return weights

    def fixed(self) -> Trust:
        kept = Trust(self.namer, self.believed, self.start, self.pull)
        kept.weights, kept.learns = dict(self.weights), False
        return kept


class Promise:

    def __init__(self) -> None:
        self.inquiries, self._over = 0, 0.0
        self._open: tuple[float, float] | None = None

    def begun(self, promised: float) -> None:
        if self._open is not None:
            self.inquiries, self._over = self.inquiries + 1, self._over + self._open[0] - self._open[1]
        self._open = (promised, promised)

    def holds(self, held: float) -> None:
        if self._open is not None:
            self._open = (self._open[0], held)

    def void(self) -> None:
        self._open = None

    @property
    def over(self) -> float:
        return self._over / self.inquiries if self.inquiries else 0.0

    def of(self, promised: float) -> float:
        return promised - self.over


class Learning:

    def __init__(self, askings: Askings, charge: float | Mapping[Hashable, float], tries: int | Mapping[Hashable, int],
                 every: int = 1, sure: Sureness | None = None, limit: Mapping[Hashable, float] | None = None,
                 step: float = 0.02, told: float | None = None) -> None:
        if any(type(count) is not int or count < 0 for count in (tries.values() if isinstance(tries, Mapping) else [tries])):
            raise ValueError("tries must be a nonnegative number of askings")
        if type(every) is not int or every < 1:
            raise ValueError("the worth is worked out again after a positive number of askings")
        if limit and (not isinstance(charge, Mapping) or any(not rate >= 0.0 or asking not in charge for asking, rate in limit.items())):
            raise ValueError("a limited asking needs its own charge and a limit that is not negative")
        if not step > 0.0:
            raise ValueError("the price moves by a positive step")
        self.askings, self.charge, self.tries, self.every, self.sure = askings, charge, tries, every, sure
        self.limit, self.step, self.told = dict(limit or {}), float(step), told
        self.price: dict[Hashable, float] = dict.fromkeys(self.limit, 0.0)
        self._made: dict[Hashable, int] = dict.fromkeys(self.limit, 0)
        self._open = False
        self.read: Callable[[np.ndarray], np.ndarray] | None = None
        self._worth, self._at = self._worked(), askings.noted

    def _worked(self) -> Worth:
        self.read = None if self.sure is None else self.sure.reading()  # one reading for the worth and the answers
        return Worth(self.askings, self.charge, self.read, self.price, told=self.told)

    def begun(self) -> None:
        if self._open:
            for asking, rate in self.limit.items():
                self.price[asking] = max(0.0, self.price[asking] + self.step * (self._made[asking] - rate))
                self._made[asking] = 0
        self._open = True

    def made(self, asking: Hashable) -> None:
        if asking in self._made:
            self._made[asking] += 1

    @property
    def worth(self) -> Worth:
        if self.askings.noted - self._at >= self.every:
            self._worth, self._at = self._worked(), self.askings.noted
        return self._worth

    def untried(self, place: Hashable, chance: float, asking: Hashable) -> bool:
        tries = self.tries.get(asking, 0) if isinstance(self.tries, Mapping) else self.tries
        if tries > 0 and self.told is not None:
            tries = max(tries, math.isqrt(int(self.askings.visits(place, chance))))
        return tries > 0 and self.askings.seen(place, chance, asking) < tries


class Unsure:

    def __init__(self, inquiry: Inquiry, worth: Worth | Learning, cost: float = 0.0, trust: Trust | None = None,
                 promise: Promise | None = None) -> None:
        self.inquiry, self.worth, self.cost, self.trust, self.promise = inquiry, worth, cost, trust, promise
        self._left: float | None = None  # the share left after the charges of the askings served so far
        self._stood: tuple[Hashable, float] | None = None  # where the inquiry last stood, and its best chance
        self._asked: tuple[Hashable, Request, Hashable, float, int, int] | None = None
        self._tossed = trust is not None and trust.tossed()
        self._passed: list[Mapping[Hashable, Sequence[float]]] = []
        if isinstance(worth, Learning):
            worth.begun()

    def judged(self, paid: float) -> None:
        if isinstance(self.worth, Learning) and self._stood is not None:
            self.worth.askings.judged(*self._stood, paid)

    def over(self, paid: float = 0.0) -> None:
        if isinstance(self.worth, Learning) and self._asked is not None:
            self.worth.askings.note(self._asked[2], self._asked[3], self._asked[0], OVER, paid)
            self.worth.askings.judged(OVER, paid, paid)
            self.worth.made(self._asked[0])
        self._asked = None

    def think(self, memory: WorkingMemory) -> Opinion:
        learning = self.worth if isinstance(self.worth, Learning) else None
        answered = None
        if self._asked is not None and self._asked[1].type_id in memory.scratch:
            asking, request, place, before, held, among = self._asked
            answer = memory.scratch.read(request.type_id)
            self.inquiry.take(asking, answer)
            memory.scratch.drop(request.type_id)
            answered = (place, before, asking, held, among) if answer is not None else None
        self._asked = None
        standing = self.inquiry.standing()
        chances = [float(chance) for chance in standing.chances]
        if self.trust is not None and standing.said is not None:
            if answered is not None and answered[2] == self.trust.namer and self.trust.namer in standing.said:
                named = int(np.argmax(standing.said[self.trust.namer]))
                for said in (self._passed if self._tossed else self._passed[-1:]):
                    self.trust.note(said, named)
            self._passed.append(standing.said)
            chances = self.trust.chances(standing.said)
        hypotheses = list(range(len(chances)) if standing.hypotheses is None else standing.hypotheses)
        if not chances or len(hypotheses) != len(chances):
            raise ValueError("a standing needs one chance for each of at least one answer")
        best = max(chances)
        self._stood = (standing.place, best)
        if learning is not None and answered is not None:
            place, before, asking, held, among = answered
            learning.askings.note(place, before, asking, standing.place, best)
            learning.made(asking)
            if learning.sure is not None and among == len(chances) > 1:
                learning.sure.note(before, chances[held])
        worth = self.worth if learning is None else learning.worth
        offer = worth.offer(standing.place, best, standing.open)
        offers = [] if offer is None else [offer]
        forced = self._tossed
        if learning is not None:
            untried = [asking for asking in standing.open if learning.untried(standing.place, best, asking)]
            if untried:  # the one recorded least there is tried first
                asking = min(untried, key=lambda one: learning.askings.seen(standing.place, best, one))
                offers, forced = [(1.0, asking)], True
        shown = chances if worth.read is None else [float(chance) for chance in worth.read(np.array(chances))]
        held = worth.answer(standing.place, best)  # the best answer at what answering here is had (§76.20)
        shown = [min(chance, held) for chance in shown]
        shown[chances.index(best)] = held
        if self._tossed and self.trust.namer in standing.open and all(value <= max(shown) for value, _ in offers):
            offers = [(1.0, self.trust.namer)]  # an inquiry the coin chose is named before it is answered
        if self.promise is not None:
            if self._left is None:
                self._left = 1.0
                self.promise.begun(worth.had(standing.place, best))
            elif answered is not None:
                self._left *= 1.0 - worth.charged(answered[2])
            if forced:
                self.promise.void()
            self.promise.holds(max(shown) * self._left)
        if offers:
            value, asking = max(offers, key=lambda offer: offer[0])
            self._asked = (asking, standing.open[asking], standing.place, best, chances.index(best), len(chances))
        chances = list(shown)
        if offers:
            chances.append(value)
            hypotheses.append(standing.open[asking])
        return Opinion(chances, hypotheses)
