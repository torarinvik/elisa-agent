"""What an asker reads from its own askings and from names: how sure to be, whom to trust, and how far its
record promises too much (§76.16, §76.17, §76.19)."""
from __future__ import annotations

import math
import random
from array import array
from collections.abc import Callable, Hashable, Mapping, Sequence
from types import MappingProxyType

import numpy as np

from nca import native


class Sureness:
    """How sure to be, learned from one's own askings with no word on what was right (§76.16).

    It keeps, for each asking served, the stated chance of the answer held before and the stated chance of
    that same answer after. A chance that is right does not drift. Read as σ(logit(c) / t), the chances drift
    by some mean with some standard error under each power t. The power used is the one nearest one, between
    a half and two, under which that mean is within ``errors`` standard errors of nought: one while the
    askings do not contradict the chances as stated, then only as far out as they force, and the root itself
    as the askings grow. ``shrink`` takes that power to an exponent, for a host that found even the root to
    lie too far out."""

    GRID = np.geomspace(1.0, 2.0, 41)

    def __init__(self, shrink: float = 1.0, errors: float = 2.0) -> None:
        if not 0.0 <= shrink <= 1.0:
            raise ValueError("the shrink must lie between nought and one")
        if not errors >= 0.0:
            raise ValueError("a drift is held against a number of standard errors that is not negative")
        self.shrink, self.errors = float(shrink), float(errors)
        self.before: list[float] = []
        self.after: list[float] = []

    def note(self, before: float, after: float) -> None:
        """Keep that the answer held at the chance ``before`` stood at ``after`` once an asking was answered."""
        if not (0.0 <= before <= 1.0 and 0.0 <= after <= 1.0):
            raise ValueError("a chance must lie between nought and one")
        self.before.append(before)
        self.after.append(after)

    @staticmethod
    def _read(chance: np.ndarray, power: float) -> np.ndarray:
        odds = np.log(np.clip(chance, 1e-9, 1.0 - 1e-9) / np.clip(1.0 - chance, 1e-9, 1.0))
        return 1.0 / (1.0 + np.exp(-odds / power))

    def drift(self, power: float = 1.0) -> tuple[float, float]:
        """The mean change of the kept chances over an asking, read through ``power``, and its standard error."""
        change = self._read(np.array(self.after), power) - self._read(np.array(self.before), power)
        return float(change.mean()), float(change.std() / math.sqrt(len(change)))

    def power(self) -> float:
        """The power nearest one that the askings kept do not contradict; one where fewer than two are kept."""
        if len(self.before) < 2:
            return 1.0
        first, error = self.drift()
        if abs(first) <= self.errors * error:
            return 1.0
        last, power = first, 1.0
        for step in self.GRID[1:]:  # a rising chance is too modest: the power lies below one
            before, power = power, float(1.0 / step if first > 0.0 else step)
            mean, error = self.drift(power)
            if mean * first <= 0.0:  # past the root: the root itself, and no further
                return float(before * (power / before) ** (last / (last - mean)))
            if abs(mean) <= self.errors * error:
                return power
            last = mean
        return power

    def reading(self) -> Callable[[np.ndarray], np.ndarray]:
        """The reading of stated chances as things stand: each chance read, as that of one answer against the
        rest, through the shrunk power."""
        power = self.power() ** self.shrink
        return lambda chance: self._read(np.asarray(chance, dtype=np.float64), power)


class Trust:
    """How far each source's word is believed, learned from one source taken as naming what was right (§76.17).

    The chance of an answer is the pool of what the sources said of it, each at its weight: proportional to
    the exponential of the weighted sum. A source begins at the weight ``start``; at nought nobody is trusted
    and every answer is as likely as every other. ``namer`` is the asking, and the source, whose answer names
    what was right; its word is believed to the stated share ``believed`` and its weight is not learned. Each
    name is kept with what the other sources had said at a standing, and the weights are fitted to the names
    by likelihood, pulled toward ``start`` with the strength of ``pull`` names, again after ``every`` further
    names. ``coin`` is the share of inquiries named whatever their chances, tossed apart from everything, so
    that every standing they passed is a fair draw. The fit runs in the native episodes kernel, at most
    ``STEPS`` Newton steps, stopping at the first that moves no weight by ``TOLERANCE``."""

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
        self._kept = dict(columns=self._entries, words=self._words, ends=self._ends, named=self._named)
        self._pulled = dict(start=self.start, pull=self.pull, steps=self.STEPS, tolerance=self.TOLERANCE)
        self._work: tuple[array, ...] = ()
        self._fit: Callable[..., int] | None = None
        self._fitted, self._tosses = 0, random.Random(seed)

    @property
    def weights(self) -> Mapping[Hashable, float]:
        """The weight of each source the latest fit learned, or the weights given since; a source absent is at
        ``start``."""
        if self._view is None:
            self._view = MappingProxyType(dict(zip(self._columns, self._weights)))
        return self._view

    @weights.setter
    def weights(self, weights: Mapping[Hashable, float]) -> None:
        self._given = dict(weights)
        self._view = MappingProxyType(self._given)

    @property
    def named(self) -> array:
        """The answer named right at each name kept, in order."""
        return self._named

    def tossed(self) -> bool:
        """Whether the inquiry now beginning is one the coin names."""
        return self.learns and self._tosses.random() < self.coin

    def chances(self, said: Mapping[Hashable, Sequence[float]]) -> list[float]:
        """The chance of each answer, from what each source said."""
        words = [np.asarray(word, dtype=np.float64) for word in said.values()]
        if not words or any(word.shape != words[0].shape or word.ndim != 1 or not len(word) for word in words):
            raise ValueError("each source says one number for each of the same answers")
        score = np.zeros(len(words[0]))
        for source, word in zip(said, words):
            if source == self.namer:
                score += math.log(self.believed * max(1, len(word) - 1) / (1.0 - self.believed)) * word
            else:
                score += self.weights.get(source, self.start) * word
        decoder = native.load("decoding")
        if decoder is not None:
            # Each answer is its own decision group. Learn normalizes the scores.
            chances = np.empty_like(score)
            if decoder.calibrated_group_rows_into(score, np.arange(len(score), dtype=np.int64), chances,
                                                  len(score), 1.0, False) != 0:
                if math.isfinite(float(score.max())):
                    raise RuntimeError("Learn rejected a valid answer distribution")
                # The reference distribution is undefined for these scores.
                return [math.nan] * len(score)
            result: list[float] = chances.tolist()
            return result
        score = np.exp(score - score.max())
        return [float(chance) for chance in score / score.sum()]

    def note(self, said: Mapping[Hashable, Sequence[float]], named: int) -> None:
        """Keep that where the sources had said ``said``, the answer ``named`` was named as right."""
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
        """Fit the weights to the names kept, natively (Newton's steps on a likelihood with one summit)."""
        self._fitted = len(self._named)
        if not self._columns:
            return
        if self._fit is None:
            module = native.load("episodes")
            if module is None or not hasattr(module, "fit_trust"):
                raise RuntimeError("fitting trust requires a compiled episodes extension with fit_trust")
            self._fit = module.fit_trust
        count = len(self._columns)
        if len(self._work) != 5 or len(self._work[0]) != count:
            self._work = tuple(array("d", bytes(8 * size))
                               for size in (count, count * count, count, self._answers, count))
        if self._given is not None or len(self._weights) != count:
            # Start from the weights given, or carry the last fit's over to sources noted since.
            known = self.weights
            self._weights = array("d", [known.get(source, self.start) for source in self._columns])
            self._given = None
        self._view = None
        self._fit(self._kept, self._answers, self._pulled, self._weights, *self._work)

    def fixed(self) -> Trust:
        """The trust as it stands, as one that keeps no further names and tosses no coin."""
        kept = Trust(self.namer, self.believed, self.start, self.pull)
        kept.weights, kept.learns = dict(self.weights), False
        return kept


class Promise:
    """What inquiries were promised against what they came to hold (§76.19).

    At its first place an inquiry is promised what following the rule from there is paid. A promise that is
    right does not drift: in the mean it is what the last place holds, the chance of the answer given there,
    less the charges paid on the way. Both are the asker's own figures, so the mean difference over the
    inquiries made says, with no word on what was right, how far the record promises too much. An inquiry in
    which an asking was made otherwise than by the rule is left out."""

    def __init__(self) -> None:
        self.inquiries, self._over = 0, 0.0
        self._open: tuple[float, float] | None = None

    def begun(self, promised: float) -> None:
        """An inquiry begins, promised ``promised``; the one before it is counted as it last stood."""
        if self._open is not None:
            self.inquiries, self._over = self.inquiries + 1, self._over + self._open[0] - self._open[1]
        self._open = (promised, promised)

    def holds(self, held: float) -> None:
        """The inquiry in hand now holds ``held``: the chance of its best answer less the charges paid so far."""
        if self._open is not None:
            self._open = (self._open[0], held)

    def void(self) -> None:
        """The inquiry in hand is left out."""
        self._open = None

    @property
    def over(self) -> float:
        """By how much, in the mean of the inquiries counted, the promise stood above what was then held."""
        return self._over / self.inquiries if self.inquiries else 0.0

    def of(self, promised: float) -> float:
        """``promised`` less what promises have so far stood too high."""
        return promised - self.over
