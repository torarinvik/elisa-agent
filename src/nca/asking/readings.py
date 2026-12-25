"""What an asker reads from its own askings and from names: how sure to be, whom to trust, and how far its
record promises too much (§76.16, §76.17, §76.19)."""
from __future__ import annotations

from array import array
from collections.abc import Hashable, Mapping, Sequence
from typing import Any

from nca import native
from nca.asking.record import refusing
from nca.buffers import doubles, flat, room
from nca.held import Held, Reported, check_methods, states


class Reading:
    """Stated chances read, each as that of one answer against the rest, through a power."""

    def __init__(self, power: float) -> None:
        self.power, self._kernel = power, native.required("asking")

    def __call__(self, chance: Any) -> float | memoryview:
        """What a chance stands for; of several chances, what each does."""
        stated = doubles(chance)
        output = room("d", *stated.shape)
        self._kernel.read_chances(flat(stated), self.power, flat(output))
        return output if stated.ndim else float(output[()])


class Sureness(Held, settled=("errors", "shrink"), decided=("after", "before", "drift")):
    """How sure to be, learned from one's own askings with no word on what was right (§76.16).

    It keeps, for each asking served, the stated chance of the answer held before and the stated chance of
    that same answer after. A chance that is right does not drift. Read as σ(logit(c) / t), the chances drift
    by some mean with some standard error under each power t. The power used is the one nearest one, between
    a half and two, under which that mean is within ``errors`` standard errors of nought: one while the
    askings do not contradict the chances as stated, then only as far out as they force, and the root itself
    as the askings grow. ``shrink`` takes that power to an exponent, for a host that found even the root to
    lie too far out. A class may state ``note``, ``power`` and ``reading`` anew."""

    def __init__(self, shrink: float = 1.0, errors: float = 2.0) -> None:
        if not 0.0 <= shrink <= 1.0:
            raise ValueError("the shrink must lie between nought and one")
        if not errors >= 0.0:
            raise ValueError("a drift is held against a number of standard errors that is not negative")
        self.shrink, self.errors, self._kernel = float(shrink), float(errors), native.required("asking")
        self.book = self._kernel.open_sureness(self.shrink, self.errors)

    @property
    def before(self) -> list[float]:
        """The chance of the answer held before each asking. A copy: adding to it changes nothing here."""
        return self._kernel.give_changes(self.book, False)

    @property
    def after(self) -> list[float]:
        """The chance of the same answer after each asking. A copy: adding to it changes nothing here."""
        return self._kernel.give_changes(self.book, True)

    def note(self, before: float, after: float) -> None:
        """Keep that the answer held at the chance ``before`` stood at ``after`` once an asking was answered."""
        with refusing(self._kernel):
            self._kernel.note_change(self.book, before, after)

    def drift(self, power: float = 1.0) -> tuple[float, float]:
        """The mean change of the kept chances over an asking, read through ``power``, and its standard error."""
        found = self._kernel.sureness_drift(self.book, power)
        return found["mean"], found["deviation"]

    def power(self) -> float:
        """The power nearest one that the askings kept do not contradict; one where fewer than two are kept."""
        return self._kernel.sureness_power(self.book)

    def reading(self) -> Reading:
        """The reading of stated chances as things stand: each chance read, as that of one answer against the
        rest, through the shrunk power."""
        if states(self, Sureness, "power"):
            return Reading(self._kernel.shrunk_power(self.book, self.power()))
        return Reading(self._kernel.reading_power(self.book))


class Trust(Held, settled=("believed", "coin", "every", "pull", "start"), decided=("named",)):
    """How far each source's word is believed, learned from one source taken as naming what was right (§76.17).

    The chance of an answer is the pool of what the sources said of it, each at its weight: proportional to
    the exponential of the weighted sum. A source begins at the weight ``start``; at nought nobody is trusted
    and every answer is as likely as every other. ``namer`` is the asking, and the source, whose answer names
    what was right; its word is believed to the stated share ``believed`` and its weight is not learned. Each
    name is kept with what the other sources had said at a standing, and the weights are fitted to the names
    by likelihood, pulled toward ``start`` with the strength of ``pull`` names, again after ``every`` further
    names. ``coin`` is the share of inquiries named whatever their chances, tossed apart from everything, so
    that every standing they passed is a fair draw. The fit takes at most ``STEPS`` Newton steps, stopping
    at the first that moves no weight by ``TOLERANCE``; one that finds no weights leaves them as they were.
    ``seed`` begins the tosses of the coin. Sources are told apart as keys of a dictionary. A class may state
    ``tossed``, ``chances``, ``note`` and ``fit`` anew."""

    STEPS, TOLERANCE = 25, 1e-6

    def __init__(self, namer: Hashable, believed: float, start: float = 0.0, pull: float = 1.0, coin: float = 0.0,
                 every: int = 1, seed: int = 0) -> None:
        check_methods(self, Trust, "weights", "learns")
        if not 0.0 < believed < 1.0:
            raise ValueError("the namer's word is believed to a share strictly between nought and one")
        if not pull > 0.0:
            raise ValueError("the pull toward the starting weight must be positive")
        if not 0.0 <= coin <= 1.0:
            raise ValueError("the coin names a share of inquiries between nought and one")
        if type(every) is not int or every < 1:
            raise ValueError("the weights are fitted again after a positive number of names")
        self.namer, self.believed, self.start, self.pull = namer, float(believed), float(start), float(pull)
        self.coin, self.every, self._learns = float(coin), every, True
        self.kernel = native.required("asking")
        self.book = self.kernel.open_trust(self.believed, self.start, self.pull, every, self.coin, self.STEPS, self.TOLERANCE, seed)
        # The numbers of the sources, of which the namer is the first, and what they number.
        self.numbers: tuple[dict[Hashable, int], list[Hashable]] = ({namer: 0}, [namer])

    @property
    def learns(self) -> bool:
        """Whether names are kept and the coin is tossed."""
        return self._learns

    @learns.setter
    def learns(self, learns: bool) -> None:
        self._learns = learns
        self.kernel.set_learns(self.book, learns)

    @property
    def weights(self) -> Mapping[Hashable, float]:
        """The weight of each source the latest fit learned, or the weights given since; a source absent is at
        ``start``."""
        weights = self.kernel.give_weights(self.book, len(self.numbers[1]))
        return Reported({source: weight for source, weight in zip(self.numbers[1], weights) if weight == weight})

    @weights.setter
    def weights(self, weights: Mapping[Hashable, float]) -> None:
        self.kernel.set_weights(self.book, self.numbers, tuple(weights), array("d", weights.values()))

    @property
    def named(self) -> array[int]:
        """The answer named right at each name kept, in order."""
        return array("q", self.kernel.give_named(self.book))

    def tossed(self) -> bool:
        """Whether the inquiry now beginning is one the coin names."""
        return self.kernel.toss(self.book)

    def chances(self, said: Mapping[Hashable, Sequence[float]]) -> list[float]:
        """The chance of each answer, from what each source said."""
        with refusing(self.kernel):
            return self.kernel.trusted_chances(self.book, self.numbers, tuple(said), tuple(said.values()))

    def note(self, said: Mapping[Hashable, Sequence[float]], named: int) -> None:
        """Keep that where the sources had said ``said``, the answer ``named`` was named as right."""
        name = self.book, self.numbers, tuple(said), tuple(said.values()), named
        with refusing(self.kernel):
            if not states(self, Trust, "fit"):
                self.kernel.note_name(*name)
            elif self.kernel.keep_name(*name):
                self.fit()

    def fit(self) -> None:
        """Fit the weights to the names kept (Newton's steps on a likelihood with one summit)."""
        with refusing(self.kernel):
            self.kernel.fit_trust(self.book)

    def fixed(self) -> Trust:
        """The trust as it stands, as one that keeps no further names and tosses no coin."""
        kept = Trust(self.namer, self.believed, self.start, self.pull)
        kept.weights, kept.learns = self.weights, False
        return kept


class Promise:
    """What inquiries were promised against what they came to hold (§76.19).

    At its first place an inquiry is promised what following the rule from there is paid. A promise that is
    right does not drift: in the mean it is what the last place holds, the chance of the answer given there,
    less the charges paid on the way. Both are the asker's own figures, so the mean difference over the
    inquiries made says, with no word on what was right, how far the record promises too much. An inquiry in
    which an asking was made otherwise than by the rule is left out."""

    def __init__(self) -> None:
        self._kernel: Any = native.required("asking")
        self.book = self._kernel.open_promise()

    @property
    def inquiries(self) -> int:
        """How many inquiries were counted."""
        return self._kernel.promised_inquiries(self.book)

    def begun(self, promised: float) -> None:
        """An inquiry begins, promised ``promised``; the one before it is counted as it last stood."""
        self._kernel.begin_promise(self.book, promised)

    def holds(self, held: float) -> None:
        """The inquiry in hand now holds ``held``: the chance of its best answer less the charges paid so far."""
        self._kernel.hold_promise(self.book, held)

    def void(self) -> None:
        """The inquiry in hand is left out."""
        self._kernel.leave_out_promise(self.book)

    @property
    def over(self) -> float:
        """By how much, in the mean of the inquiries counted, the promise stood above what was then held."""
        return self._kernel.promised_over(self.book)

    def of(self, promised: float) -> float:
        """``promised`` less what promises have so far stood too high."""
        return promised - self.over
