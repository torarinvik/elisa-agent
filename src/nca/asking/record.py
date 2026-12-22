"""The record of askings and what it says each is worth (§76.13, §76.15, §76.18, §76.20, §76.21)."""
from __future__ import annotations

from array import array
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Protocol

import numpy as np

from nca import native
from nca.abi import Request
from nca.asking import reference

_KERNEL = native.load("stats") or reference


class _Over:
    def __repr__(self) -> str:
        return "OVER"


OVER = _Over()
"""The place an inquiry is recorded as led to when it ended while an asking was being served (§76.21)."""


@dataclass(frozen=True)
class Standing:
    """How an inquiry stands (§76.13): the chance of each of its answers, and what they are (left ``None``, an
    answer is its place among the chances); the place it has come to, which is whatever says what has been asked
    so far; and for each asking still open there, under whatever names it, the request that makes it. ``said``
    is what each source has said so far, a number for every answer, larger for an answer it speaks for: given
    to an asker that holds a ``Trust``, the chances are made from it and ``chances`` is not read (§76.17)."""

    chances: Sequence[float]
    place: Hashable
    open: Mapping[Hashable, Request] = field(default_factory=dict)
    hypotheses: Sequence[object] | None = None
    said: Mapping[Hashable, Sequence[float]] | None = None


class Inquiry(Protocol):
    """Whatever is being found out: it says how it stands, and takes what an asking gave (``None`` where the
    kernel could give nothing), after which it stands at a later place."""

    def standing(self) -> Standing: ...

    def take(self, asking: Hashable, answer: object) -> None: ...


def _chance(chance: float) -> float:
    if not 0.0 <= chance <= 1.0:
        raise ValueError("a chance must lie between nought and one")
    return float(chance)


class Askings:
    """Recorded askings (§76.13): how often, at a place with the best chance in one band, an asking led to a
    later place with the best chance in another band. ``bands`` equal bands divide the chances from nought to
    one. ``counts`` holds, for each place, asking and later place, a table with a row for each band before and
    a column for each band after; it may be given whole, as a record made elsewhere. ``answers`` holds, for
    each place and band, how many answers given there were judged and what share they were paid (§76.20).
    Both are copies: the record itself lies in flat tables, which the native kernel counts in and values."""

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
        """The record as the kernel reads it."""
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
        """The band a chance falls in; of several chances, each one's."""
        chance = np.asarray(chance, dtype=np.float64)
        if not ((chance >= 0.0) & (chance <= 1.0)).all():
            raise ValueError("a chance must lie between nought and one")
        return np.minimum((chance * self.bands).astype(np.int64), self.bands - 1)

    def note(self, place: Hashable, chance: float | np.ndarray, asking: Hashable, then: Hashable,
             after: float | np.ndarray) -> None:
        """Record that at ``place``, with the best chance ``chance``, ``asking`` was asked and led to the place
        ``then`` with the best chance ``after``; or as many such askings as there are chances given."""
        before, later = (np.atleast_1d(np.asarray(chances, dtype=np.float64)) for chances in (chance, after))
        if not all(((chances >= 0.0) & (chances <= 1.0)).all() for chances in (before, later)):
            raise ValueError("a chance must lie between nought and one")
        if before.shape != later.shape or before.ndim != 1:
            raise ValueError("each asking recorded needs one chance before and one after")
        size = self.bands * self.bands
        at = self._way(place, asking, then) * size
        with memoryview(self._counts) as counts:
            _KERNEL.asking_note(counts[at:at + size], self.bands, np.ascontiguousarray(before), np.ascontiguousarray(later))
        self.noted += len(before)

    def judged(self, place: Hashable, chance: float, paid: float) -> None:
        """Record that an answer given at ``place`` with the best chance ``chance`` was paid the share ``paid``."""
        if not 0.0 <= paid <= 1.0:
            raise ValueError("an answer is paid a share between nought and one")
        chance = _chance(chance)
        at = 2 * self._place(place) * self.bands
        with memoryview(self._answers) as answers:
            _KERNEL.asking_judge(answers[at:at + 2 * self.bands], self.bands, chance, float(paid))
        self._judged[place] = None
        self.noted += 1

    def seen(self, place: Hashable, chance: float, asking: Hashable) -> float:
        """How many times ``asking`` was recorded at ``place`` with the best chance in the band of ``chance``."""
        chance, option = _chance(chance), self._options.get((place, asking))
        return 0.0 if option is None else float(_KERNEL.asking_times(self._tables(), option, chance))

    def visits(self, place: Hashable, chance: float) -> float:
        """How many times an inquiry stood at ``place`` with the best chance in the band of ``chance`` and
        asked or gave an answer that was judged."""
        chance, number = _chance(chance), self._places.get(place)
        return 0.0 if number is None else float(_KERNEL.asking_visits(self._tables(), number, chance))

    def worth(self, charge: float | Mapping[Hashable, float]) -> Worth:
        """What the askings recorded so far are worth where each is charged the share ``charge``, or each its
        own share where ``charge`` gives one for each asking."""
        return Worth(self, charge)


class Worth:
    """What each recorded asking is worth at each place, under a charge for each asking (§76.13, §76.15).

    An asking is charged a share of what is to be had (§76.11) and is worth, less that, what is had at the place
    it leads to: there the larger of the best answer's chance and what the best asking is worth. ``charge`` is
    one share for every asking, or gives each recorded asking its own, whoever serves it. Where the stated
    chances are known to be off, ``read`` gives for a stated chance the chance it stands for, and the record,
    kept by stated chances, is valued by those. ``price`` gives, for an asking kept to a limit, what is added
    to its charge where the rule weighs it (§76.18): ``of`` is the worth so weighed, and ``had`` is what
    following that rule is paid at the charges alone. Where answers given at a place were judged, answering
    there is had at the share they were paid, pulled toward the chance with the weight of ``pull`` answers
    (§76.20).
    A band's chance is taken at its middle. An asking never recorded at a place with the chance in a band has
    no worth there, which is not the same as being worth nothing. Recorded askings may lead back to a place
    they came from (§76.22): every place begins at what answering there is had and the step of §76.13 is
    swept, at most ``sweeps`` times, until nothing moves by more than a billionth, which gives what is had by
    asking any finite number of times. An asking the record values no higher than answering in its band is
    never worth more than the answer at the chance in hand, so one that leads back to where the inquiry
    stood and shows nothing new is not taken.

    Given ``told``, an option that takes more must be told apart to be taken (§76.23): ``offer`` walks the
    answer and then the open askings in the order given, the plainer first, and leaves the one it holds for
    the next only where that is worth more by over ``told`` standard errors of the difference, each counted
    from the scatter of what was had where the asking led, or of what the answers judged were paid."""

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
        self.told, self._told = told, -1.0 if told is None else float(told)
        self.bands, self.charge, self.price = askings.bands, float(charge) if own is None else own, dict(price or {})
        self.read, self.pull, self._askings = read, float(pull), askings
        middles = (np.arange(self.bands) + 0.5) / self.bands
        if read is not None:  # the stated chance of a band read as the chance it stands for (§76.16)
            middles = np.ascontiguousarray(read(middles), dtype=np.float64)
        places, options = len(askings._places), len(askings._options)
        cells = np.empty((places + 3 * options) * self.bands)
        _KERNEL.asking_value(askings._tables(), array("d", (self.charged(asking) for _, asking in askings._options)),
                             array("d", (self.price.get(asking, 0.0) for _, asking in askings._options)),
                             middles, self.pull, sweeps, cells)
        self._valued = dict(bands=self.bands, places=places, options=options, pull=self.pull, cells=cells)
        self._at: dict[Hashable, array[int]] = {}  # the options of each place, in the order recorded
        for option, (place, _) in enumerate(askings._options):
            self._at.setdefault(place, array("q")).append(option)

    def charged(self, asking: Hashable) -> float:
        """The share ``asking`` is charged."""
        return self.charge[asking] if isinstance(self.charge, dict) else self.charge

    def _standing(self, place: Hashable, chance: float) -> tuple[dict[str, object], int, float, float]:
        """The valued record beside the answers judged by now, the place's number and the chance, as stated and as
        read. A place nothing was recorded at is numbered past all others."""
        chance = _chance(chance)
        return ({**self._valued, "answers": self._askings._answers},
                self._askings._places.get(place, len(self._askings._places)), chance,
                chance if self.read is None else float(self.read(np.array(chance))))

    def _option(self, place: Hashable, asking: Hashable) -> int | None:
        """The number of an asking recorded at ``place`` by the time the record was valued."""
        option = self._askings._options.get((place, asking))
        return option if option is not None and option < self._valued["options"] else None

    def of(self, place: Hashable, chance: float, asking: Hashable) -> float | None:
        """What ``asking`` is worth at ``place`` where the best answer has the chance ``chance``; ``None`` where
        it was never recorded there with such a chance."""
        standing, option = self._standing(place, chance), self._option(place, asking)
        if option is None:
            return None
        offer = _KERNEL.asking_offer(*standing, array("q", (option,)), -1.0)
        return None if offer["choice"] < 0 else float(offer["worth"])

    def answer(self, place: Hashable, chance: float) -> float:
        """What answering at ``place`` with the best answer at ``chance`` is had: the chance as read, or where
        answers given there were judged, the share they were paid pulled toward it."""
        return float(_KERNEL.asking_answer(*self._standing(place, chance)))

    def had(self, place: Hashable, chance: float) -> float:
        """What is had at ``place`` with the best answer at ``chance``: the larger of that chance, as read, and
        what the best asking recorded there is worth; where askings have a price, what is paid at the charges
        by taking whichever of them the rule, weighing the prices too, takes."""
        return float(_KERNEL.asking_had(*self._standing(place, chance), self._at.get(place, array("q")), self._told))

    def offer(self, place: Hashable, chance: float, open: Iterable[Hashable]) -> tuple[float, Hashable] | None:  # noqa: A002
        """The asking among ``open`` to set beside the answers at ``place`` with the best answer at ``chance``,
        with its worth: the one worth most, the first of equals; or, where options must be told apart, the
        last in the order given that was told apart from the one held before it, the answer first. ``None``
        where no asking open was recorded there or none was told apart."""
        known = [(option, asking) for asking in open if (option := self._option(place, asking)) is not None]
        offer = _KERNEL.asking_offer(*self._standing(place, chance), array("q", (option for option, _ in known)), self._told)
        return None if offer["choice"] < 0 else (float(offer["worth"]), known[offer["choice"]][1])
