"""The record of askings and what it says each is worth (§76.13, §76.15, §76.18, §76.20, §76.21)."""
from __future__ import annotations

import math
from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from functools import cache, lru_cache
from typing import Any, Protocol

import numpy as np

from nca import native
from nca.abi import Request

CHARGE, TRIES, LIMIT, PRICE = range(4)
"""Which number of an asking the kernel's ``set_shares`` is given."""
_NONE: frozenset[str] = frozenset()
_NOTHING: Mapping[str, object] = {}
_CHANCE = "a chance must lie between nought and one"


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


@lru_cache(maxsize=256)
def _stated_by(kind: type, base: type) -> frozenset[str]:
    return frozenset(name for name in _methods_of(base) if getattr(kind, name, None) is not getattr(base, name))


@cache
def _methods_of(base: type) -> frozenset[str]:
    return frozenset(name for name in vars(base) if not name.startswith("_"))


def stated(own: object, base: type) -> frozenset[str]:
    """Which methods of ``base`` an object states itself, in its class or as attributes of its own."""
    methods = _methods_of(base)
    by_class = _NONE if type(own) is base else _stated_by(type(own), base)
    given = getattr(own, "__dict__", _NOTHING)
    return by_class if methods.isdisjoint(given) else by_class | methods.intersection(given)


def states(own: object, base: type, *names: str) -> bool:
    """Whether an object states one of these methods itself."""
    return not stated(own, base).isdisjoint(names)


def refuse_own(own: object, base: type, *names: str) -> None:
    """Refuse a class that states anew what the kernel works out by itself, and so would not be asked for."""
    for name in names:
        if states(own, base, name):
            raise TypeError(f"{type(own).__name__}.{name} would not be asked for: the kernel works out {base.__name__}.{name} itself")


class Askings:
    """Recorded askings (§76.13): how often, at a place with the best chance in one band, an asking led to a
    later place with the best chance in another band. ``bands`` equal bands divide the chances from nought to
    one. ``counts`` holds, for each place, asking and later place, a table with a row for each band before and
    a column for each band after. ``answers`` holds, for each place and band, how many answers given there were
    judged and what share they were paid (§76.20). Both are copies, and may be given whole, as a record made
    elsewhere. The kernel ``asking`` keeps the record. Places and askings are told apart as keys of a dictionary, so
    ``1`` and ``True`` are one. A class may state ``note``, ``judged``, ``seen`` and ``visits`` anew."""

    def __init__(self, bands: int = 50, counts: Mapping[tuple[Hashable, Hashable, Hashable], np.ndarray] | None = None,
                 answers: Mapping[Hashable, np.ndarray] | None = None) -> None:
        refuse_own(self, Askings, "band", "noted", "counts", "answers")
        if type(bands) is not int or bands < 1:
            raise ValueError("the chances must be divided into a positive number of bands")
        self.bands, self.kernel = bands, native.required("asking")
        self.book = self.kernel.open_askings(bands)
        # The numbers of places and of askings, and after each what they number.
        self.numbers: tuple[dict[Hashable, int], list[Hashable], dict[Hashable, int], list[Hashable]] = ({}, [], {}, [])
        for key, table in (counts or {}).items():
            if len(key) != 3 or np.shape(table) != (bands, bands):
                raise ValueError("a record of askings needs a square table of counts for a place, an asking and a later place")
            self._restored(self.kernel.restore_askings, *key, table)
        for place, table in (answers or {}).items():
            self._restored(self.kernel.restore_answers, place, table)

    def _restored(self, restore: Callable[..., None], *given: Any) -> None:
        try:
            restore(self.book, self.numbers, *given[:-1], np.array(given[-1], dtype=np.float64).reshape(-1))
        except self.kernel.AskerError as error:
            raise ValueError("a record of askings needs a square table of counts for a place, an asking and a later place, "
                             "and of answers a count and a share for each band") from error

    @property
    def noted(self) -> int:
        """How many askings and judged answers were noted."""
        return self.kernel.count_noted(self.book)

    @property
    def counts(self) -> dict[tuple[Hashable, Hashable, Hashable], np.ndarray]:
        tables = np.array(self.kernel.give_counts(self.book), dtype=np.float64).reshape(-1, self.bands, self.bands)
        return dict(zip(self.kernel.way_keys(self.book, self.numbers), tables))

    @property
    def answers(self) -> dict[Hashable, np.ndarray]:
        tables = np.array(self.kernel.give_answers(self.book), dtype=np.float64).reshape(-1, self.bands, 2)
        judged = self.kernel.judged_places(self.book)
        return dict(zip(map(self.numbers[1].__getitem__, judged), tables[judged]))

    def band(self, chance: float | np.ndarray) -> np.ndarray:
        """The band a chance falls in; of several chances, each one's."""
        chance = np.asarray(chance, dtype=np.float64)
        if not ((chance >= 0.0) & (chance <= 1.0)).all():
            raise ValueError(_CHANCE)
        return np.minimum((chance * self.bands).astype(np.int64), self.bands - 1)

    def note(self, place: Hashable, chance: float | np.ndarray, asking: Hashable, then: Hashable,
             after: float | np.ndarray) -> None:
        """Record that at ``place``, with the best chance ``chance``, ``asking`` was asked and led to the place
        ``then`` with the best chance ``after``; or as many such askings as there are chances given."""
        before, later = (np.atleast_1d(np.asarray(chances, dtype=np.float64)) for chances in (chance, after))
        if before.shape != later.shape or before.ndim != 1:
            raise ValueError("each asking recorded needs one chance before and one after")
        with refusing(self.kernel):
            self.kernel.note_askings(self.book, self.numbers, place, asking, then, np.ascontiguousarray(before), np.ascontiguousarray(later))

    def judged(self, place: Hashable, chance: float, paid: float) -> None:
        """Record that an answer given at ``place`` with the best chance ``chance`` was paid the share ``paid``."""
        if not 0.0 <= paid <= 1.0:
            raise ValueError("an answer is paid a share between nought and one")
        with refusing(self.kernel):
            self.kernel.judge_answer(self.book, self.numbers, place, chance, paid)

    def seen(self, place: Hashable, chance: float, asking: Hashable) -> float:
        """How many times ``asking`` was recorded at ``place`` with the best chance in the band of ``chance``."""
        with refusing(self.kernel):
            return self.kernel.count_askings(self.book, self.numbers, place, chance, asking)

    def visits(self, place: Hashable, chance: float) -> float:
        """How many times an inquiry stood at ``place`` with the best chance in the band of ``chance`` and
        asked or gave an answer that was judged."""
        with refusing(self.kernel):
            return self.kernel.count_visits(self.book, self.numbers, place, chance)

    def worth(self, charge: float | Mapping[Hashable, float]) -> Worth:
        """What the askings recorded so far are worth where each is charged the share ``charge``, or each its
        own share where ``charge`` gives one for each asking."""
        return Worth(self, charge)


class refusing:  # noqa: N801
    """Has what the kernel refuses of askings raised as a ``ValueError``."""

    __slots__ = ("kernel",)

    def __init__(self, kernel: Any) -> None:
        self.kernel = kernel

    def __enter__(self) -> None:
        pass

    def __exit__(self, kind: type[BaseException] | None, error: BaseException | None, trace: object) -> None:
        if kind is self.kernel.AskerError:
            raise ValueError(_REFUSED.get(getattr(error, "variant", ""), _CHANCE)) from error


_REFUSED = {"Setting": _CHANCE, "Charge": "each recorded asking needs its charge",
            "Words": "each source says one number for each of the same answers, and one of them is named",
            "Unrecorded": "an asking offered must be open, and recorded there where the record is to say what is had by it",
            "Unfit": "no weights fit the names kept"}


def uses_of(askings: Askings, charge: float | Mapping[Hashable, float], tries: int | Mapping[Hashable, int], every: int = 1,
            step: float = 1.0, told: float | None = None) -> Any:
    """The kernel's record of what each asking is charged and how often it is tried."""
    if told is not None and not told >= 0.0:
        raise ValueError("options are told apart by a number of standard errors that is not negative")
    kernel, own = askings.kernel, isinstance(charge, Mapping)
    try:
        uses = kernel.open_learning(math.nan if isinstance(charge, Mapping) else charge,
                                    0 if isinstance(tries, Mapping) else tries, every, step, -1.0 if told is None else told)
        if isinstance(charge, Mapping):
            kernel.set_shares(uses, askings.numbers, CHARGE, dict(charge))
    except kernel.AskerError as error:
        raise ValueError("the charge for an asking must be a share between nought and one") from error
    if not own and charge != charge:
        raise ValueError("the charge for an asking must be a share between nought and one")
    if isinstance(tries, Mapping):
        kernel.set_shares(uses, askings.numbers, TRIES, dict(tries))
    return uses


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
    from the scatter of what was had where the asking led, or of what the answers judged were paid.

    A class may state its own ``offer``, ``answer``, ``of``, ``had`` and ``charged``. ``Unsure`` asks these at every
    step, and what a method here is made from follows them: ``offer`` goes by ``of`` and ``answer``, ``had`` by
    ``offer`` and ``answer``, and the record is valued at ``charged``. A class whose ``offer`` names askings never
    recorded at a place states ``had`` as well if promises are to be kept against it.

    ``uses`` is a kernel's record of the charges and prices that is there already."""

    def __init__(self, askings: Askings, charge: float | Mapping[Hashable, float],
                 read: Callable[[np.ndarray], np.ndarray] | None = None, price: Mapping[Hashable, float] | None = None,
                 pull: float = 8.0, sweeps: int = 1000, told: float | None = None, uses: Any = None) -> None:
        if not pull > 0.0:
            raise ValueError("judged answers are pulled toward the chance with a positive weight")
        if type(sweeps) is not int or sweeps < 1:
            raise ValueError("the record is swept a positive number of times")
        self.askings, self.kernel, self.bands, self.told, self.read, self.pull = askings, askings.kernel, askings.bands, told, read, float(pull)
        self.charge = dict(charge) if isinstance(charge, Mapping) else float(charge)
        self.price = dict(price or {})
        if states(self, Worth, "charged"):
            if uses is not None:
                raise TypeError("a worth that states its own charges can't go by a record of charges that is there already")
            charge = {asking: self.charged(asking) for asking in {way[1]: None for way in self.kernel.way_keys(askings.book, askings.numbers)}}
        self.uses = uses if uses is not None else uses_of(askings, charge, 0, told=told)
        if uses is None and self.price:
            try:
                self.kernel.set_shares(self.uses, askings.numbers, PRICE, self.price)
            except self.kernel.AskerError as error:
                raise ValueError("the price of an asking is not negative") from error
        middles = (np.arange(self.bands) + 0.5) / self.bands
        if read is not None:  # the stated chance of a band read as the chance it stands for (§76.16)
            middles = np.ascontiguousarray(read(middles), dtype=np.float64)
        with refusing(self.kernel):
            self.worths = self.kernel.value_askings(self.uses, askings.book, middles, self.pull, sweeps)

    def charged(self, asking: Hashable) -> float:
        """The share ``asking`` is charged."""
        return self.charge[asking] if isinstance(self.charge, dict) else self.charge

    def _recorded(self, place: Hashable, chance: float) -> tuple[Any, Any, Any, Hashable, float]:
        return self.worths, self.askings.book, self.askings.numbers, place, chance

    def _standing(self, place: Hashable, chance: float) -> tuple[Any, Any, Any, Hashable, float, float]:
        """What the kernel is told of where an inquiry stands: the record, the place and the chance, as stated and as read."""
        return *self._recorded(place, chance), chance if self.read is None else float(self.read(np.array(chance)))

    def of(self, place: Hashable, chance: float, asking: Hashable) -> float | None:
        """What ``asking`` is worth at ``place`` where the best answer has the chance ``chance``; ``None`` where
        it was never recorded there with such a chance."""
        with refusing(self.kernel):
            worth: float = (self.kernel.worth_beside(*self._recorded(place, chance), self, asking) if states(self, Worth, "answer")
                            else self.kernel.worth_of(*self._standing(place, chance), asking))
        return None if math.isnan(worth) else worth

    def answer(self, place: Hashable, chance: float) -> float:
        """What answering at ``place`` with the best answer at ``chance`` is had: the chance as read, or where
        answers given there were judged, the share they were paid pulled toward it."""
        with refusing(self.kernel):
            return self.kernel.worth_of_answer(*self._standing(place, chance))

    def had(self, place: Hashable, chance: float) -> float:
        """What is had at ``place`` with the best answer at ``chance``: the larger of that chance, as read, and
        what the best asking recorded there is worth; where askings have a price, what is paid at the charges
        by taking whichever of them the rule, weighing the prices too, takes."""
        with refusing(self.kernel):
            if states(self, Worth, "offer", "of", "answer"):
                return self.kernel.had_by(*self._recorded(place, chance), self)
            return self.kernel.worth_had(*self._standing(place, chance))

    def offer(self, place: Hashable, chance: float, open: Iterable[Hashable]) -> tuple[float, Hashable] | None:  # noqa: A002
        """The asking among ``open`` to set beside the answers at ``place`` with the best answer at ``chance``,
        with its worth: the one worth most, the first of equals; or, where options must be told apart, the
        last in the order given that was told apart from the one held before it, the answer first. ``None``
        where no asking open was recorded there or none was told apart."""
        askings = tuple(open)
        with refusing(self.kernel):
            taken = (self.kernel.offer_by(*self._recorded(place, chance), self, askings) if states(self, Worth, "of", "answer")
                     else self.kernel.offer_asking(*self._standing(place, chance), askings))
        return None if taken["choice"] < 0 else (taken["worth"], askings[taken["choice"]])
