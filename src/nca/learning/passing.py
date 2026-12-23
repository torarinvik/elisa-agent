"""Pass a skill along a chain of learners, lessons counted by what was paid (THEORY §81).

A pupil is taught through runs. A run yields lessons and ends paid or not. Only the
lessons of a paid run are kept, and teaching goes on until a count of paid runs is
met, so that a pupil of a teacher who sometimes fails is taught as many lessons as a
pupil of one who never does (§81.3). The error of such a chain then stays under a
level that does not grow with its length (``NCA.passed_on_error_bounded``,
``NCA.first_shortfall_fades``), where a chain that keeps whatever it is shown has no
such level (``NCA.nothing_recovered_grows``).

``Cost`` keeps the account of §81.4, by which teaching is compared with learning
alone. What a run is, what a lesson is and how a learner learns are the caller's.
"""

from array import array
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import chain
from typing import Any, Generic, NoReturn, TypeVar

from nca import native

Lesson = TypeVar("Lesson")
Learner = TypeVar("Learner")
Run = Callable[[], tuple[Iterable[Lesson], bool]]
"""Play one run with the pupil as it now is: the lessons it yields and whether it was paid."""


@dataclass(frozen=True)
class Cost:
    """Passes of one frame through one net, and messages between learners (§81.4)."""

    acted: int = 0
    learned: int = 0
    messages: int = 0

    @property
    def total(self) -> int:
        return self.acted + self.learned + self.messages

    def __add__(self, other: "Cost") -> "Cost":
        return Cost(self.acted + other.acted, self.learned + other.learned, self.messages + other.messages)


@dataclass(frozen=True)
class Counted:
    """What a teaching to a count came to: runs played, runs paid, lessons kept and dropped,
    and whether the count was met before the limit."""

    played: int
    paid: int
    kept: int
    dropped: int
    met: bool


def teach_to_count(run: Run[Lesson], keep: Callable[[Lesson], None], count: int, limit: int,
                   after: Callable[[], None] | None = None) -> Counted:
    """Play runs until ``count`` of them were paid or ``limit`` were played, keeping the
    lessons of paid runs only. ``after`` is called when a run has ended and its lessons
    are kept or dropped, which is where a learner that learns between runs does so."""
    if type(count) is not int or type(limit) is not int or not 0 < count <= limit:
        raise ValueError("the count must be a positive integer no greater than the limit")
    lessons: list[tuple[Lesson, ...]] = []
    played, paid, kept, dropped = native.required("passing").teach_to_count((run, keep, after, lessons), count, limit)
    return Counted(played, paid, kept, dropped, paid == count)


class Chain(Generic[Learner]):
    """Learners taught one by the one before, the first by ``first``."""

    def __init__(self, first: Learner, taught_by: Callable[[Learner], Learner]) -> None:
        self._first, self._taught_by = first, taught_by

    def learners(self, links: int) -> list[Learner]:
        """The ``links`` learners after the first teacher, each taught by the one before."""
        if type(links) is not int or links < 0:
            raise ValueError("the number of links must be a nonnegative integer")
        learners = [self._first]
        native.required("passing").teach_chain(self._taught_by, learners, links)
        return learners[1:]


def _ratios(function: str, reason: str, *arguments: Any) -> list[Fraction]:
    """The ratios that the kernel answers, two integers each."""
    kernel = native.required("passing")
    try:
        numbers = iter(getattr(kernel, function)(*arguments))
    except kernel.RatioError as error:
        _refuse(error.variant, reason)
    return list(map(Fraction, numbers, numbers))


def _refuse(variant: str, reason: str) -> NoReturn:
    if variant == "Large":
        raise OverflowError("a ratio does not fit 64-bit integers") from None
    raise ValueError(reason) from None


def _numbers(scores: Iterable[Fraction]) -> array[int]:
    """The integers above and below each ratio."""
    return array("q", chain.from_iterable(map(Fraction.as_integer_ratio, scores)))


def level(recovered: Fraction, shortfall: Fraction) -> Fraction:
    """The least error no learner of a chain passes once under it (Theorem 81.1)."""
    return _ratios("level", "the share recovered must lie in (0, 1] and the shortfall be nonnegative",
                   _numbers((recovered,)), _numbers((shortfall,)))[0]


def teaching_gain(alone: Cost | None, taught: Cost, budget: Cost | None = None) -> tuple[Fraction, bool]:
    """Cost alone over cost taught, each to first reaching the bar, and whether it is exact.
    Where the learner alone never reached the bar inside ``budget``, the gain is at least
    the budget over the cost taught, and is given as not exact."""
    compared = budget if alone is None else alone
    if compared is None:
        raise ValueError("a learner that never reached the bar needs the budget it was given")
    return _ratios("gain", "a taught pupil has a positive cost", compared.total, taught.total)[0], alone is not None


def carry_on(scores: Sequence[Fraction]) -> list[Fraction]:
    """For each link, the pupil's score over its teacher's."""
    return _ratios("carried", "a teacher's score must be positive", _numbers(scores))
