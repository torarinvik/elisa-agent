"""Wholes judged by their parts (THEORY §57).

A situation is split into parts, each of a sort, and a whole is good when
every part is. One learner serves all the parts of a sort, each read at its
own slots, so what is taught of one part holds of the others. The split and
the sorts are the caller's.

``InTurn`` hears several choosers in turn, a later one only where the earlier
leave candidates level (§60.5).
"""

from collections.abc import Callable, Hashable, Iterable, Mapping, Sequence
from itertools import accumulate
from random import Random
from typing import Any, Protocol

import numpy as np

from nca import native
from nca.learning.inquiry import Inquiry

Parts = Mapping[Hashable, tuple[Hashable, Any]]
"""What is seen of each named part of a situation, with the part's sort."""


class Learner(Protocol):
    def votes(self, situation: Any, action: Hashable) -> tuple[float, float]: ...

    def judge(self, situation: Any, action: Hashable, good: bool) -> None: ...

    def unmet(self, situation: Any, action: Hashable, together: int = 1) -> int: ...


class Whole:
    """Chooses the whole with the fewest parts judged bad, and is corrected part by part.

    The learners may be any Python objects, and every part they are asked about crosses into Python and back. With
    cheap learners that is about 30 % slower than a loop in Python. Where one coded ``Inquiry`` serves all parts,
    ``CodedWhole`` makes three to five times as many rounds as such a loop; a sustained run belongs in Elisa
    (``InquiredWholes``) or C (``elisa_agent_wholes_weigh`` and its kin).
    """

    def __init__(self, parts: Callable[[Any], Parts], learners: Mapping[Hashable, Learner], together: int = 1) -> None:
        """``together`` is how many readings at once may mark a part as showing what no good part has."""
        self.parts, self.learners, self.together = parts, learners, together

    def _laid(self, pairs: Iterable[tuple[Any, Hashable]]) -> tuple[list[int], list[int], list[tuple[Any, ...]]]:
        """The parts of each situation, a number for the name of each, and where the parts of each situation end."""
        calls = {sort: (learner.votes, learner.judge, learner.unmet) for sort, learner in self.learners.items()}
        numbers: dict[Hashable, int] = {}
        split = [(self.parts(situation), action) for situation, action in pairs]
        return ([numbers.setdefault(name, len(numbers)) for parts, _ in split for name in parts],
                list(accumulate(len(parts) for parts, _ in split)),
                [(part, *calls[part[0]], part[1], action) for parts, action in split for part in parts.values()])

    def _against(self, pairs: Sequence[tuple[Any, Hashable]]) -> list[float]:
        return native.required("wholes").against(*self._laid(pairs))

    def against(self, situation: Any, action: Hashable) -> tuple[int, float]:
        """The parts judged bad, and how far the votes against all the parts outweigh those for them."""
        count, weight = self._against([(situation, action)])
        return int(count), weight

    def choose(self, pairs: Sequence[tuple[Any, Hashable]], guesses: Random) -> int:
        return guesses.choice(_level(self._against(pairs), len(pairs)))

    def correct(self, proposed: Any, right: Any, action: Hashable) -> None:
        """Record a takeover: every part of ``right`` is good, and of the parts ``proposed`` has otherwise, the
        ones the learner has least ground to hold good are bad.

        Some differing part is bad (§57.3). Once the parts of ``right`` are recorded, the differing parts are
        ranked by the learner's votes and, among equals, by how much they show that no good part has shown; only
        the lowest are judged bad. Where nothing tells the differing parts apart, all of them are.
        A part that only one of the two has is not judged: what differs there is that the part is present.
        """
        native.required("wholes").correct(*self._laid([(proposed, action), (right, action)]), self.together)

    def study(self, wholes: Sequence[Any], right: int, action: Hashable) -> None:
        """Record what every whole offered tells once the right one is known (§57.5).

        Each part has one good value, the rest being as shown: every part of the right whole is good, and a
        part any other whole has otherwise is bad. Only what the votes do not already give is recorded. A
        part that only one of the two has is not judged.
        """
        native.required("wholes").study(*self._laid((whole, action) for whole in wholes), range(len(wholes))[right])


def _level(scores: Sequence[float], rows: int) -> list[int]:
    """The places of the least of several rows of numbers."""
    kernel = native.required("wholes")
    try:
        return kernel.level(scores, rows)
    except kernel.PartError as error:
        raise ValueError("a choice is among candidates, each with as many numbers against it") from error


class CodedWhole:
    """Wholes given as rows of codes whose parts one coded learner serves, each call one step into native code.

    Of a round, one choice among six wholes and one lesson, Python's share of the time was 48 % with 5 parts of
    4 probes each, 17 % with 40 of 4 and 5.1 % with 200 of 12.

    Wholes lie end to end: ``rows`` has a row of readings for each part, ``names`` a number for its name, which no
    other part of its whole has, and ``ends`` tells after which row each whole ends."""

    def __init__(self, learner: Inquiry, together: int = 1) -> None:
        learner._expect_codes()
        self.learner, self.together = learner, together

    def _asked(self, function: str, rows: np.ndarray, names: np.ndarray, ends: np.ndarray, *rest: Any) -> None:
        kernel = self.learner._kernel
        if rows.dtype != np.int64 or rows.ndim != 2 or rows.shape[1] != len(self.learner.probes):
            raise ValueError(f"the parts are int64 rows of {len(self.learner.probes)} readings")
        try:
            getattr(kernel, function)(self.learner._learner, np.ascontiguousarray(names, dtype=np.int64),
                                      np.ascontiguousarray(ends, dtype=np.int64), np.ascontiguousarray(rows).ravel(), *rest)
        except kernel.PartError as error:
            raise ValueError("the parts, their codes and names and the ends of the wholes do not fit") from error

    def against(self, rows: np.ndarray, names: np.ndarray, ends: np.ndarray, actions: Sequence[Hashable]) -> np.ndarray:
        """For each whole the two numbers of ``Whole.against``, in a row."""
        numbers = np.fromiter(map(self.learner._numbers.__getitem__, actions), dtype=np.int64, count=len(actions))
        against = np.zeros((len(numbers), 2))
        self._asked("wholes_weigh", rows, names, ends, numbers, against.ravel())
        return against

    def correct(self, rows: np.ndarray, names: np.ndarray, ends: np.ndarray, action: Hashable) -> None:
        """``Whole.correct`` of two wholes, the one proposed and the right one."""
        self._taught("wholes_correct", rows, names, ends, self.learner._numbers[action], self.together)

    def study(self, rows: np.ndarray, names: np.ndarray, ends: np.ndarray, right: int, action: Hashable) -> None:
        self._taught("wholes_study", rows, names, ends, right, self.learner._numbers[action])

    def _taught(self, function: str, *asked: Any) -> None:
        try:
            self._asked(function, *asked)
        finally:
            self.learner._ask_anew()


class Chooser(Protocol):
    def against(self, situation: Any, action: Hashable) -> tuple[float, ...]: ...


class InTurn:
    """Choosers heard in turn: what a later one holds against a candidate counts only among the candidates the
    earlier ones hold level (§60.5)."""

    def __init__(self, *choosers: Chooser) -> None:
        self.choosers = choosers

    def against(self, situation: Any, action: Hashable) -> tuple[float, ...]:
        """What each chooser holds against the candidate, the earlier chooser's first."""
        return tuple(held for chooser in self.choosers for held in chooser.against(situation, action))

    def choose(self, pairs: Sequence[tuple[Any, Hashable]], guesses: Random) -> int:
        scores = [self.against(situation, action) for situation, action in pairs]
        if len(set(map(len, scores))) > 1:
            raise ValueError("the choosers hold as many numbers against each candidate")
        return guesses.choice(_level([float(held) for score in scores for held in score], len(scores)))
