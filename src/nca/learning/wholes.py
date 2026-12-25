"""Wholes judged by their parts (THEORY §57).

A situation is split into parts, each of a sort, and a whole is good when
every part is. One learner serves all the parts of a sort, each read at its
own slots, so what is taught of one part holds of the others. The split and
the sorts are the caller's.

``InTurn`` hears several choosers in turn, a later one only where the earlier
leave candidates level (§60.5).
"""

from array import array
from collections.abc import Callable, Hashable, Mapping, Sequence
from operator import attrgetter
from random import Random
from typing import Any, Protocol

from nca import native
from nca.buffers import flat, room, wholes
from nca.held import Held
from nca.learning.inquiry import Inquiry

Parts = Mapping[Hashable, tuple[Hashable, Any]]
"""What is seen of each named part of a situation, with the part's sort."""


class Learner(Protocol):
    def votes(self, situation: Any, action: Hashable) -> tuple[float, float]: ...

    def judge(self, situation: Any, action: Hashable, good: bool) -> None: ...

    def unmet(self, situation: Any, action: Hashable, together: int = 1) -> int: ...


class Whole(Held, decided=("against",)):
    """Chooses the whole with the fewest parts judged bad, and is corrected part by part.

    The learners may be any Python objects, and every part they are asked about crosses into Python and back. With
    cheap learners that takes about as long as a loop in Python. Where one coded ``Inquiry`` serves all parts,
    ``CodedWhole`` makes three to five times as many rounds as such a loop; a sustained run belongs in Elisa
    (``InquiredWholes``) or C (``elisa_agent_wholes_weigh`` and its kin).
    """

    def __init__(self, parts: Callable[[Any], Parts], learners: Mapping[Hashable, Learner], together: int = 1) -> None:
        """``together`` is how many readings at once may mark a part as showing what no good part has."""
        self.parts, self.learners, self.together = parts, learners, together

    @property
    def _held(self) -> tuple[Any, ...]:
        """What the kernel asks, in the order in which it reads it (`WholeHeld`)."""
        return self.parts, self.learners, self.together, "votes", "judge", "unmet"

    def against(self, situation: Any, action: Hashable) -> tuple[int, float]:
        """The parts judged bad, and how far the votes against all the parts outweigh those for them."""
        count, weight = native.required("wholes").against(self._held, situation, action, [])
        return int(count), weight

    def choose(self, pairs: Sequence[tuple[Any, Hashable]], guesses: Random) -> int:
        """The place of a pair whose whole the least speaks against, one of those held level at random."""
        return guesses.choice(_places("least", self._held, tuple(map(tuple, pairs)), []))

    def correct(self, proposed: Any, right: Any, action: Hashable) -> None:
        """Record a takeover: every part of ``right`` is good, and of the parts ``proposed`` has otherwise, the
        ones the learner has least ground to hold good are bad.

        Some differing part is bad (§57.3). Once the parts of ``right`` are recorded, the differing parts are
        ranked by the learner's votes and, among equals, by how much they show that no good part has shown; only
        the lowest are judged bad. Where nothing tells the differing parts apart, all of them are.
        A part that only one of the two has is not judged: what differs there is that the part is present.
        """
        native.required("wholes").correct(self._held, (proposed, right), action, [], {})

    def study(self, wholes: Sequence[Any], right: int, action: Hashable) -> None:
        """Record what every whole offered tells once the right one is known (§57.5).

        Each part has one good value, the rest being as shown: every part of the right whole is good, and a
        part any other whole has otherwise is bad. Only what the votes do not already give is recorded. A
        part that only one of the two has is not judged.
        """
        native.required("wholes").study(self._held, tuple(wholes), range(len(wholes))[right], action, [], {})


def _places(function: str, *asked: Any) -> list[int]:
    """The places of the candidates that the kernel leaves level."""
    kernel = native.required("wholes")
    try:
        return getattr(kernel, function)(*asked)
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

    def _asked(self, function: str, rows: Any, names: Any, ends: Any, *rest: Any) -> None:
        kernel = self.learner._kernel
        try:
            codes, numbers, places = wholes(rows), wholes(names), wholes(ends)
        except (TypeError, OverflowError) as error:
            raise ValueError(f"the parts are int64 rows of {len(self.learner.probes)} readings, and their names and the ends of the "
                             "wholes whole numbers") from error
        if codes.ndim != 2 or codes.shape[1] != len(self.learner.probes):
            raise ValueError(f"the parts are int64 rows of {len(self.learner.probes)} readings")
        try:
            getattr(kernel, function)(self.learner._learner, numbers, places, flat(codes), *rest)
        except kernel.PartError as error:
            raise ValueError("the parts, their codes and names and the ends of the wholes do not fit") from error

    def against(self, rows: Any, names: Any, ends: Any, actions: Sequence[Hashable]) -> memoryview:
        """For each whole the two numbers of ``Whole.against``, in a row."""
        numbers = array("q", map(self.learner._numbers.__getitem__, actions))
        against = room("d", len(numbers), 2)
        self._asked("wholes_weigh", rows, names, ends, numbers, flat(against))
        return against

    def correct(self, rows: Any, names: Any, ends: Any, action: Hashable) -> None:
        """``Whole.correct`` of two wholes, the one proposed and the right one."""
        self._taught("wholes_correct", rows, names, ends, self.learner._numbers[action], self.together)

    def study(self, rows: Any, names: Any, ends: Any, right: int, action: Hashable) -> None:
        self._taught("wholes_study", rows, names, ends, right, self.learner._numbers[action])

    def _taught(self, function: str, *asked: Any) -> None:
        try:
            self._asked(function, *asked)
        finally:
            self.learner._ask_anew()


class Chooser(Protocol):
    def against(self, situation: Any, action: Hashable) -> tuple[float, ...]: ...


class InTurn(Held, decided=("against",)):
    """Choosers heard in turn: what a later one holds against a candidate counts only among the candidates the
    earlier ones hold level (§60.5)."""

    def __init__(self, *choosers: Chooser) -> None:
        self.choosers = choosers

    @property
    def _heard(self) -> tuple[Callable[..., tuple[float, ...]], ...]:
        return tuple(map(attrgetter("against"), self.choosers))

    def against(self, situation: Any, action: Hashable) -> tuple[float, ...]:
        """What each chooser holds against the candidate, the earlier chooser's first."""
        held: list[float] = []
        native.required("wholes").hear(self._heard, (situation, action), held)
        return tuple(held)

    def choose(self, pairs: Sequence[tuple[Any, Hashable]], guesses: Random) -> int:
        """The place of a pair that the choosers hold least against, one of those held level at random."""
        return guesses.choice(_places("least_in_turn", self._heard, tuple(map(tuple, pairs))))
