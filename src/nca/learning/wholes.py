"""Wholes judged by their parts (THEORY §57).

A situation is split into parts, each of a sort, and a whole is good when
every part is. One learner serves all the parts of a sort, each read at its
own slots, so what is taught of one part holds of the others. The split and
the sorts are the caller's.

``InTurn`` hears several choosers in turn, a later one only where the earlier
leave candidates level (§60.5).
"""

from collections.abc import Callable, Hashable, Mapping, Sequence
from operator import attrgetter
from random import Random
from typing import Any, Protocol

from nca import native

Parts = Mapping[Hashable, tuple[Hashable, Any]]
"""What is seen of each named part of a situation, with the part's sort."""


class Learner(Protocol):
    def votes(self, situation: Any, action: Hashable) -> tuple[float, float]: ...

    def judge(self, situation: Any, action: Hashable, good: bool) -> None: ...

    def unmet(self, situation: Any, action: Hashable, together: int = 1) -> int: ...


class Whole:
    """Chooses the whole with the fewest parts judged bad, and is corrected part by part."""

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
        """The place of a pair that least is held against, one of those held level at random."""
        return guesses.choice(native.required("wholes").least(self._held, tuple(map(tuple, pairs)), []))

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
        native.required("wholes").study(self._held, tuple(wholes), action, range(len(wholes))[right], [], {})


class Chooser(Protocol):
    def against(self, situation: Any, action: Hashable) -> tuple[float, ...]: ...


class InTurn:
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
        native.required("wholes").heard(self._heard, (situation, action), held)
        return tuple(held)

    def choose(self, pairs: Sequence[tuple[Any, Hashable]], guesses: Random) -> int:
        """The place of a pair that the choosers leave, one of those left level at random. A later chooser is asked only
        about the pairs that the earlier ones hold level."""
        return guesses.choice(native.required("wholes").level(self._heard, tuple(map(tuple, pairs))))
