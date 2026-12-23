"""Probes that read how two values stand to one another (THEORY §55).

An observation gives a value, or nothing, at each of its slots. A probe reads
the value at a slot, whether two readings are the same, which of two is the
greater, or the step from one to the other. The readings compared may
themselves be relations or steps, and a step may be compared with a value. Where either is nothing, so is the reading.

A learner that looks only through sameness and order probes is taught for
every value at once: its readings are unchanged when the values are renamed
or rescaled (§55.3). The slots, their kinds and their values are the caller's,
and a learner finds which probes matter.

Values may be sets. ``melds`` reads whether the last set of a line holds just what a rule of two memberships
takes from the first two, and ``turns`` whether two pairs of sets of places on a ring are turned alike (§55.19).

``kept`` counts what the lines of a situation that are whole agree on and its last line keeps: a way of choosing
how a situation is completed from the situation alone, with nothing taught (§60).

``continued`` gives what follows one line of values from the line alone, by the steps of its steps (§60.7),
which may be alike at a stride (§60.8).

``cuts`` gives every way a bare set of slots may be cut into lines, for a caller to score (§60.9).

``found`` composes relations from values and steps and takes those the judgements pay for, in place of relations
written beforehand, and ``moved`` offers a relation at every place that stands alike (§59).
"""

from array import array
from collections.abc import Callable, Collection, Hashable, Iterable, Iterator, Mapping, Sequence
from functools import cache, partial
from itertools import chain
from operator import attrgetter
from typing import Any

import numpy as np
from numpy.typing import NDArray

from nca import native

Probe = tuple[Hashable, ...]
_MOST = 1 << 62
"""More than any count, for limits beyond the kernel's numbers."""


_KINDS = "value", "same", "order", "step", "meld", "turn", "share", "count", "bag"
"""The kinds of probes, in the order in which the kernel numbers them."""
_NO_RING = -1
_REFUSED = (
    (ValueError, "not a probe, or lines, places or limits that do not fit together"),
    (KeyError, "a probe has a slot that stands nowhere"),
    (TypeError, "readings that have no order, step or members"),
    (OverflowError, "a place is too far away"))
"""What is raised for each reason of the kernel's not to compose probes (`ProbeError`)."""


def _named(slots: list[Hashable], answers: list[Any]) -> tuple[object, ...]:
    """Who names slots and gets answers, in the order in which the kernel reads it (`ProbesHeld`)."""
    return _KINDS, {}, slots, _REFUSED, answers


_NAMELESS = _named([], [])


@cache
def _kernel() -> Any:
    """The compiled functions, looked up once."""
    return native.required("relations")


def _composed(function: str, *arguments: object) -> list[tuple[Probe, ...]]:
    """The tuples of probes that the kernel composes."""
    answers: list[tuple[Probe, ...]] = []
    getattr(_kernel(), function)(*arguments, None, _named([], answers))
    return answers


_RESERVED = False, True, -1, 0, 1
"""The readings that the kernel has numbers for from the start."""


def value(slot: Hashable) -> Probe:
    """The value at a slot."""
    return ("value", slot)


def same(first: Probe, second: Probe) -> Probe:
    """Whether two readings are equal."""
    return ("same", first, second)


def order(first: Probe, second: Probe) -> Probe:
    """Which of two readings is the greater: 1 if the second, -1 if the first, 0 if neither."""
    return ("order", first, second)


def step(first: Probe, second: Probe) -> Probe:
    """The second reading less the first."""
    return ("step", first, second)


def pool(kinds: Mapping[Hashable, Sequence[Hashable]], ordered: Collection[Hashable] = ()) -> tuple[Probe, ...]:
    """Whether each two slots of one kind hold the same value and, for an ordered kind, which holds the greater."""
    return _composed("pool_probes", tuple(kinds.items()), ordered)[0]


def analogies(places: Mapping[Hashable, Sequence[int]], readings: Mapping[Hashable, Probe] | None = None,
              ) -> tuple[Probe, ...]:
    """Whether two pairs of slots that stand alike take the same step (§55.5).

    ``places`` says where each slot of one kind stands. Two pairs stand alike
    when the second slot of each lies the same way and as far from the first.
    With ``readings`` the step is between what those probes read at the
    slots, not between the slots' values.
    """
    held = tuple(map(readings.__getitem__, places)) if readings else None
    return _composed("analogous_probes", tuple(places.items()), held, _NO_RING)[0]


def sums(lines: Iterable[tuple[Hashable, Hashable, Hashable]]) -> tuple[Probe, ...]:
    """Whether the step between the ends of a line of three slots is the value between them (§55.13).

    For each line two probes: that the last is the first plus the middle, and that it is the first less the
    middle. The values need a nothing as well as a unit, as counts have.
    """
    return _composed("line_probes", tuple(lines), 0)[0]


def excesses(lines: Iterable[tuple[Hashable, Hashable, Hashable]]) -> tuple[Probe, ...]:
    """What the step between the ends of a line of three slots holds beyond the value between them (§55.15).

    For each line two readings, taking the step from the first to the last and from the last to the first.
    Two lines that keep one sum read the same wherever the values' nothing is put, which ``sums`` does not.
    """
    return _composed("line_probes", tuple(lines), 1)[0]


def agreeing(readings: Iterable[Sequence[Probe]]) -> tuple[Probe, ...]:
    """Whether each two readings of one group are the same: that one line does as another does (§55.14).

    A group holds the same reading taken on lines that stand alike, as a sum on each row.
    """
    return _composed("agreeing_probes", tuple(readings))[0]


MELDS = ((True, True, True), (False, False, True), (True, True, False), (False, True, False), (True, False, False))
"""The ways a set is made of two that turn on both: whether it holds what the second alone holds, what the first
alone holds, and what both hold. What neither holds is in none."""


def meld(how: tuple[bool, bool, bool], first: Probe, second: Probe) -> Probe:
    """The set made of two sets read: ``how`` says whether it takes what only the second holds, what only the
    first holds, and what both hold."""
    return ("meld", how, first, second)


def turn(ring: int, first: Probe, second: Probe) -> Probe:
    """The turns of a ring of ``ring`` places that carry the first set of places read onto the second."""
    return ("turn", ring, first, second)


def share(first: Probe, second: Probe) -> Probe:
    """Whether two sets read have a member in common."""
    return ("share", first, second)


def count(held: Probe) -> Probe:
    """How many a set read holds."""
    return ("count", held)


def bag(*held: Probe) -> Probe:
    """What several readings hold between them, in whatever order."""
    return ("bag", *held)


def told(line: Sequence[Hashable], *, sets: bool = False, ring: int = 0) -> tuple[tuple[Probe, ...], ...]:
    """What is read of one line of slots: readings a rule along the line could keep from line to line (§60).

    Three groups, by how far a reading fixes the last slot (60.4): those that one value of it alone keeps, those
    that fix how many it holds and not which, and those that do not turn on it. Of numbers, the first are the
    step to the last, the step from the step before to that one and, in a line of three, what the step between
    the ends holds beyond the one between, either way; the last are whether each two are the same, the earlier
    steps and what the numbers hold between them. Of sets, the first are, in a line of three, whether the last
    is made of the first two in each way, and whether the last two are turned as the two before them are on a
    ring of ``ring`` places; the second are the first readings of how many each holds; the last are whether
    each two are the same, what they hold between them, and the other readings of how many each holds.
    """
    fixing, counting, loose = _composed("told_probes", line, sets, ring)
    return fixing, counting, loose


def kept(observation: Mapping[Hashable, Any], lines: Sequence[Sequence[Hashable]], *,
         sets: bool = False, ring: int = 0) -> tuple[int, ...]:
    """How many readings the lines before the last agree on and the last line keeps, group by group (§60).

    The groups are those of ``told``: a completion that keeps more of an earlier group is ahead whatever it
    keeps of the later ones (60.4). That the last is not made in some way, or not turned alike, does not turn on
    it and is counted in the last group; what a line holds between its slots is counted as fixing the last one
    where the last line's earlier slots hold all of it but one. A reading the earlier lines differ in, or that reads nothing of one
    of them, says nothing of the last.
    """
    return kept_in((observation,), lines, sets=sets, ring=ring)[0]


def kept_in(observations: Iterable[Mapping[Hashable, Any]], lines: Sequence[Sequence[Hashable]], *,
            sets: bool = False, ring: int = 0) -> list[tuple[int, ...]]:
    """What ``kept`` counts in each of some observations. What there is to read of the lines is found once."""
    held, seen = tuple(lines), tuple(observations)
    if not held:
        return [()] * len(seen)
    counts: list[tuple[int, ...]] = []
    _kernel().kept_readings(held, sets, ring, seen, _RESERVED, _named([], counts))
    return counts


Way = tuple[Callable[[Any, Any, int], Any], Callable[[Any, Any, int], Any]]
"""A way of stepping: what leads from one value to the next, and the value a step leads to from a value. Each
is also handed the step's place in its line, counted from one."""

_UNSTATED = ValueError, "a statement is a label and two names"

STEPS: Way = (lambda first, second, _: second - first, lambda first, by, _: first + by)
"""Stepping by what is added."""


def continued(line: Sequence[Any], ways: Sequence[Way] = (STEPS,), strides: int = 1) -> Any:
    """What follows a line of values, from the line alone (§60.7, §60.8); nothing where the line is empty.

    The steps between neighbours are a line one shorter, and the steps between those another, each taken in
    one of ``ways``. A line of steps is alike at a stride when each step is the same as the one that many
    before it, and is then continued by the step a stride back, and each line above by the step so found.
    Of the lines alike at a stride of at most ``strides``, the one shown by the fewest terms is followed, a
    line reached by more steppings and a longer stride being shown by more; among such the shortest stride,
    then the fewest steppings, then the earlier ways. Where no line is alike, the first way is followed down
    to a single step.
    """
    values = list(line)
    found = _kernel().continue_line(len(values), len(ways), min(strides, len(values)), (values, list(ways)))
    return values[found] if found >= 0 else None


def between(statements: Iterable[tuple[Hashable, Hashable, Hashable]], first: Hashable, last: Hashable, *,
            most: int = 1, reach: int = 4096) -> list[tuple[tuple[Hashable, bool], ...]]:
    """The words of the statements that join one name to another, the fewest statements first (§62.1).

    A statement is a label and two names. Each symbol of a word is a statement's label with whether it is
    passed back, from its second name to its first. A word passes no name twice. At most ``most`` words are
    given; of words of one length, those through statements given earlier come first. No word is given
    where no statements join the names, and the empty word where the names are one. At most ``reach`` ways
    on from the first name are followed.
    """
    words: list[tuple[tuple[Hashable, bool], ...]] = []
    # In the order in which the kernel reads them (`JoiningHeld`).
    _kernel().join_names(statements, (first, last), min(max(most, 0), _MOST), min(max(reach, 0), _MOST), ({}, _UNSTATED, words))
    return words


class Cuts:
    """Every way to cut slots into lines as ``cuts`` does, in the same order, in tables of numbers.

    The slots are numbered from 0, without the last one, and those of a line come in order.
    """

    def __init__(self, slots: int, long: int) -> None:
        if slots < 0 or long < 1:
            raise ValueError("a line has at least one slot, and no fewer than 0 slots are cut")
        self._slots = slots
        self._cutting = _kernel().cutting(slots, long)

    def take(self, most: int = 4096) -> NDArray[np.int64]:
        """The next cuts, at most ``most`` and none after the last: a row for each, with the slots of one whole line
        after another and then those that stand before the last slot."""
        table = np.empty((most, self._slots), np.int64)
        return table[:_kernel().take_cuts(self._cutting, most, table.reshape(-1))]


def cuts(slots: Sequence[Hashable], last: Hashable, long: int) -> Iterator[tuple[tuple[tuple[Hashable, ...], ...],
                                                                               tuple[Hashable, ...]]]:
    """Every way to cut ``slots`` into lines of ``long`` slots in order with ``last`` the last of its line (§60.9).

    Each is given as its whole lines, those without ``last``, and the slots left to stand before ``last`` in
    some order. Lines exchanged whole are one cut and given once. ``Cuts`` gives many cuts in less time.
    """
    if long < 1:
        raise ValueError("a line has at least one slot")
    kernel = _kernel()
    rest = tuple([slot for slot in slots if slot != last])
    cutting = kernel.cutting(len(rest), long)
    # In the order in which the kernel reads them (`CutsHeld`).
    held = [None] * kernel.kept_lines(cutting), [None] * kernel.line_count(cutting), [None, None], [None]
    return chain.from_iterable(iter(partial(kernel.next_cuts, cutting, rest, None, held), []))


def melds(lines: Iterable[tuple[Hashable, Hashable, Hashable]]) -> tuple[Probe, ...]:
    """Whether the last set of a line of three slots is made of the first two, in each way of ``MELDS`` (§55.19)."""
    return _composed("line_probes", tuple(lines), 2)[0]


def turns(places: Mapping[Hashable, Sequence[int]], ring: int) -> tuple[Probe, ...]:
    """Whether two pairs of slots that stand alike hold sets of places turned alike on a ring (§55.19).

    Pairs stand alike as in ``analogies``. A set that a turn carries onto itself is carried onto another by
    several turns, so two pairs are turned alike when some turn serves both.
    """
    return _composed("analogous_probes", tuple(places.items()), None, max(ring, 0))[0]


def lifted(held: Iterable[Probe], places: Mapping[Hashable, Sequence[int]]) -> tuple[Probe, ...]:
    """Probes one storey above those ``held``: analogies between the steps they are built from (§55.7).

    Each step in a held probe is moved to every place where all its slots
    stand, which gives one reading at each such place, and the analogies
    between those readings are offered. Probes built alike on the same
    slots are offered once.
    """
    return _composed("lifted_probes", tuple(held), tuple(places.items()))[0]


class Reader:
    """What some probes read of one observation after another. What the probes share is read once."""

    def __init__(self, probes: Iterable[Probe]) -> None:
        self._kernel = _kernel()
        self._slots: list[Hashable] = []
        self._book = self._kernel.open_probes()
        self._probes = array("q", self._kernel.add_probes(self._book, tuple(probes), _named(self._slots, [])))

    def __call__(self, observation: Mapping[Hashable, Any]) -> tuple[Hashable, ...]:
        """The reading of each probe, ``None`` where it reads nothing."""
        return self.all((observation,))[0]

    def all(self, observations: Iterable[Mapping[Hashable, Any]]) -> list[tuple[Hashable, ...]]:
        """The readings of each of some observations."""
        answers: list[tuple[Hashable, ...]] = []
        self._kernel.read_probes(self._book, self._probes, tuple(observations), self._slots, _RESERVED, None, answers)
        return answers


def read(observation: Mapping[Hashable, Any], probe: Probe) -> Hashable:
    """One probe's reading of an observation. A ``Reader`` reads many observations, or many probes, in less time."""
    answer: list[Hashable] = [None]
    _kernel().read_probe(observation.get, probe, _NAMELESS, answer)
    return answer[0]


def found(situations: Sequence[Mapping[Hashable, Any]], verdicts: Sequence[bool], slots: Sequence[Hashable], *,
          margin: float = 2.0, most: int = 40, deep: bool = True) -> tuple[Probe, ...]:
    """Relations composed over ``slots`` that the judgements pay for (§59).

    The numbers composed are each value, the step between two values and, with ``deep``, the step from a value
    to such a step; a relation is whether two of them are the same. The judgements are divided by the relation
    that tells most of their verdicts beyond what its name costs among the relations of its size, the logarithm
    of the judgements and ``margin`` bits; the classes it leaves are divided likewise. At most ``most`` are
    taken. A value that is no number reads as nothing. The work grows with the square of the numbers composed:
    with ``deep``, with the sixth power of the slots.
    """
    return _composed("found_probes", tuple(map(attrgetter("get"), situations)), bytes(map(bool, verdicts)), tuple(slots),
                     ((int, float), bool), margin, most, deep)[0]


def moved(probes: Iterable[Probe], moves: Iterable[Mapping[Hashable, Hashable]]) -> tuple[Probe, ...]:
    """Each probe at every place the moves take it to, each once (§59.4).

    A move gives, for each slot, the slot that stands as it does. A sameness and the same sameness written the
    other way round are one.
    """
    return _composed("moved_probes", tuple(probes), tuple(moves))[0]
