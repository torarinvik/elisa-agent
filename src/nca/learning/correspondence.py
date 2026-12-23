"""Structures that are the same under a renaming of their parts (THEORY §58).

A structure is some parts, each with a mark, and joins between pairs of them. Two structures are the same
under a renaming when the parts of one can be paired with the parts of the other, one to one, so that paired
parts have the same mark and two parts are joined exactly when their partners are. Nothing names a part: the
pairing is what is sought.

A part is described by its mark and the descriptions of the parts it is joined to, round after round. A renaming
keeps every description (``NCA.renaming_keeps_descriptions``), so parts are paired only with parts described
alike; that the descriptions agree does not make two structures the same (``NCA.counting_joins_does_not_tell``),
so the pairing is then sought part by part and every pairing returned has been checked join by join.

Where what was read does not say what joins what, a structure comes with doubts, each the ways one place may
be read, and two structures may be the same when some reading of each is (§58.4).

The parts, their marks and what joins them are the caller's.
"""

from collections.abc import Callable, Collection, Hashable, Iterable, Iterator, Sequence
from itertools import accumulate, chain, pairwise, product
from types import ModuleType
from typing import Any

from nca import native

Structure = tuple[Sequence[Hashable], Collection[tuple[int, int]]]
"""The mark of each part and the pairs of parts that are joined; a join holds both ways."""
Doubt = Sequence[Collection[tuple[int, int]]]
"""The ways one place of a structure may be read, each a set of joins."""


def _kernel() -> ModuleType:
    kernel = native.load("correspondence")
    if kernel is None:
        raise RuntimeError("comparing structures requires the compiled correspondence extension")
    return kernel


def _refusing(kernel: ModuleType, call: Callable[..., Any], *given: Any) -> Any:
    try:
        return call(*given)
    except kernel.StructureError as error:
        raise ValueError("a join is between two different parts of the structure") from error


def _flat(joins: Iterable[tuple[int, int]]) -> list[int]:
    return [part for join in joins for part in join]


def _laid(doubts: Sequence[Doubt]) -> tuple[list[int], list[int], list[int]]:
    """The joins of every way end to end, where each way ends, and where each doubt ends among the ways."""
    ways = [list(way) for doubt in doubts for way in doubt]
    return _flat(chain.from_iterable(ways)), list(accumulate(map(len, ways))), list(accumulate(map(len, doubts)))


def _coded(*marks: Sequence[Hashable]) -> list[list[int]]:
    """Marks as numbers, equal ones alike."""
    names: dict[Hashable, int] = {}
    return [[names.setdefault(mark, len(names)) for mark in each] for each in marks]


def described(structures: Sequence[Structure]) -> list[list[int]]:
    """A number for each part of each structure, the same for two parts exactly when they are described alike.

    A part's description is its mark and, as many times as they occur, the descriptions of the parts it is
    joined to, taken until no round tells more parts apart. The numbers compare parts of all the structures
    given, and of those alone.
    """
    kernel = _kernel()
    marks = _coded(*(marks for marks, _ in structures))
    ends = list(accumulate(map(len, marks)))
    numbers = _refusing(kernel, kernel.described, list(chain.from_iterable(marks)), ends,
                        _flat(join for _, joins in structures for join in joins),
                        list(accumulate(len(joins) for _, joins in structures)))
    return [numbers[start:stop] for start, stop in pairwise([0, *ends])]


def renaming(first: Structure, second: Structure) -> tuple[int, ...] | None:
    """For each part of the first structure the part of the second it is paired with, or nothing if no pairing
    keeps marks and joins."""
    kernel = _kernel()
    mine, theirs = _coded(first[0], second[0])
    found, *partners = _refusing(kernel, kernel.renaming, mine, _flat(first[1]), theirs, _flat(second[1]))
    return tuple(partners) if found else None


def alike(first: Structure, second: Structure) -> bool:
    """Whether the two structures are the same under a renaming of their parts."""
    return renaming(first, second) is not None


def _joins(joins: Collection[tuple[int, int]]) -> set[tuple[int, int]]:
    return {(min(join), max(join)) for join in joins}


def readings(structure: Structure, doubts: Sequence[Doubt]) -> Iterator[Structure]:
    """The structures a structure read with doubts may be: the joins no doubt names with one way of each doubt."""
    marks, joins = structure
    sure = _joins(joins) - {join for doubt in doubts for way in doubt for join in _joins(way)}
    for chosen in product(*doubts):
        yield marks, sorted(sure.union(*map(_joins, chosen)))


def may_be_alike(first: Structure, second: Structure, mine: Sequence[Doubt] = (), theirs: Sequence[Doubt] = (),
                 most: int = 20_000) -> bool:
    """Whether some reading of the first structure is the same under a renaming as some reading of the second.

    Readings are compared only where as many parts have each number of joins. A structure with more than
    ``most`` readings is taken as it was given.
    """
    kernel = _kernel()
    marks, others = _coded(first[0], second[0])
    return bool(_refusing(kernel, kernel.may_be_alike, marks, _flat(first[1]), others, _flat(second[1]),
                          *_laid(mine), *_laid(theirs), most))
