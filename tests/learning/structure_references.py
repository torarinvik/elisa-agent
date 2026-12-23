"""Sameness under a renaming (THEORY §58), the words between names (§62.1) and the places values mark (§54.6) as plain
Python, which the native searches are compared with."""

from collections import Counter
from collections.abc import Hashable, Mapping, Sequence
from math import prod

from nca.learning.correspondence import Doubt, Structure, readings


def _near(structure: Structure) -> list[set[int]]:
    marks, joins = structure
    near: list[set[int]] = [set() for _ in marks]
    for one, other in joins:
        if one == other or not (0 <= one < len(marks) and 0 <= other < len(marks)):
            raise ValueError("a join is between two different parts of the structure")
        near[one].add(other)
        near[other].add(one)
    return near


def reference_described(structures: Sequence[Structure]) -> list[list[int]]:
    """The numbers ``nca.learning.correspondence.described`` gives the parts of structures (§58)."""
    nears = [_near(structure) for structure in structures]
    names: dict[Hashable, int] = {}
    held = [[names.setdefault(mark, len(names)) for mark in marks] for marks, _ in structures]
    while True:
        names = {}
        told = [[names.setdefault((before[part], tuple(sorted(before[other] for other in near[part]))), len(names))
                 for part in range(len(before))] for before, near in zip(held, nears, strict=True)]
        if len(names) == len({number for numbers in held for number in numbers}):
            return told
        held = told


def reference_renaming(first: Structure, second: Structure) -> tuple[int, ...] | None:
    mine, theirs = reference_described([first, second])
    if sorted(mine) != sorted(theirs):
        return None
    near, other = _near(first), _near(second)
    alike: dict[int, list[int]] = {}
    for part, number in enumerate(theirs):
        alike.setdefault(number, []).append(part)
    order = sorted(range(len(mine)), key=lambda part: (len(alike[mine[part]]), -len(near[part])))
    paired: dict[int, int] = {}
    taken: set[int] = set()

    def pair(place: int) -> bool:
        if place == len(order):
            return True
        part = order[place]
        for partner in alike[mine[part]]:
            if partner not in taken and all((paired[earlier] in other[partner]) == (earlier in near[part])
                                            for earlier in paired):
                paired[part] = partner
                taken.add(partner)
                if pair(place + 1):
                    return True
                del paired[part]
                taken.discard(partner)
        return False

    return tuple(paired[part] for part in range(len(mine))) if pair(0) else None


def reference_may_be_alike(first: Structure, second: Structure, mine: Sequence[Doubt] = (), theirs: Sequence[Doubt] = (),
                 most: int = 20_000) -> bool:
    def tally(structure: Structure) -> tuple[int, ...]:
        met = Counter(part for join in structure[1] for part in join)
        return tuple(sorted(met[part] for part in range(len(structure[0]))))

    def ways(structure: Structure, doubts: Sequence[Doubt]) -> list[Structure]:
        return list(readings(structure, doubts)) if prod(map(len, doubts)) <= most else [structure]

    if len(first[0]) != len(second[0]):
        return False
    held: dict[tuple[int, ...], list[Structure]] = {}
    for way in ways(second, theirs):
        held.setdefault(tally(way), []).append(way)
    return any(reference_renaming(way, other) is not None for way in ways(first, mine) for other in held.get(tally(way), ()))


def reference_between(statements: Sequence[tuple[Hashable, Hashable, Hashable]], first: Hashable, last: Hashable, *,
            most: int = 1, reach: int = 4096) -> list[tuple[tuple[Hashable, bool], ...]]:
    """The words ``nca.learning.relations.between`` finds between two names (§62.1)."""
    joins: dict[Hashable, list[tuple[Hashable, tuple[Hashable, bool]]]] = {}
    for label, one, two in statements:
        joins.setdefault(one, []).append((two, (label, False)))
        joins.setdefault(two, []).append((one, (label, True)))
    found: list[tuple[tuple[Hashable, bool], ...]] = []
    waiting: list[tuple[tuple[Hashable, ...], tuple[tuple[Hashable, bool], ...]]] = [((first,), ())]
    for passed, word in waiting:
        if len(found) >= most:
            break
        if passed[-1] == last:
            found.append(word)
            continue
        for there, symbol in joins.get(passed[-1], ()):
            if there not in passed and len(waiting) < reach:
                waiting.append(((*passed, there), (*word, symbol)))
    return found


def reference_anchors(cells: Mapping[tuple[int, ...], Hashable]) -> dict[Hashable, tuple[int, ...] | None]:
    """For each value of a scene the least corner of the box its positions fill, or ``None`` where they do not."""
    held: dict[Hashable, list[tuple[int, ...]]] = {}
    for position, value in cells.items():
        held.setdefault(value, []).append(position)
    boxes = {value: [(min(steps), max(steps)) for steps in zip(*positions, strict=True)]
             for value, positions in held.items()}
    return {value: tuple(low for low, _ in box) if prod(high - low + 1 for low, high in box) == len(held[value]) else None
            for value, box in boxes.items()}
