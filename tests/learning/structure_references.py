"""Sameness under a renaming (THEORY §58), the words between names (§62.1), the places values mark (§54.6) and wholes
judged by their parts (§57) as plain Python, which the native forms are compared with."""

from collections import Counter
from collections.abc import Collection, Hashable, Iterator, Mapping, Sequence
from itertools import permutations, product
from math import prod
from random import Random
from typing import Any

from nca.learning.anchors import Probe, beside, toward
from nca.learning.correspondence import Doubt, Structure
from nca.learning.wholes import Whole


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


def _joins(joins: Collection[tuple[int, int]]) -> set[tuple[int, int]]:
    return {(min(join), max(join)) for join in joins}


def reference_readings(structure: Structure, doubts: Sequence[Doubt]) -> Iterator[Structure]:
    """The structures a structure read with doubts may be: the joins no doubt names with one way of each doubt."""
    marks, joins = structure
    sure = _joins(joins) - {join for doubt in doubts for way in doubt for join in _joins(way)}
    for chosen in product(*doubts):
        yield marks, sorted(sure.union(*map(_joins, chosen)))


def reference_may_be_alike(first: Structure, second: Structure, mine: Sequence[Doubt] = (), theirs: Sequence[Doubt] = (),
                 most: int = 20_000) -> bool:
    def tally(structure: Structure) -> tuple[int, ...]:
        met = Counter(part for join in structure[1] for part in join)
        return tuple(sorted(met[part] for part in range(len(structure[0]))))

    def ways(structure: Structure, doubts: Sequence[Doubt]) -> list[Structure]:
        return list(reference_readings(structure, doubts)) if prod(map(len, doubts)) <= most else [structure]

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


class ReferenceWhole(Whole, decided=("against",)):
    """What ``nca.learning.wholes.Whole`` asks and tells its learners (§57)."""

    def against(self, situation: Any, action: Hashable) -> tuple[int, float]:
        count, weight = 0, 0.0
        for sort, seen in self.parts(situation).values():
            good, bad = self.learners[sort].votes(seen, action)
            count, weight = count + (bad > good), weight + bad - good
        return count, weight

    def choose(self, pairs: Sequence[tuple[Any, Hashable]], guesses: Random) -> int:
        scores = [self.against(situation, action) for situation, action in pairs]
        return guesses.choice([index for index, score in enumerate(scores) if score == min(scores)])

    def correct(self, proposed: Any, right: Any, action: Hashable) -> None:
        mine, theirs = self.parts(proposed), self.parts(right)
        for sort, seen in theirs.values():
            self.learners[sort].judge(seen, action, True)
        differing = [part for name, part in mine.items() if name in theirs and theirs[name] != part]
        votes = [self.learners[sort].votes(seen, action) for sort, seen in differing]
        grounds = [good - bad for good, bad in votes]
        least = min(grounds, default=0.0) + 1e-9 * max(1.0, abs(min(grounds, default=0.0)))
        lowest = [part for part, ground in zip(differing, grounds, strict=True) if ground <= least]
        unmet = [self.learners[sort].unmet(seen, action, self.together) for sort, seen in lowest]
        for (sort, seen), count in zip(lowest, unmet, strict=True):
            if count == max(unmet):
                self.learners[sort].judge(seen, action, False)

    def study(self, wholes: Sequence[Any], right: int, action: Hashable) -> None:
        theirs = self.parts(wholes[right])
        for sort, seen in theirs.values():
            good, bad = self.learners[sort].votes(seen, action)
            if not good > bad:
                self.learners[sort].judge(seen, action, True)
        told: list[tuple[Hashable, Any]] = []
        for place, whole in enumerate(wholes):
            for name, part in self.parts(whole).items() if place != right else ():
                if name not in theirs or theirs[name] == part or (name, part) in told:
                    continue
                told.append((name, part))
                good, bad = self.learners[part[0]].votes(part[1], action)
                if not bad > good:
                    self.learners[part[0]].judge(part[1], action, False)


def reference_pool(values: Sequence[Hashable], reach: int, dimensions: int) -> tuple[Probe, ...]:
    """What ``nca.learning.anchors.pool`` gives (§54.6)."""
    offsets = [offset for offset in product(range(-reach, reach + 1), repeat=dimensions) if any(offset)]
    return (*(beside(value, offset) for value in values for offset in offsets),
            *(toward(origin, goal, axis) for origin, goal in permutations(values, 2) for axis in range(dimensions)))


def reference_turns(probes: Sequence[Probe], dimensions: int) -> tuple[tuple[int, ...], ...]:
    """What ``nca.learning.anchors.turns`` gives (§54.8)."""
    index = {probe: place for place, probe in enumerate(probes)}
    found = []
    for axes in permutations(range(dimensions)):
        for signs in product((1, -1), repeat=dimensions):
            def turned(probe: Probe, axes: tuple[int, ...] = axes, signs: tuple[int, ...] = signs) -> Probe:
                if probe[0] == "beside":
                    offset = [0] * dimensions
                    for axis, step in enumerate(probe[2]):
                        offset[axes[axis]] = signs[axis] * step
                    return beside(probe[1], tuple(offset))
                if probe[0] == "toward":
                    ends = probe[1:3] if signs[probe[3]] > 0 else probe[2:0:-1]
                    return toward(*ends, axes[probe[3]])
                return probe
            places = [index.get(turned(probe)) for probe in probes]
            if None not in places:
                found.append(tuple(places))
    return tuple(sorted(found, key=lambda places: places != tuple(range(len(probes)))))
