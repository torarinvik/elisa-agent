"""Continuing lines, joining names and cutting slots as they were in Python, to compare the native ways with."""

from __future__ import annotations

from collections.abc import Hashable, Iterable, Iterator, Sequence
from itertools import combinations, pairwise, permutations, product
from typing import Any

from nca.learning.relations import STEPS, Way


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
    def unwound(lasts: Sequence[tuple[Way, Any, int]], by: Any) -> Any:
        for (_, lead), last, place in reversed(lasts):
            by = lead(last, by, place)
        return by

    if not line:
        return None
    towers: list[tuple[list[Any], list[tuple[Way, Any, int]]]] = [(list(line), [])]
    bottom = None
    found: tuple[int, int, Any] | None = None
    depth = 0
    while towers and (found is None or found[:2] > (depth + 2, 1)):
        depth += 1
        below = []
        for held, lasts in towers:
            for way in ways:
                steps = [way[0](first, second, place) for place, (first, second) in enumerate(pairwise(held), 1)]
                if not steps or any(step is None for step in steps):
                    continue
                under = [*lasts, (way, held[-1], len(held))]
                for stride in range(1, min(strides, len(steps) - 1) + 1):
                    alike = all(step == back for back, step in zip(steps, steps[stride:], strict=False))
                    if alike and (found is None or (depth + stride, stride) < found[:2]):
                        found = (depth + stride, stride, unwound(under, steps[-stride]))
                if len(steps) == 1 and bottom is None:
                    bottom = unwound(under, steps[0])
                below.append((steps, under))
        towers = below
    if found is not None:
        return found[2]
    return line[0] if bottom is None else bottom


def between(statements: Iterable[tuple[Hashable, Hashable, Hashable]], first: Hashable, last: Hashable, *,
            most: int = 1, reach: int = 4096) -> list[tuple[tuple[Hashable, bool], ...]]:
    """The words of the statements that join one name to another, the fewest statements first (§62.1).

    A statement is a label and two names. Each symbol of a word is a statement's label with whether it is
    passed back, from its second name to its first. A word passes no name twice. At most ``most`` words are
    given; of words of one length, those through statements given earlier come first. No word is given
    where no statements join the names, and the empty word where the names are one. At most ``reach`` ways
    on from the first name are followed.
    """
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


def cuts(slots: Sequence[Hashable], last: Hashable, long: int) -> Iterator[tuple[tuple[tuple[Hashable, ...], ...],
                                                                               tuple[Hashable, ...]]]:
    """Every way to cut ``slots`` into lines of ``long`` slots in order with ``last`` the last of its line (§60.9).

    Each is given as its whole lines, those without ``last``, and the slots left to stand before ``last`` in
    some order. Lines exchanged whole are one cut and given once.
    """
    def parted(held: Sequence[Hashable]) -> Iterator[tuple[tuple[Hashable, ...], ...]]:
        if not held:
            yield ()
            return
        for others in combinations(held[1:], long - 1):
            for tail in parted([slot for slot in held[1:] if slot not in others]):
                yield ((held[0], *others), *tail)

    rest = [slot for slot in slots if slot != last]
    for spare in combinations(rest, long - 1):
        for lines in parted([slot for slot in rest if slot not in spare]):
            for ordered in product(*(permutations(line) for line in lines)):
                yield ordered, spare
