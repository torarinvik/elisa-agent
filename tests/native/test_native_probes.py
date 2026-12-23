"""Probes composed, moved, found and read natively against the Python that did it before (§55, §59, §60)."""

from __future__ import annotations

import random
from collections.abc import Callable, Hashable
from fractions import Fraction
from typing import Any

import pytest
from reference import relations as reference
from repeated import growth

from nca import native
from nca.learning import relations
from nca.learning.relations import MELDS, Probe, Reader, bag, count, meld, order, same, share, step, turn, value

pytestmark = pytest.mark.skipif(native.load("relations") is None, reason="needs the native relations kernel")
NAMES: tuple[Hashable, ...] = ("a", "b", 3, (0, 1), (0, -1), frozenset({2}), None, ("value", "a"))


def both(function: str, *arguments: Any, **options: Any) -> None:
    """The same from both, or a refusal from both."""
    found = []
    for module in (relations, reference):
        try:
            found.append(getattr(module, function)(*arguments, **options))
        except (ValueError, KeyError, IndexError, TypeError) as error:
            found.append(type(error) if not isinstance(error, IndexError) else ValueError)
    assert found[0] == found[1], (function, arguments, options)


def number(source: random.Random, slots: list[Hashable], depth: int) -> Probe:
    """A probe that reads a number."""
    if not depth or source.random() < .3:
        return value(source.choice(slots))
    if source.random() < .1:
        return count(members(source, slots, depth - 1))
    return step(number(source, slots, depth - 1), number(source, slots, depth - 1))


def members(source: random.Random, slots: list[Hashable], depth: int) -> Probe:
    """A probe that reads a set, where the slots hold sets."""
    if not depth or source.random() < .3:
        return value(source.choice(slots))
    one, other = members(source, slots, depth - 1), members(source, slots, depth - 1)
    how = (source.random() < .5, source.random() < .5, source.random() < .5)
    return meld(how, one, other) if source.random() < .5 else turn(source.choice((0, 3, 4)), one, other)


def told(source: random.Random, slots: list[Hashable], sets: bool) -> Probe:
    """Any probe over slots that hold numbers or sets."""
    kind = members if sets else number
    parts = [kind(source, slots, 2) for _ in range(source.randint(1, 4))]
    choices: list[Callable[[], Probe]] = [
        lambda: parts[0], lambda: same(parts[0], parts[-1]), lambda: order(parts[0], parts[-1]), lambda: bag(*parts),
        lambda: same(same(parts[0], parts[-1]), same(parts[-1], parts[0]))]
    if sets:
        choices += [lambda: share(parts[0], parts[-1]), lambda: count(parts[0])]
    return source.choice(choices)()


def places(source: random.Random) -> dict[Hashable, tuple[int, ...]]:
    width = source.randint(1, 3)
    return {name: tuple(source.randint(-2, 2) for _ in range(width)) for name in source.sample(NAMES, source.randint(0, len(NAMES)))}


@pytest.mark.parametrize("seed", range(400))
def test_probes_are_composed_as_the_reference_does(seed: int) -> None:
    source = random.Random(seed)
    slots = list(NAMES)
    kinds = {name: source.choices(slots, k=source.randint(0, 4)) for name in source.sample(NAMES, source.randint(0, 3))}
    both("pool", kinds, source.sample(list(kinds), source.randint(0, len(kinds))))
    both("pool", kinds)
    stand = places(source)
    both("analogies", stand)
    both("analogies", stand, {name: number(source, slots, 2) for name in stand})
    both("turns", stand, source.randint(1, 5))
    lines = [tuple(source.choices(slots, k=3)) for _ in range(source.randint(0, 3))]
    for function in ("sums", "excesses", "melds"):
        both(function, lines)
    both("agreeing", [[told(source, slots, True) for _ in range(source.randint(0, 3))] for _ in range(source.randint(0, 3))])
    both("told", source.choices(slots, k=source.randint(0, 5)), sets=source.random() < .5, ring=source.choice((0, 4)))


@pytest.mark.parametrize("seed", range(400))
def test_probes_are_moved_as_the_reference_does(seed: int) -> None:
    source = random.Random(seed)
    slots = source.sample(NAMES, 4)
    probes = [told(source, slots, source.random() < .5) for _ in range(source.randint(0, 4))]
    moves = [dict(zip(slots, source.choices(NAMES, k=4), strict=True)) for _ in range(source.randint(0, 3))]
    if moves and source.random() < .1:
        del moves[0][slots[0]]
    given = [name for probe in probes for name in reference._slots(probe)]
    if not moves or all(name in move for move in moves for name in slots) or slots[0] in given:
        both("moved", probes, moves)
    grid = {(row, column): (row, column) for row in range(source.randint(1, 3)) for column in range(source.randint(1, 4))}
    held = [same(number(source, list(grid), 2), number(source, list(grid), 2)) for _ in range(source.randint(0, 3))]
    both("lifted", held, grid)
    both("lifted", [*held, same(step(value("nowhere"), value((0, 0))), value((0, 0)))], grid)


def observation(source: random.Random, sets: bool) -> dict[Hashable, Any]:
    held: dict[Hashable, Any] = {}
    for name in NAMES:
        if source.random() < .9:
            held[name] = (frozenset(source.sample(range(5), source.randint(0, 3))) if sets else source.choice(
                (source.randrange(-3, 4), source.randrange(-3, 4), .5, Fraction(1, 2), 1.0, True, None, 2**70)))
    return held


def readings(read: Callable[[dict[Hashable, Any], Probe], Hashable], seen: dict[Hashable, Any], probe: Probe) -> object:
    """What a probe reads with its type, or the error where its values have no such step, order or members."""
    try:
        found = read(seen, probe)
    except TypeError:
        return TypeError
    return type(found), found


@pytest.mark.parametrize("sets", (False, True))
def test_probes_read_what_the_reference_reads(sets: bool) -> None:
    for seed in range(400):
        source = random.Random(seed)
        probes = [told(source, list(NAMES), sets) for _ in range(source.randint(0, 6))]
        reader = Reader(probes)
        for _ in range(3):
            seen = observation(source, sets)
            wanted = [readings(reference.read, seen, probe) for probe in probes]
            assert [readings(relations.read, seen, probe) for probe in probes] == wanted, seed
            if TypeError in wanted:
                with pytest.raises(TypeError):
                    reader(seen)
            else:
                assert [(type(found), found) for found in reader(seen)] == wanted, seed
                assert reader.all([seen, seen]) == [reader(seen)] * 2


@pytest.mark.parametrize("sets", (False, True))
def test_what_lines_keep_is_what_the_reference_counts(sets: bool) -> None:
    kept = 0
    for seed in range(1500):
        source = random.Random(seed)
        lines = [[(row, place) for place in range(long)] for long in [source.randint(2, 4)] for row in range(source.randint(0, 3))]
        few = source.randint(1, 4)
        seen = {slot: frozenset(source.sample(range(few), source.randint(0, min(2, few)))) if sets else source.randrange(few)
                for line in lines for slot in line if source.random() < .97}
        ring = source.choice((0, 4))
        both("kept", seen, lines, sets=sets, ring=ring)
        kept += sum(relations.kept(seen, lines, sets=sets, ring=ring))
    assert kept > 1000


@pytest.mark.parametrize("seed", range(120))
def test_relations_are_found_that_the_reference_finds(seed: int) -> None:
    source = random.Random(seed)
    slots: list[Hashable] = source.sample(NAMES, source.randint(0, 4))
    deep = source.random() < .5
    situations = [{slot: source.choice((source.randrange(3), source.randrange(3), 1.5, None, "x", True)) for slot in slots}
                  for _ in range(source.randint(0, 60))]
    verdicts = [bool(slots) and seen[slots[0]] == seen[slots[-1]] or source.random() < .1 for seen in situations]
    if len(slots) > 1:
        slots += source.sample(slots, source.randint(0, 1))
    margin, most = source.choice((0.0, 2.0)), source.choice((0, 1, 3, 40))
    assert (relations.found(situations, verdicts, slots, margin=margin, most=most, deep=deep)
            == reference.found(situations, verdicts, slots, margin=margin, most=most, deep=deep))


def test_what_is_no_probe_is_refused() -> None:
    for wrong in (("values", "a"), ("same", value("a")), ("value",), ("meld", (True, True, True), value("a"))):
        with pytest.raises(ValueError):
            relations.read({}, wrong)
    for unfit in ((), "a", ("value", []), ("meld", 1, value("a"), value("b"))):
        with pytest.raises((TypeError, IndexError, SystemError)):
            Reader([unfit])  # type: ignore[list-item]
    with pytest.raises(ValueError):
        relations.kept({}, [("a", "b"), ("a", "b", "c")])
    with pytest.raises(ValueError):
        relations.analogies({"a": (0, 1), "b": (0,)})
    with pytest.raises(TypeError):
        relations.read({"a": 1, "b": "x"}, step(value("a"), value("b")))
    deep = value("a")
    for _ in range(100000):
        deep = count(deep)
    with pytest.raises(RecursionError):
        relations.read({}, deep)


def test_the_ways_of_melding_are_those_of_the_kernel() -> None:
    assert [probe[1][1] for probe in relations.melds([("a", "b", "c")])] == list(MELDS)  # type: ignore[index]


@pytest.mark.parametrize("step_", (
    "reader(seen)", "read(seen, probes[-1])", "kept(seen, lines)", "pool({'all': slots}, ('all',))", "lifted(probes, places)",
    "moved(probes, [turned])", "found([seen] * 9, [True, False, True] * 3, slots[:3])", "reads(seen, probes[0])"))
def test_long_use_takes_no_more_memory(step_: str) -> None:
    prepare = """
from nca.learning.relations import Reader, analogies, found, kept, lifted, moved, pool, read
places = {(row, column): (row, column) for row in range(3) for column in range(3)}
slots = list(places)
lines = [slots[start:start + 3] for start in (0, 3, 6)]
seen = {slot: 2 * slot[0] + 1000 * slot[1] for slot in slots}
probes = analogies(places)
turned = {(row, column): (column, row) for row, column in slots}
reader = Reader(probes)
def reads(seen, probe):
    try:
        read({(0, 0): "x", **{slot: 5 for slot in slots[1:]}}, probe)
    except TypeError:
        pass
"""
    assert growth(prepare, step_, 200, 3000) < .1
