"""Native continuing of lines, joining of names and cutting of slots against the Python they replaced."""

from __future__ import annotations

import random
from itertools import islice
from typing import Any

import pytest
from reference import relations as reference
from repeated import growth

from nca import native
from nca.learning import relations

pytestmark = pytest.mark.skipif(native.load("relations") is None, reason="needs the native relations kernel")


def line(module: Any, seed: int) -> list[object]:
    """What follows a line, by ways that may know no step, and all that the ways were asked."""
    source, log = random.Random(seed), []  # type: ignore[var-annotated]

    def way(name: int) -> relations.Way:
        def between(first: Any, second: Any, place: int) -> Any:
            log.append(("between", name, first, second, place))
            if name == 2 and random.Random(f"{seed}{first}{second}").random() < .3:
                return None
            return second - first if name != 1 else second - 2 * first

        def lead(last: Any, by: Any, place: int) -> Any:
            log.append(("lead", name, last, by, place))
            return last + by if name != 1 else 2 * last + by
        return between, lead
    ways = source.choice(((), (relations.STEPS,), [way(name) for name in range(source.randint(1, 3))]))
    kind = source.choice(("steps", "random", "turns", "doubling"))
    start, by, long = source.randrange(5), [source.randrange(-3, 4) for _ in range(source.randint(1, 3))], source.randrange(9)
    values: list[Any] = [start]
    for place in range(long):
        values.append(values[-1] + by[place % len(by)] if kind in ("steps", "turns") else
                      2 * values[-1] + by[0] if kind == "doubling" else source.randrange(-4, 5))
    found = module.continued(values[:long], ways, source.randrange(5))
    return [log, found]


def test_lines_are_continued_as_the_reference_does() -> None:
    for seed in range(4000):
        (asked, found), (wanted, right) = line(relations, seed), line(reference, seed)
        assert found == right and type(found) is type(right), seed
        assert set(asked) == set(wanted), seed  # type: ignore[call-overload]


def test_what_a_way_raises_is_raised() -> None:
    def breaks(first: int, second: int, place: int) -> int:
        raise LookupError(place)
    with pytest.raises(LookupError):
        relations.continued([1, 2, 3], [(breaks, breaks)])


def test_names_are_joined_as_the_reference_does() -> None:
    for seed in range(3000):
        source = random.Random(seed)
        names = ("ann", 1, 1.0, ("b", 2), None, "cy", 7)[:source.randint(1, 7)]
        statements = [(source.choice(("near", "over", 3)), source.choice(names), source.choice(names)) for _ in range(source.randrange(12))]
        ends, limits = source.choices((*names, "nobody"), k=2), {"most": source.choice((0, 1, 2, 50)), "reach": source.choice((0, 1, 9, 4096))}
        assert (repr(relations.between(iter(statements), *ends, **limits))
                == repr(reference.between(iter(statements), *ends, **limits))), seed


def test_slots_are_cut_in_the_order_of_the_reference() -> None:
    for count in range(9):
        for long in range(1, 5):
            slots = [chr(97 + place) for place in range(count)]
            for last in (*slots[:1], *slots[-1:], "none of them"):
                assert (list(islice(relations.cuts(slots, last, long), 3000))
                        == list(islice(reference.cuts(slots, last, long), 3000))), (count, long, last)
    with pytest.raises(ValueError):
        relations.cuts("abc", "a", 0)


def test_tables_of_cuts_have_the_cuts() -> None:
    for count in range(9):
        for long in range(1, 5):
            for most in (1, 7, 5000):
                cutting, rows = relations.Cuts(count, long), []
                while len(table := cutting.take(most)):
                    rows += table.tolist()
                    if len(rows) >= 2000:
                        break
                wanted = [[*(slot for line in lines for slot in line), *before]
                          for lines, before in islice(reference.cuts(range(count), None, long), len(rows))]
                assert rows == wanted, (count, long, most)
                assert len(rows) >= 2000 or not len(cutting.take(most))
    for slots, long in ((-1, 2), (4, 0)):
        with pytest.raises(ValueError):
            relations.Cuts(slots, long)


def test_a_statement_is_a_label_and_two_names() -> None:
    for unfit in ([("near", "ann")], [("near", "ann", "bob"), ("near", "ann", "bob", "cy")]):
        with pytest.raises(ValueError):
            relations.between(unfit, "ann", "bob")  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        relations.between([("near", [], "bob")], "ann", "bob")  # type: ignore[list-item]


def test_joining_takes_no_more_memory() -> None:
    assert growth("from nca.learning.relations import between\nstated = [('by', at, (3 * at + 1) % 50) for at in range(50)]",
                  "between(stated, 0, 7, most=9)", 200, 3000) < .1


def test_many_cuts_are_given_one_after_another_without_keeping_them() -> None:
    assert growth("from nca.learning.relations import cuts\nfound = cuts(range(30), 29, 5)", "next(found)", 500, 40000) < .1


@pytest.mark.parametrize("reading", (-1, 3, 2**63 - 1))
def test_a_reading_of_lines_without_a_meaning_is_refused(reading: int) -> None:
    with pytest.raises(ValueError):
        relations._composed("line_probes", (("a", "b", "c"),), reading)
