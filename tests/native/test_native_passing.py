"""Native looking ahead and passing of skills against the Python that they replaced."""

from __future__ import annotations

import random
from collections.abc import Callable, Hashable
from fractions import Fraction
from typing import Any

import pytest
from reference import looked_ahead, passed_on
from repeated import growth
from without_kernel import without_kernel

from nca import native
from nca.learning.foresight import furthest, lasts
from nca.learning.passing import Chain, Cost, carry_on, level, teach_to_count, teaching_gain

pytestmark = pytest.mark.skipif(native.load("passing") is None, reason="needs the native kernel")


def outcome(call: Callable[[], Any]) -> Any:
    try:
        return call()
    except (ValueError, LookupError) as error:
        return type(error).__name__


class Drawn:
    """Places joined at random. Where a place leads may be unknown, and one place raises."""

    def __init__(self, draw: random.Random, raising: bool) -> None:
        places = draw.randint(1, 8)
        self.open = [draw.sample("abcd", draw.randint(0, 3)) for _ in range(places)]
        self.after = {(place, action): draw.choice((None, *range(places))) if draw.random() < .3 else draw.randrange(places)
                      for place in range(places) for action in "abcd"}
        self.ruled = {pair for pair in self.after if draw.random() < .2}
        self.raising = draw.randrange(places) if raising else -1
        self.asked = 0

    def bad(self, place: int, action: Hashable) -> bool:
        self.asked += 1
        return (place, action) in self.ruled

    def follow(self, place: int, action: Hashable) -> int | None:
        return self.after[place, str(action)]

    def options(self, place: int) -> list[str]:
        if place == self.raising:
            raise LookupError(place)
        return self.open[place]

    def looks(self) -> dict[str, Any]:
        return {"bad": self.bad, "follow": self.follow, "options": self.options}


def test_actions_last_as_long() -> None:
    draw = random.Random(2)
    fewer = 0
    for _ in range(600):
        world, depth = Drawn(draw, False), draw.randint(-1, 6)
        assert [lasts(0, action, depth, **world.looks()) for action in "abcd"] == [
            looked_ahead.lasts(0, action, depth, **world.looks()) for action in "abcd"]
        actions = draw.sample("abcd", draw.randint(0, 4))
        world.asked = 0
        found = furthest(0, actions, depth, **world.looks())
        asked, world.asked = world.asked, 0
        assert found == looked_ahead.furthest(0, actions, depth, **world.looks())
        assert asked <= world.asked
        fewer += asked < world.asked
    assert fewer > 100


def test_what_a_caller_raises_ends_the_look() -> None:
    draw = random.Random(3)
    raised = 0
    for _ in range(300):
        world = Drawn(draw, True)
        found = outcome(lambda: furthest(0, "abcd", 4, **world.looks()))  # noqa: B023
        told = outcome(lambda: looked_ahead.furthest(0, "abcd", 4, **world.looks()))  # noqa: B023
        assert found in (told, "LookupError") if found == "LookupError" else told in (found, "LookupError")
        raised += found == "LookupError"
    assert raised > 50


def test_a_deep_look_needs_no_deep_calls() -> None:
    steps = lasts(0, "on", 50000, bad=lambda place, action: place == 40000, follow=lambda place, action: place + 1, options=lambda place: ["on"])
    assert steps == 40000


def test_as_much_is_taught() -> None:
    draw = random.Random(5)
    for _ in range(300):
        runs = [([draw.randrange(9) for _ in range(draw.randint(0, 3))], draw.random() < .6) for _ in range(12)]
        count, stop, ending = draw.randint(1, 5), draw.randint(0, 30), draw.random() < .5

        def taught(teach: Callable[..., Any]) -> tuple[Any, list[Any]]:
            played, noted = iter(runs), list[Any]()  # noqa: B023

            def keep(lesson: int) -> None:
                if len(noted) == stop:  # noqa: B023
                    raise LookupError(lesson)
                noted.append(lesson)

            told = outcome(lambda: teach(lambda: next(played), keep, count, 12, (lambda: noted.append("over")) if ending else None))  # noqa: B023
            return told if isinstance(told, str) else (told.played, told.paid, told.kept, told.dropped, told.met), noted

        assert taught(teach_to_count) == taught(passed_on.teach_to_count)


def test_a_chain_ends_with_what_a_teacher_raises() -> None:
    assert Chain(1, lambda teacher: teacher * 2).learners(5) == [2, 4, 8, 16, 32]
    assert Chain(1, lambda teacher: teacher).learners(0) == []
    with pytest.raises(ZeroDivisionError):
        Chain(3, lambda teacher: 6 // (teacher - 1)).learners(4) + Chain(1, lambda teacher: 1 // (teacher - 1)).learners(1)


def test_ratios_are_exact() -> None:
    draw = random.Random(7)

    def ratio() -> Fraction:
        return Fraction(draw.randint(-3, 10 ** draw.randint(1, 8)), draw.randint(1, 10 ** draw.randint(1, 8)))

    for _ in range(2000):
        one, other, scores = ratio(), ratio(), [ratio() for _ in range(draw.randint(0, 4))]
        assert outcome(lambda: level(one, other)) == outcome(lambda: passed_on.level(one, other))  # noqa: B023
        assert outcome(lambda: carry_on(scores)) == outcome(lambda: passed_on.carry_on(scores))  # noqa: B023
        costs = [draw.choice((None, Cost(draw.randint(0, 9), draw.randint(0, 9)))) for _ in range(3)]
        assert (outcome(lambda: teaching_gain(costs[0], costs[1] or Cost(), costs[2]))  # noqa: B023
                == outcome(lambda: passed_on.teaching_gain(costs[0], costs[1] or Cost(), costs[2])))  # noqa: B023


def test_a_ratio_beyond_64_bits_is_refused() -> None:
    with pytest.raises(OverflowError):
        level(Fraction(1, 2 ** 40), Fraction(2 ** 40, 3))
    with pytest.raises(OverflowError):
        carry_on([Fraction(1, 2 ** 70), Fraction(1)])


def test_nothing_is_kept_in_memory() -> None:
    prepare = """
from fractions import Fraction
from nca.learning.foresight import furthest
from nca.learning.passing import Chain, carry_on, teach_to_count
def fail(place):
    raise LookupError(place)
def refusing(call):
    try:
        call()
    except LookupError:
        pass
def once():
    look = dict(bad=lambda place, action: place > 6, follow=lambda place, action: place + 1 + len(action) // 40)
    refusing(lambda: furthest(0, ["a" * 40, "b"], 6, options=lambda place: ["c" * 40, "d"], **look))
    refusing(lambda: furthest(0, ["a"], 6, options=lambda place: ["c"] if place < 3 else fail(place), **look))
    refusing(lambda: teach_to_count(lambda: (["x" * 50] * 9, True), str, 3, 5))
    refusing(lambda: teach_to_count(lambda: (["x" * 50] * 9, True), fail, 3, 5))
    Chain("a", lambda teacher: teacher + "b" * 40).learners(4)
    carry_on([Fraction(n + 1, 7) for n in range(9)])
"""
    assert growth(prepare, "once()", 200, 5000) < .5


def test_without_the_kernel_nothing_is_computed() -> None:
    with without_kernel("passing"), pytest.raises(RuntimeError, match="passing"):
        lasts(0, "a", 0, bad=lambda place, action: False, follow=lambda place, action: 0, options=lambda place: [])
