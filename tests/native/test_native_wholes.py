"""Native judging of wholes by their parts against the Python that it replaced."""

from __future__ import annotations

import random
from collections.abc import Callable, Hashable
from typing import Any

import pytest
from reference import judged_wholes as reference
from repeated import growth
from without_kernel import without_kernel

from nca import native
from nca.learning.wholes import InTurn, Whole

pytestmark = pytest.mark.skipif(native.load("wholes") is None, reason="needs the native kernel")
NAMES = ("first", 2, ("third",), None, "fifth")


class Learner:
    """Votes at random, but the same for the same question, and keeps what it is told. It raises at one question."""

    def __init__(self, seed: int, stop: int) -> None:
        self.seed, self.stop, self.asked = seed, stop, 0
        self.told: list[tuple[Any, ...]] = []

    def _draw(self, *question: Any) -> random.Random:
        self.asked += 1
        if self.asked == self.stop:
            raise LookupError(question)
        return random.Random(repr((self.seed, question, len(self.told))))

    def votes(self, seen: Any, action: Hashable) -> tuple[float, float]:
        draw = self._draw("votes", seen, action)
        return draw.randint(0, 3) / 2, draw.randint(0, 3)

    def judge(self, seen: Any, action: Hashable, good: bool) -> None:
        self._draw("judge")
        assert type(good) is bool
        self.told.append((seen, action, good))

    def unmet(self, seen: Any, action: Hashable, together: int = 1) -> int:
        return self._draw("unmet", seen, action, together).randint(0, 2)


def outcome(call: Callable[[], Any]) -> Any:
    try:
        return call()
    except (LookupError, ValueError) as error:
        return type(error).__name__


def lived(kind: Any, seed: int) -> Any:
    """What a chooser of wholes says and tells its learners in a random life."""
    draw = random.Random(seed)
    learners = {sort: Learner(seed + sort, draw.choice((0, 0, 0, 40))) for sort in range(2)}
    sorts = {name: draw.randrange(2) for name in NAMES}
    whole = kind(lambda situation: {name: (sorts[name], seen) for name, seen in situation}, learners, draw.randint(1, 2))

    def situation() -> list[tuple[Hashable, dict[str, int]]]:
        return [(name, {"seen": draw.randrange(2)}) for name in draw.sample(NAMES, draw.randint(0, 5))]

    heard = []
    for _ in range(12):
        action, wholes = draw.choice("ab"), [situation() for _ in range(draw.randint(1, 4))]
        heard.append((
            outcome(lambda: whole.against(wholes[0], action)),  # noqa: B023
            outcome(lambda: whole.choose([(one, action) for one in wholes], draw)),  # noqa: B023
            outcome(lambda: whole.correct(wholes[0], wholes[-1], action)),  # noqa: B023
            outcome(lambda: whole.study(wholes, draw.randrange(len(wholes)), action))))  # noqa: B023
    return heard, [learner.told for learner in learners.values()]


def test_the_same_parts_are_blamed() -> None:
    lives = [lived(Whole, seed) for seed in range(300)]
    assert lives == [lived(reference.Whole, seed) for seed in range(300)]
    assert any("LookupError" in told for heard, _ in lives for told in heard)


class Held:
    def __init__(self, draw: random.Random) -> None:
        self.width = draw.randint(0, 2)
        self.held = [tuple(draw.randint(0, 1) / 2 for _ in range(self.width)) for _ in range(6)]
        self.asked = 0

    def against(self, situation: int, action: Hashable) -> tuple[float, ...]:
        self.asked += 1
        return self.held[situation]


def test_choosers_are_heard_in_turn() -> None:
    draw = random.Random(4)
    fewer = 0
    for seed in range(600):
        choosers = [Held(draw) for _ in range(draw.randint(1, 4))]
        pairs = [(draw.randrange(6), "a") for _ in range(draw.randint(0, 6))]
        found = outcome(lambda: InTurn(*choosers).choose(pairs, random.Random(seed)))  # noqa: B023
        asked = sum(chooser.asked for chooser in choosers)
        assert found == outcome(lambda: reference.InTurn(*choosers).choose(pairs, random.Random(seed)))  # noqa: B023
        assert InTurn(*choosers).against(2, "a") == reference.InTurn(*choosers).against(2, "a")
        fewer += asked < len(choosers) * len(pairs)
    assert fewer > 100


def test_nothing_is_kept_in_memory() -> None:
    prepare = """
from random import Random
from nca.learning.wholes import InTurn, Whole
class Learner:
    def votes(self, seen, action): return (seen[0] % 3, 1.5)
    def judge(self, seen, action, good): return None if seen[0] < 9 else 1 // 0
    def unmet(self, seen, action, together): return seen[0] % 2
whole = Whole(lambda met: {("name", at): ("sort", ["x" * 60, number][1:]) for at, number in enumerate(met)}, {"sort": Learner()})
def refusing(call):
    try:
        call()
    except ZeroDivisionError:
        pass
def once():
    whole.choose([([1, 2, 3], "a"), ([2, 2, 2], "a")], Random(1))
    InTurn(whole, whole).choose([([1, 2, 3], "a"), ([2, 2, 2], "a")], Random(1))
    InTurn(whole, whole).against([1, 2], "a")
    for other in [4, 5, 6], [4, 9, 6]:
        refusing(lambda: whole.correct([1, 2, 3], other, "a"))
        refusing(lambda: whole.study([[1, 2, 3], other, [1, 2, 9]], 1, "a"))
"""
    assert growth(prepare, "once()", 200, 5000) < .5


def test_without_the_kernel_nothing_is_computed() -> None:
    with without_kernel("wholes"), pytest.raises(RuntimeError, match="wholes"):
        InTurn().against(0, "a")
