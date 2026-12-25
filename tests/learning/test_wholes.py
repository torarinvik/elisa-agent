from collections.abc import Hashable
from random import Random
from typing import Any

import numpy as np
import pytest
from structure_references import ReferenceWhole

from nca import native
from nca.learning.inquiry import Inquiry
from nca.learning.relations import pool, read, value
from nca.learning.wholes import CodedWhole, InTurn, Whole

SLOTS = ("shown", "offered")


def _parts(situation: dict[str, tuple[int, int]]) -> dict[str, tuple[str, dict[str, int]]]:
    return {name: ("pair", dict(zip(SLOTS, pair, strict=True))) for name, pair in situation.items()}


def _whole() -> Whole:
    return Whole(_parts, {"pair": Inquiry((*map(value, SLOTS), *pool({"mark": SLOTS})), read, largest=2)})


def test_a_takeover_teaches_every_part_and_what_one_part_shows_holds_of_the_others() -> None:
    """Good when each part offers what it shows; only the first part is ever offered wrongly (THEORY 57.1, 57.2)."""
    rng, whole = Random(1), _whole()
    for _ in range(40):
        shown = {name: rng.randrange(4) for name in ("first", "second", "third")}
        right = {name: (mark, mark) for name, mark in shown.items()}
        whole.correct(right | {"first": (shown["first"], (shown["first"] + 1) % 4)}, right, "take")
    held = {name: (7, 7) for name in ("first", "second", "third", "fourth")}
    assert whole.against(held, "take")[0] == 0
    assert whole.against(held | {"third": (7, 9)}, "take")[0] == 1
    assert whole.against(held | {"second": (7, 9), "fourth": (5, 6)}, "take")[0] == 2
    offered = [held | {"fourth": (7, 8)}, held, held | {"first": (1, 2), "third": (3, 2)}]
    assert whole.choose([(situation, "take") for situation in offered], Random(0)) == 1


def test_parts_the_proposal_shares_with_the_right_whole_or_has_alone_are_not_blamed() -> None:
    whole, judged = _whole(), []
    whole.learners = {"pair": type("Kept", (), {"judge": lambda _, seen, action, good: judged.append((seen, good)),
                                                 "votes": lambda *_: (0.0, 0.0), "unmet": lambda *_: 0})()}
    whole.correct({"first": (1, 2), "second": (3, 3), "spare": (5, 6)}, {"first": (1, 1), "second": (3, 3)}, "take")
    assert judged == [({"shown": 1, "offered": 1}, True), ({"shown": 3, "offered": 3}, True),
                      ({"shown": 1, "offered": 2}, False)]


def test_where_many_parts_differ_only_those_never_seen_good_are_blamed() -> None:
    """Good when no part offers what it shows; a wrong whole differs from the right one in every part (57.5)."""
    rng, whole = Random(2), _whole()
    names = ("first", "second", "third", "fourth", "fifth")
    for _ in range(60):
        shown = {name: rng.randrange(8) for name in names}
        clash, free = rng.choice(names), rng.choice(sorted(set(range(8)) - set(shown.values())))
        whole.correct({name: (mark, shown[clash]) for name, mark in shown.items()},
                      {name: (mark, free) for name, mark in shown.items()}, "take")
    held = {name: (20 + place, 9) for place, name in enumerate(names)}
    assert whole.against(held, "take")[0] == 0
    assert whole.against(held | {"third": (9, 9)}, "take")[0] == 1


def test_every_whole_offered_teaches_once_the_right_one_is_known_and_what_is_held_is_not_recorded_again() -> None:
    """Each part has one good value: a part any other whole has otherwise is bad (THEORY 57.5)."""
    whole = _whole()
    learner = whole.learners["pair"]
    offered = [{"first": (1, 1), "second": (2, 2)}, {"first": (1, 3), "second": (2, 2)},
               {"first": (1, 1), "second": (2, 5)}, {"first": (1, 3), "second": (2, 5)}]
    again = [{"first": (4, 4), "second": (7, 7)}, {"first": (4, 6), "second": (7, 7)}, {"first": (4, 4), "second": (7, 8)}]
    whole.study(offered, 0, "take")
    whole.study(again, 0, "take")
    kept = learner.judgements
    assert 0 < sum(good for _, _, good in learner.cases) < kept <= 6
    more = [{"first": (9, 9), "second": (0, 0)}, {"first": (9, 0), "second": (0, 0)}, {"first": (9, 9), "second": (0, 3)}]
    assert whole.choose([(seen, "take") for seen in more], Random(0)) == 0
    whole.study(more, 0, "take")
    assert learner.judgements == kept


def test_a_later_chooser_decides_only_among_the_candidates_the_earlier_one_holds_level() -> None:
    class Held:
        def __init__(self, against: dict[str, tuple[float, ...]]) -> None:
            self.held = against

        def against(self, situation: str, action: Hashable) -> tuple[float, ...]:
            return self.held[situation]

    first = Held({"a": (0, 1), "b": (0, 1), "c": (1, 0)})
    second = Held({"a": (2.5,), "b": (0.5,), "c": (0.0,)})
    both = InTurn(first, second)
    assert both.against("b", "take") == (0, 1, 0.5)
    assert all(both.choose([(name, "take") for name in "abc"], Random(seed)) == 1 for seed in range(5))
    assert all(InTurn(second, first).choose([(name, "take") for name in "abc"], Random(seed)) == 2 for seed in range(5))


class _Tallies:
    """A learner that keeps what it is asked and told, whose votes often tie and round differently in every order."""

    def __init__(self) -> None:
        self.asked: list[tuple[Any, ...]] = []
        self.held: dict[tuple[str, Hashable, bool], int] = {}

    def votes(self, situation: Any, action: Hashable) -> tuple[float, float]:
        self.asked.append(("votes", repr(situation), action))
        good, bad = (self.held.get((repr(situation), action, good), 0) for good in (True, False))
        return good * 0.1, bad * (0.1 + 1e-10 * (len(self.held) % 3))

    def unmet(self, situation: Any, action: Hashable, together: int = 1) -> int:
        self.asked.append(("unmet", repr(situation), action, together))
        return sum(map(ord, repr(situation))) % 3

    def judge(self, situation: Any, action: Hashable, good: bool) -> None:
        self.asked.append(("judge", repr(situation), action, good))
        key = repr(situation), action, good
        self.held[key] = self.held.get(key, 0) + 1


def test_the_learners_are_asked_and_told_what_the_reference_asks_and_tells_them() -> None:
    names, sorts, contents = (("a", 1), "b", 3, None, "e"), ("x", "y"), ([1, 2], [1, 3], (1, 2), 1, True, "s")
    for seed in range(120):
        rng = Random(seed)
        together, kept = rng.randrange(1, 4), {name: rng.choice(sorts) for name in names}
        learners = [{sort: _Tallies() for sort in sorts} for _ in range(2)]
        pair = [kind(lambda seen: seen, held, together) for kind, held in zip((Whole, ReferenceWhole), learners, strict=True)]
        for _ in range(12):
            offered = [{name: (kept[name], rng.choice(contents)) for name in rng.sample(names, rng.randrange(len(names) + 1))}
                       for _ in range(rng.randrange(1, 5))]
            right, action, draw = rng.randrange(len(offered)), rng.choice("lr"), rng.random()
            answers = []
            for whole in pair:
                whole.correct(offered[0], offered[-1], action)
                whole.study(offered, right, action)
                answers.append(([whole.against(one, action) for one in offered],
                                whole.choose([(one, action) for one in offered], Random(draw))))
            assert answers[0] == answers[1]
        assert [held.asked for held in learners[0].values()] == [held.asked for held in learners[1].values()]


def test_what_a_learner_raises_reaches_the_caller_and_what_was_judged_before_stays() -> None:
    class Refusing(_Tallies):
        def judge(self, situation: Any, action: Hashable, good: bool) -> None:
            if situation == "second":
                raise LookupError(situation)
            super().judge(situation, action, good)

    learner = Refusing()
    whole = Whole(lambda names: {name: ("one", name) for name in names}, {"one": learner})
    with pytest.raises(LookupError, match="second"):
        whole.correct((), ("first", "second", "third"), "take")
    assert learner.asked == [("judge", repr("first"), "take", True)]
    with pytest.raises(IndexError):
        whole.study([("first",)], 1, "take")
    with pytest.raises(KeyError):
        Whole(lambda _: {"a": ("other", 1)}, {"one": learner}).against(None, "take")


def test_a_choice_needs_candidates_with_as_many_numbers_against_each() -> None:
    chooser = type("Uneven", (), {"against": lambda _, situation, action: (0.0,) * situation})()
    with pytest.raises(ValueError, match="as many numbers"):
        InTurn(chooser).choose([(1, "take"), (2, "take")], Random(0))
    with pytest.raises(ValueError, match="among candidates"):
        InTurn(chooser).choose([], Random(0))


def test_wholes_need_their_compiled_kernel(monkeypatch: pytest.MonkeyPatch) -> None:
    whole = _whole()
    monkeypatch.setattr(native, "load", lambda *_: None)
    with pytest.raises(RuntimeError, match="wholes"):
        whole.against({"first": (1, 1)}, "take")


def test_coded_wholes_are_judged_as_wholes_of_named_parts() -> None:
    for seed in range(60):
        rng, together = Random(seed), 1 + seed % 3
        coded, plain = (Inquiry(range(3), lambda seen, probe: seen[probe], largest=2, coded=True) for _ in range(2))
        rows_of, parts_of = CodedWhole(coded, together), ReferenceWhole(lambda seen: seen, {"part": plain}, together)
        for _ in range(12):
            offered = [{name: ("part", tuple(rng.randrange(3) for _ in range(3)))
                        for name in rng.sample(range(5), rng.randrange(6))} for _ in range(rng.randrange(2, 5))]
            action, right = rng.choice("lr"), rng.randrange(len(offered))

            def laid(wholes: list[dict[int, tuple[str, tuple[int, ...]]]]) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
                rows = [seen for whole in wholes for _, seen in whole.values()]
                return (np.array(rows, dtype=np.int64).reshape(-1, 3), np.array([name for whole in wholes for name in whole], dtype=np.int64),
                        np.cumsum([len(whole) for whole in wholes]))

            rows_of.correct(*laid(offered[:2]), action)
            parts_of.correct(*offered[:2], action)
            rows_of.study(*laid(offered), right, action)
            parts_of.study(offered, right, action)
            actions = [rng.choice("lrn") for _ in offered]
            assert [tuple(row) for row in rows_of.against(*laid(offered), actions).tolist()] == [
                parts_of.against(whole, asked) for whole, asked in zip(offered, actions, strict=True)]
        assert coded.cases == plain.cases and coded.view == plain.view


def test_coded_wholes_refuse_what_does_not_fit() -> None:
    whole = CodedWhole(Inquiry(range(2), lambda seen, probe: seen[probe], largest=1, coded=True))
    rows, names = np.zeros((2, 2), dtype=np.int64), np.arange(2)
    for refused in ((names, [1, 1], 0), (names[:1], [1, 2], 0), (names, [2, 1], 0), (names, [1, 2], 2), (names, [1, 2], -1)):
        with pytest.raises(ValueError, match="do not fit"):
            whole.study(rows, *refused, "take")
    with pytest.raises(ValueError, match="do not fit"):
        whole.study(rows - 1, names, [1, 2], 0, "take")
    for wrong in (rows[:, :1], rows[0], rows.astype(float)):
        with pytest.raises(ValueError, match="int64 rows of 2 readings"):
            whole.study(wrong, names, [1, 2], 0, "take")
    assert whole.learner.judgements == 0
    with pytest.raises(ValueError, match="only a coded learner"):
        CodedWhole(Inquiry(range(2), lambda seen, probe: seen[probe], largest=1))
