import math

import pytest

from nca.learning.behaviour_table import BehaviourTable, budget_shares


def table() -> BehaviourTable[str]:
    built: BehaviourTable[str] = BehaviourTable((0, 1, 2), lambda value: value)
    for name, outputs in (("a", (0, 0, 0)), ("b", (0, 1, 0)), ("c", (1, 1, 0)), ("d", (1, 2, 3))):
        assert built.add(name, outputs)
    return built


def test_duplicate_behaviour_keeps_the_earliest() -> None:
    built = table()
    assert not built.add("later", (0, 0, 0))
    assert built.hypotheses == ["a", "b", "c", "d"]


def test_narrowing_uses_a_goals_own_cases_and_stops_early() -> None:
    built: BehaviourTable[int] = BehaviourTable((0,), lambda value: value)
    for factor in (1, 2, 3):
        built.add(factor, (factor,))
    found = built.narrow([(1, 2), (5, 10), (6, 12)], lambda factor, item: factor * item)
    assert (found.hypothesis, found.labels, found.evaluations) == (2, 1, 3)
    missing = built.narrow([(1, 9), (5, 10)], lambda factor, item: factor * item)
    assert (missing.hypothesis, missing.labels, missing.evaluations) == (None, 1, 3)


def test_answers_are_compared_by_their_keys_as_python_compares_them() -> None:
    nothing = math.nan
    built: BehaviourTable[str] = BehaviourTable((0,), lambda value: value)
    for name, output in (("whole", 1), ("nothing", nothing), ("other", 2)):
        built.add(name, (output,))
    built.key = lambda value: [value]  # type: ignore[assignment,return-value]
    assert built.narrow([(0, 1.0)], lambda name, item: {"whole": 1, "nothing": 5, "other": 2}[name]).hypothesis == "whole"
    built.key = lambda value: value
    assert built.narrow([(0, nothing)], lambda name, item: nothing).hypothesis is None


def test_what_running_a_hypothesis_raises_is_raised() -> None:
    def run(name: str, item: int) -> int:
        raise LookupError(name)

    with pytest.raises(LookupError, match="a"):
        table().narrow([(0, 0)], run)


def test_budget_shares_follow_the_root_of_goal_counts() -> None:
    assert budget_shares((1, 4), 300) == (100, 200)
