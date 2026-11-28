from fractions import Fraction
from random import Random

import pytest

from nca.learning.passing import Chain, Cost, carry_on, level, teach_to_count, teaching_gain


def test_only_the_lessons_of_paid_runs_are_kept_and_the_count_is_met() -> None:
    outcomes = iter([(["a", "b"], True), (["wrong"], False), (["c"], True), (["never played"], True)])
    kept: list[str] = []
    ended: list[int] = []
    told = teach_to_count(lambda: next(outcomes), kept.append, count=2, limit=10, after=lambda: ended.append(len(kept)))
    assert kept == ["a", "b", "c"]
    assert (told.played, told.paid, told.kept, told.dropped, told.met) == (3, 2, 3, 1, True)
    assert ended == [2, 2, 3]


def test_teaching_stops_at_the_limit_with_the_count_unmet() -> None:
    told = teach_to_count(lambda: (["x"], False), lambda lesson: None, count=1, limit=4)
    assert (told.played, told.paid, told.kept, told.dropped, told.met) == (4, 0, 0, 4, False)


@pytest.mark.parametrize(("count", "limit"), [(0, 3), (4, 3), (1.0, 3)])
def test_a_count_must_be_positive_and_within_the_limit(count: int, limit: int) -> None:
    with pytest.raises(ValueError):
        teach_to_count(lambda: ([], True), lambda lesson: None, count=count, limit=limit)


def test_a_pupil_taught_to_a_count_holds_as_many_lessons_whatever_its_teacher_fails() -> None:
    """The lessons kept do not shrink along a chain of teachers who fail a run in five."""
    chance = Random(0)

    def taught_by(teacher: int) -> int:
        kept: list[int] = []
        teach_to_count(lambda: ([teacher, teacher], chance.random() < 0.8), kept.append, count=50, limit=500)
        return len(kept)

    assert Chain(0, taught_by).learners(5) == [100] * 5


def test_the_level_is_the_shortfall_over_the_share_recovered_and_holds_along_a_chain() -> None:
    recovered, shortfall = Fraction(3, 4), Fraction(1, 10)
    bound = level(recovered, shortfall)
    assert bound == Fraction(2, 15)
    errors = Chain(Fraction(1, 20), lambda error: (1 - recovered) * error + shortfall).learners(12)
    assert all(error <= bound for error in errors)
    worse = Chain(Fraction(1, 2), lambda error: (1 - recovered) * error + shortfall).learners(12)
    assert worse[-1] - bound <= (1 - recovered) ** 12 * (Fraction(1, 2) - bound)
    with pytest.raises(ValueError):
        level(Fraction(0), shortfall)


def test_cost_adds_and_gain_is_cost_alone_over_cost_taught() -> None:
    taught = Cost(acted=300, learned=600) + Cost(acted=300, messages=50)
    assert taught.total == 1250
    assert teaching_gain(Cost(acted=1000, learned=4000), taught) == (Fraction(4), True)
    assert teaching_gain(None, taught, budget=Cost(learned=2500)) == (Fraction(2), False)
    with pytest.raises(ValueError):
        teaching_gain(None, taught)


def test_carry_on_is_each_pupil_over_its_teacher() -> None:
    assert carry_on([Fraction(4, 5), Fraction(4, 5), Fraction(3, 5)]) == [Fraction(1), Fraction(3, 4)]
    with pytest.raises(ValueError):
        carry_on([Fraction(0), Fraction(1)])
