from itertools import combinations, islice, permutations
from random import Random

import pytest
from structure_references import reference_described, reference_may_be_alike, reference_readings, reference_renaming

from nca.learning.correspondence import Doubt, Structure, alike, described, may_be_alike, readings, renaming

RING: Structure = ((0,) * 6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)])
RINGS: Structure = ((0,) * 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)])


def _renamed(structure: Structure, names: list[int]) -> Structure:
    marks, joins = structure
    moved = [marks[0]] * len(marks)
    for part, name in enumerate(names):
        moved[name] = marks[part]
    return tuple(moved), [(names[one], names[other]) for one, other in joins]


def _searched(first: Structure, second: Structure) -> bool:
    """Whether some pairing among all of them keeps marks and joins."""
    (marks, joins), (others, theirs) = first, second
    mine = {frozenset(join) for join in joins}
    wanted = {frozenset(join) for join in theirs}
    return len(marks) == len(others) and any(
        all(others[names[part]] == marks[part] for part in range(len(marks)))
        and {frozenset((names[one], names[other])) for one, other in mine} == wanted
        for names in permutations(range(len(marks))))


def test_a_structure_renamed_is_the_same_and_the_pairing_keeps_marks_and_joins() -> None:
    drawn = Random(0)
    for _ in range(40):
        size = drawn.randrange(2, 13)
        joins = [pair for pair in combinations(range(size), 2) if drawn.random() < 0.4]
        first: Structure = (tuple(drawn.randrange(2) for _ in range(size)), joins)
        names = list(range(size))
        drawn.shuffle(names)
        second = _renamed(first, names)
        found = renaming(first, second)
        assert found is not None and sorted(found) == list(range(size))
        assert all(second[0][found[part]] == first[0][part] for part in range(size))
        assert ({frozenset((found[one], found[other])) for one, other in joins}
                == {frozenset(join) for join in second[1]})


def test_parts_described_alike_need_not_make_structures_the_same() -> None:
    one, other = described([RING, RINGS])
    assert len(set(one)) == 1 and one == other
    assert not alike(RING, RINGS) and alike(RINGS, RINGS)


def test_the_search_agrees_with_trying_every_pairing() -> None:
    drawn, same = Random(1), 0
    for _ in range(150):
        joins = drawn.sample(list(combinations(range(6), 2)), 7)
        theirs = drawn.sample(list(combinations(range(6), 2)), 7)
        first, second = ((0,) * 6, joins), ((0,) * 6, theirs)
        assert alike(first, second) == _searched(first, second)
        same += alike(first, second)
    assert 0 < same < 150


def test_marks_keep_structures_apart_and_malformed_joins_are_refused() -> None:
    line: Structure = (("a", "b", "a"), [(0, 1), (1, 2)])
    assert alike(line, (("a", "a", "b"), [(0, 2), (2, 1)]))
    assert not alike(line, (("b", "a", "a"), [(0, 1), (1, 2)]))
    assert not alike(line, (("a", "b"), [(0, 1)]))
    assert alike(((), []), ((), []))
    with pytest.raises(ValueError):
        alike((("a",), [(0, 0)]), (("a",), []))


def test_structures_read_with_doubts_may_be_the_same_where_some_reading_of_each_is() -> None:
    """A run from part 0 to part 2 drawn over part 1 reads as the run, its halves, or the run with a half or both."""
    doubt = [[(0, 2)], [(0, 1), (1, 2)], [(0, 2), (0, 1)], [(0, 2), (1, 2)], [(0, 2), (0, 1), (1, 2)]]
    read: Structure = ((0,) * 4, [(0, 1), (1, 2), (0, 2), (2, 3)])
    assert [joins for _, joins in readings(read, [doubt])] == [
        [(0, 2), (2, 3)], [(0, 1), (1, 2), (2, 3)], [(0, 1), (0, 2), (2, 3)], [(0, 2), (1, 2), (2, 3)],
        [(0, 1), (0, 2), (1, 2), (2, 3)]]
    line: Structure = ((0,) * 4, [(0, 1), (1, 2), (2, 3)])
    assert not alike(read, line) and may_be_alike(read, line, [doubt]) and may_be_alike(line, read, (), [doubt])
    star: Structure = ((0,) * 4, [(0, 1), (0, 2), (0, 3)])
    assert may_be_alike(read, star, [doubt])
    assert not may_be_alike(read, ((0,) * 4, [(0, 1), (2, 3)]), [doubt])
    assert not may_be_alike(read, ((0,) * 5, [(0, 1), (1, 2), (2, 3)]), [doubt])
    assert may_be_alike(read, line, [doubt], most=4) is False and may_be_alike(read, read, [doubt], [doubt], most=4)


def _drawn(drawn: Random, size: int, share: float) -> Structure:
    marks = tuple(drawn.choice(["a", None, (1, 2)][:drawn.choice([1, 1, 3])]) for _ in range(size))
    return marks, [pair if drawn.random() < 0.5 else pair[::-1] for pair in combinations(range(size), 2)
                   if drawn.random() < share]


def _doubted(drawn: Random, size: int) -> list[Doubt]:
    return [[[(one, other) for one, other in (drawn.sample(range(size), 2) for _ in range(drawn.randrange(3)))]
             for _ in range(drawn.randrange(1, 4))] for _ in range(drawn.randrange(3))] if size > 2 else []


@pytest.mark.parametrize("seed", range(200))
def test_structures_are_told_apart_as_by_the_reference(seed: int) -> None:
    """Random structures, renamed ones, ones a join short, with doubts and without: the same numbers, the same pairing
    among all that would do, and the same answer where readings are doubted."""
    drawn = Random(seed)
    size, share = drawn.randrange(12), drawn.choice([0.1, 0.4, 0.9])
    first = _drawn(drawn, size, share)
    names = list(range(size))
    drawn.shuffle(names)
    second = _renamed(first, names) if size and drawn.random() < 0.7 else _drawn(drawn, size + drawn.randrange(2), share)
    if drawn.random() < 0.3:
        second = second[0], second[1][1:]
    assert described([first, second, first]) == reference_described([first, second, first])
    assert renaming(first, second) == reference_renaming(first, second)
    mine, theirs, most = _doubted(drawn, size), _doubted(drawn, len(second[0])), drawn.choice([2, 20_000])
    assert (may_be_alike(first, second, mine, theirs, most)
            == reference_may_be_alike(first, second, mine, theirs, most))
    assert list(readings(first, mine)) == list(reference_readings(first, mine))
    assert list(readings(first, [*mine, []])) == []


def test_a_join_given_twice_is_one_join_and_a_malformed_one_is_always_refused() -> None:
    twice: Structure = ((0,) * 3, [(0, 1), (1, 0), (1, 2)])
    once: Structure = ((0,) * 3, [(0, 1), (1, 2)])
    assert alike(twice, once) and may_be_alike(twice, once, most=0) and may_be_alike(once, twice)
    for join in ((0, 0), (0, 3), (-1, 0)):
        with pytest.raises(ValueError):
            may_be_alike(once, ((0,) * 3, [join]))
        with pytest.raises(ValueError):
            may_be_alike(once, once, [[[join]]])
        with pytest.raises(ValueError):
            next(readings(once, [[[join]]]))


def test_readings_are_given_one_after_another_however_many_there_are() -> None:
    doubts = [[[(0, 1)], [(1, 2)]]] * 80
    first = list(islice(readings(((0,) * 3, []), doubts), 3))
    assert [joins for _, joins in first] == [[(0, 1)], [(0, 1), (1, 2)], [(0, 1), (1, 2)]]


def test_long_structures_are_paired_without_a_limit_on_their_parts() -> None:
    size = 3000
    line: Structure = ((0,) * size, [(part, part + 1) for part in range(size - 1)])
    found = renaming(line, _renamed(line, list(range(size))[::-1]))
    assert found is not None and sorted(found) == list(range(size))
