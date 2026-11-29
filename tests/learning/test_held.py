from collections.abc import Hashable
from random import Random

from nca.learning.held import Held

Met = tuple[int, int]
TIES = {0: "p", 1: "q", 2: "r"}


def propose(met: Met) -> list[tuple[Hashable, Hashable, Hashable]]:
    """Two readings, each taking one of the two numbers; under a reading the number's remainder may say any letter."""
    return [((name, "reading"), (number % 3, letter), letter) for name, number in zip(("left", "right"), met, strict=True)
            for letter in "pqr"]


def made(thing: Hashable) -> tuple[Hashable, ...]:
    assert isinstance(thing, tuple)
    return (("reads", thing[0]),) if thing[1] == "reading" else (("ties", *thing),)


def cases(count: int, seed: int, side: int) -> list[tuple[Met, str]]:
    rng, out = Random(seed), []
    for _ in range(count):
        met = (rng.randrange(30), rng.randrange(30))
        out.append((met, TIES[met[side] % 3]))
    return out


def right(learner: Held[Met], kind: str, seed: int, side: int) -> int:
    return sum(learner.says(met, kind) == value for met, value in cases(100, seed, side))


def test_the_reading_that_foretells_the_answers_comes_to_be_believed() -> None:
    learner: Held[Met] = Held(propose)
    learner.learn(cases(12, 1, 0), "one")
    assert right(learner, "one", 2, 0) >= 95
    assert learner.believed((4, 5), "one")["left", "reading"] > 0.99


def test_a_lead_from_another_kind_is_overcome_by_a_few_cases() -> None:
    learner: Held[Met] = Held(propose, made=made)
    learner.learn(cases(40, 3, 0), "one")
    assert learner.believed((4, 5), "two")["left", "reading"] > 0.8
    learner.learn(cases(12, 4, 1), "two")
    assert right(learner, "two", 5, 1) >= 95
    assert right(learner, "one", 6, 0) >= 95


def test_what_another_kind_taught_is_used_before_any_case_of_a_new_one() -> None:
    learner: Held[Met] = Held(propose, made=made)
    learner.learn(cases(40, 7, 0), "one")
    assert right(learner, "new", 8, 0) >= 95
    assert right(Held(propose, made=made), "new", 8, 0) < 60


def test_a_kind_starts_from_the_others_and_never_from_its_own_cases() -> None:
    learner: Held[Met] = Held(propose, made=made)
    learner.learn(cases(20, 9, 0), "one")
    assert not learner.others("one")
    assert learner.others("two")["reads", "left"] > 19


def test_the_hold_is_one_of_those_given_and_where_nothing_is_proposed_nothing_is_said() -> None:
    learner: Held[Met] = Held(propose, hold=(0.5, 2.0))
    learner.learn(cases(10, 10, 0), "one")
    assert learner.hold in (0.5, 2.0)
    empty: Held[Met] = Held(lambda met: [], hold=1.0)
    empty.learn(cases(3, 11, 0), "one")
    assert empty.says((1, 2), "one") is None
