from collections.abc import Hashable
from random import Random

from nca.learning.signs import Part, Signed, Way

Met = tuple[tuple[str, ...], int, int]


def propose(met: Met) -> list[tuple[Way, int]]:
    """Two numbers joined in one of three ways, written once or twice over."""
    _, a, b = met
    joined = {"plus": a + b, "less": a - b, "times": a * b}
    return [((("join", name), ("over", over)), over * value) for name, value in joined.items() for over in (1, 2)]


def signs(met: Met) -> tuple[str, ...]:
    return met[0]


def cases(count: int, seed: int) -> list[tuple[Met, int]]:
    """Cases told in made-up words: one word for each joining, one for each count, two that say nothing."""
    rng, out = Random(seed), []
    for _ in range(count):
        name, word = rng.choice((("plus", "dax"), ("less", "wug"), ("times", "blick")))
        over, count_word = rng.choice(((1, "fep"), (2, "zim")))
        a, b = rng.randrange(2, 30), rng.randrange(2, 30)
        value = {"plus": a + b, "less": a - b, "times": a * b}[name] * over
        out.append((((word, count_word, "the", rng.choice(("so", "now"))), a, b), value))
    return out


def test_words_come_to_stand_with_the_parts_that_gave_the_answers() -> None:
    learner: Signed[Met] = Signed(propose, signs)
    assert learner.learn(cases(60, 1)) == 60
    right = sum(learner.says(met) == value for met, value in cases(100, 2))
    assert right >= 95
    table = learner.table(("wug", "zim"))
    assert table["join", "less"] > 0.7 and table["over", 2] > 0.7


def test_a_sign_that_decides_nothing_counts_for_nothing_and_one_that_settles_counts() -> None:
    learner: Signed[Met] = Signed(propose, signs)
    learner.learn(cases(80, 3))
    assert learner.decides("join", "the") < 0.05
    assert learner.decides("join", "blick") > 0.5
    assert learner.decides("over", "blick") < 0.2 < learner.decides("over", "zim")
    with_the, without = learner.table(("dax", "fep", "the")), learner.table(("dax", "fep"))
    assert abs(with_the["join", "plus"] - without["join", "plus"]) < 0.02


def test_beliefs_within_a_slot_sum_to_under_one_and_a_part_not_seen_is_left_room() -> None:
    learner: Signed[Met] = Signed(propose, signs)
    learner.learn(cases(40, 4))
    table = learner.table(("dax", "zim", "the"))
    for slot in ("join", "over"):
        total = sum(belief for (at, _), belief in table.items() if at == slot)
        assert 0.9 < total < 1.0


def test_a_part_made_of_pieces_starts_from_what_its_pieces_were_worth() -> None:
    def made(part: Part) -> tuple[Hashable, ...]:
        return tuple(part[1]) if part[0] == "word" else ()

    def spelled(met: str) -> list[tuple[Way, str]]:
        return [((("word", met),), met), ((("word", met[::-1]),), met[::-1])]

    learner: Signed[str] = Signed(spelled, lambda met: (), made=made, first=lambda piece: 0.1)
    assert learner.start(("word", "ab")) == learner.start(("word", "zz"))
    learner.learn([(word, word) for word in ("ab", "ba", "aab", "abb")])
    assert learner.start(("word", "ab")) > learner.start(("word", "zz"))
    assert learner.start(("word", "ab")) > learner.start(("word", "abab"))


def test_where_nothing_is_proposed_nothing_is_said() -> None:
    learner: Signed[Met] = Signed(lambda met: [], signs)
    assert learner.learn(cases(3, 5)) == 0
    assert learner.says((("dax",), 1, 2)) is None
