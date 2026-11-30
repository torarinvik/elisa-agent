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


def test_a_part_whose_start_is_too_small_to_be_written_is_believed_nought_and_stops_nothing() -> None:
    def made(part: Part) -> tuple[Hashable, ...]:
        return tuple(part[1]) if part[0] == "word" else ()

    def spelled(met: str) -> list[tuple[Way, str]]:
        return [((("word", met),), "short"), ((("word", met * 400),), "long")]

    learner: Signed[str] = Signed(spelled, lambda met: ("said",), made=made, first=lambda piece: 0.1)
    assert learner.learn([(word, "short") for word in ("ab", "ba", "aab", "abb")]) == 4
    assert learner.start(("word", "ab" * 400)) == 0.0
    assert learner.factor(("word", "ab" * 400), "said") >= 0.0
    assert learner.says("ab") == "short"


def test_where_nothing_is_proposed_nothing_is_said() -> None:
    learner: Signed[Met] = Signed(lambda met: [], signs)
    assert learner.learn(cases(3, 5)) == 0
    assert learner.says((("dax",), 1, 2)) is None


def test_a_sign_that_holds_one_part_is_taken_at_its_word_after_a_few_cases() -> None:
    learner: Signed[Met] = Signed(propose, signs)
    learner.learn(cases(15, 6))
    assert sum(learner.says(met) == value for met, value in cases(100, 7)) >= 95
    assert learner.factor(("join", "less"), "wug") > 2.5
    assert learner.factor(("join", "plus"), "wug") < 0.01
    assert abs(learner.factor(("join", "plus"), "the") - 1) < 0.05


def test_a_sign_used_with_two_parts_holds_neither_and_rules_neither_out() -> None:
    def shared(count: int, seed: int) -> list[tuple[Met, int]]:
        rng, out = Random(seed), []
        for _ in range(count):
            name, words = rng.choice((("plus", ("mip", "dax")), ("times", ("mip", "blick")), ("less", ("wug",))))
            a, b = rng.randrange(2, 30), rng.randrange(2, 30)
            out.append((((*words, "fep"), a, b), {"plus": a + b, "less": a - b, "times": a * b}[name]))
        return out

    learner: Signed[Met] = Signed(propose, signs)
    learner.learn(shared(60, 8))
    assert sum(learner.says(met) == value for met, value in shared(100, 9)) >= 95
    assert learner.factor(("join", "plus"), "mip") > 0.5 and learner.factor(("join", "times"), "mip") > 0.5


Shown = tuple[str, int, int]


def readings(met: Shown) -> list[tuple[Way, str]]:
    """Two readings, each taking one of two numbers; under a reading the number's remainder may say any letter."""
    return [((("reads", name), ("says", (name, number % 3, letter))), letter)
            for name, number in (("left", met[1]), ("right", met[2])) for letter in "pqr"]


def pieces(part: Part) -> tuple[Hashable, ...]:
    return (("ties", *part[1][1:]),) if part[0] == "says" and isinstance(part[1], tuple) else ()


def kind(count: int, seed: int, name: str, side: int) -> list[tuple[Shown, str]]:
    rng, out = Random(seed), []
    for _ in range(count):
        met = (name, rng.randrange(30), rng.randrange(30))
        out.append((met, "pqr"[met[1 + side] % 3]))
    return out


def test_a_kind_of_case_is_a_sign_and_what_one_kind_taught_does_not_keep_another_from_being_learned() -> None:
    learner: Signed[Shown] = Signed(readings, lambda met: (met[0],), made=pieces)
    learner.learn(kind(40, 10, "one", 0))
    assert sum(learner.says(met) == value for met, value in kind(100, 11, "one", 0)) >= 95
    learner.learn(kind(12, 12, "two", 1))
    assert sum(learner.says(met) == value for met, value in kind(100, 13, "two", 1)) >= 95
    assert sum(learner.says(met) == value for met, value in kind(100, 14, "one", 0)) >= 95


def test_given_several_holds_the_learner_keeps_one_of_them_and_only_chooses_anew_as_cases_grow() -> None:
    learner: Signed[Met] = Signed(propose, signs, hold=(0.5, 4.0, 32.0))
    learner.learn(cases(40, 15))
    assert learner.hold in (0.5, 4.0, 32.0) and learner.chosen == 40
    assert sum(learner.says(met) == value for met, value in cases(100, 16)) >= 95
    learner.learn(cases(4, 17))
    assert learner.chosen == 40


def test_a_hold_far_too_large_for_the_cases_is_left_for_one_that_foretells_them_better() -> None:
    learner: Signed[Met] = Signed(propose, signs, hold=(1.0, 2000.0, 4000.0))
    learner.learn(cases(60, 19))
    assert learner.hold == 1.0


def test_the_first_chance_that_a_sign_holds_is_the_share_found_to_hold_unless_given() -> None:
    learner: Signed[Met] = Signed(propose, signs, hold=5.0, prior=None)
    learner.learn(cases(60, 18))
    assert 0.0 < learner.prior < 0.5
    given: Signed[Met] = Signed(propose, signs, hold=5.0)
    given.learn(cases(60, 18))
    assert given.prior == 0.5


def test_a_part_under_a_context_is_counted_whatever_the_belief_in_what_it_stands_under() -> None:
    def table(part: Part) -> Hashable | None:
        return part[1][:2] if part[0] == "says" and isinstance(part[1], tuple) else None

    learner: Signed[Shown] = Signed(readings, lambda met: (met[0],), made=pieces, under=table)
    taught = kind(30, 20, "one", 0)
    learner.learn(taught)
    for name in ("left", "right"):
        assert abs(sum(count for context, count in learner.context.items() if context[0] == name) - 30) < 1e-9
    assert sum(learner.says(met) == value for met, value in kind(100, 21, "one", 0)) >= 95


def test_an_expert_offered_for_every_answer_favours_none_and_gains_less_than_one_that_tells() -> None:
    def offered(met: tuple[int, int]) -> list[tuple[Way, int]]:
        """Six readings whose echo says nothing give either answer; one reading's echo agrees with one answer."""
        told, _ = met
        ways: list[tuple[Way, int]] = [((("echo", "says nothing"), ("reading", n)), answer) for n in range(6) for answer in (0, 1)]
        return [*ways, ((("echo", "agrees"), ("reading", "one")), told), ((("echo", "disagrees"), ("reading", "one")), 1 - told)]

    rng = Random(0)
    learner: Signed[tuple[int, int]] = Signed(offered, lambda met: ("asked",), hold=5.0, lead=lambda part: part[0] == "reading")
    cases = [((told, n), told) for n, told in enumerate(rng.randrange(2) for _ in range(30))]
    proposed = offered(cases[0][0])
    experts, places = learner.gathered(proposed)
    assert len(experts) == 7 and experts[0] == ((("reading", 0),), [((("echo", "says nothing"), 2),)] * 2)
    table = {part: 0.5 for way, _ in proposed for part in way}
    behind = learner.weighed(experts, places, table)
    assert behind[0] == behind[1] == 0.25 and sum(behind) == 3.5
    learner.learn(cases)
    assert learner.share(("reading", "one")) > 3 * learner.share(("reading", 0))
    assert learner.share(("echo", "agrees")) > 5 * learner.share(("echo", "disagrees"))
    assert learner.says((1, 99)) == 1 and learner.says((0, 98)) == 0


def test_a_way_offered_for_two_answers_gives_each_half_and_agreeing_experts_all_count() -> None:
    def offered(met: tuple[int, int]) -> list[tuple[Way, int | None]]:
        """Two readings give either answer, a third the first answer only, a fourth nothing; twenty more
        give the answer told."""
        told, _ = met
        ways: list[tuple[Way, int | None]] = [((("reading", n),), answer) for n in range(2) for answer in (0, 1)]
        ways += [((("reading", "more"),), 0), ((("reading", "cannot hold"),), None)]
        return [*ways, *(((("reading", ("for", n)),), told) for n in range(20))]

    learner: Signed[tuple[int, int]] = Signed(offered, lambda met: ("asked",), hold=5.0)
    proposed = offered((1, 0))
    experts, places = learner.gathered(proposed)
    assert places[:6] == [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), None] and len(experts) == 23
    behind = learner.weighed(experts, places, {part: 0.5 for way, _ in proposed for part in way})
    assert behind[:6] == [0.25, 0.25, 0.25, 0.25, 0.5, 0.0] and sum(behind[6:]) == 10.0
    assert learner.says((1, 0)) == 1 and learner.says((0, 1)) == 0
    learner.learn([((told, n), told) for n, told in enumerate([0, 1, 1, 0, 1, 0])])
    assert learner.share(("reading", ("for", 0))) > 1.5 * learner.share(("reading", 0))
    assert learner.says((1, 99)) == 1 and learner.says((0, 98)) == 0


def test_what_a_part_that_does_not_lead_foretold_is_free_of_its_own_belief_and_a_hold_keeps_its_side() -> None:
    def offered(met: tuple[int, int]) -> list[tuple[Way, int]]:
        """Four answers. Two readings each keep the right answer and one other, not the same one, and drop
        two; the mirror of the first keeps what it drops; four more keep every answer and four drop every
        answer."""
        told, n = met
        kept, also = {told, (told + 1 + n % 3) % 4}, {told, (told + 1 + (n + 1) % 3) % 4}
        ways: list[tuple[Way, int]] = []
        for answer in range(4):
            ways.append(((("reading", "tells"), ("echo", "keeps" if answer in kept else "drops")), answer))
            ways.append(((("reading", "also"), ("echo", "keeps" if answer in also else "drops")), answer))
            ways.append(((("reading", "mirror"), ("echo", "drops" if answer in kept else "keeps")), answer))
            ways.extend(((("reading", ("all", n)), ("echo", "keeps")), answer) for n in range(4))
            ways.extend(((("reading", ("none", n)), ("echo", "drops")), answer) for n in range(4))
        return ways

    def lead(part: Part) -> bool:
        return part[0] == "reading"

    def first(piece: Hashable) -> float:
        return 2 / 3 if piece == "keeps" else 1 / 3

    def made(part: Part) -> tuple[Hashable, ...]:
        return (part[1],) if part[0] == "echo" else ()

    rng = Random(1)
    cases = [((told, n), told) for n, told in enumerate(rng.randrange(4) for _ in range(40))]
    keeps, drops = ("echo", "keeps"), ("echo", "drops")
    learner: Signed[tuple[int, int]] = Signed(offered, lambda met: ("asked",), hold=5.0, lead=lead)
    proposed = offered((0, 0))
    experts, places = learner.gathered(proposed)
    none = [at for at, (way, _) in enumerate(proposed) if way[0] == ("reading", ("none", 0))]
    for own in (0.5, 1e-9):
        table = {part: 0.5 for way, _ in proposed for part in way} | {drops: own}
        sure = learner.sure(experts, [place for place in places if place is not None], table)
        assert all(sure[at][drops] == 0.125 for at in none), "a quarter of the reading's belief, whatever the belief in the part"
    for rounds in (8, 9):
        learner = Signed(offered, lambda met: ("asked",), made=made, first=first, hold=5.0, rounds=rounds, lead=lead)
        learner.learn(cases)
        held = learner.beliefs([keeps, drops], ["asked"])
        assert held[keeps] > 10 * held[drops], "the hold is on the same side after an even and an odd number of rounds"
        assert learner.says((2, 99)) == 2


def test_a_rival_right_in_most_cases_is_left_behind_only_as_the_rounds_go_on() -> None:
    """One part gives the answer in every case, a rival in nineteen of twenty. A round leaves the rival that
    share of what it had: eight rounds leave it a third of the slot, twelve a little less, and rounds gone on
    with while the answers held are foretold better for them a twentieth. Where no case can be shared two ways
    the first rounds are all."""
    def proposed(met: tuple[int, bool]) -> list[tuple[Way, str]]:
        return [((("reads", "right"),), "yes"), ((("reads", "rival"),), "yes" if met[1] else "no")]

    told = [((at, at % 20 != 0), "yes") for at in range(60)]
    left = []
    for most in (8, 12, 200):
        learner: Signed[tuple[int, bool]] = Signed(proposed, lambda met: (), hold=0.1, most=most)
        learner.learn(told)
        left.append(learner.share(("reads", "rival")))
    assert left[0] > 0.3 > left[1] > 0.2 and left[2] < 0.06
    alone: Signed[tuple[int, bool]] = Signed(proposed, lambda met: (), hold=0.1)
    alone.learn([((at, False), "yes") for at in range(10)])
    assert alone.settle() == alone.rounds
