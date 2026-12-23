from collections.abc import Callable, Hashable, Mapping, Sequence
from itertools import product

import pytest

from nca.learning.exchange import ByParts, Kept, Part, Proposed, exchange, least_met, tell_apart

Met = tuple[str, str]
Cases = Sequence[tuple[Met, Hashable]]


class Table:
    """A rule that asks the fewest readings of a pair that tell its cases' answers apart."""

    def __init__(self, cases: Cases) -> None:
        self.asks: tuple[int, ...] = (0, 1)
        for asks in ((), (0,), (1,), (0, 1)):
            rows: dict[tuple[str, ...], Hashable] = {}
            if all(rows.setdefault(tuple(met[i] for i in asks), answer) == answer for met, answer in cases):
                self.asks, self.rows = asks, rows
                break
        self.usual = max((answer for _, answer in cases), key=[answer for _, answer in cases].count)

    def __call__(self, met: Met) -> Hashable:
        return self.rows.get(tuple(met[i] for i in self.asks), self.usual)


def fit(place: Hashable, cases: Cases) -> Table:
    return Table(cases)


def asked(rule: Callable[[Met], Hashable]) -> int:
    return len(rule.asks)  # type: ignore[attr-defined]


def apart(met: Met, answer: str) -> Mapping[Hashable, Hashable]:
    return dict(enumerate(answer))


def together(met: Met, parts: Mapping[Hashable, Hashable]) -> str:
    return "".join(str(parts[place]) for place in sorted(parts))  # type: ignore[type-var]


def world(met: Met) -> str:
    return {"p": "x", "q": "y", "r": "z"}[met[0]] + {"i": "1", "j": "2", "k": "3"}[met[1]]


def learner(mets: Sequence[Met]) -> ByParts[Met, str]:
    return ByParts(fit, asked, apart, together, [(met, world(met)) for met in mets])


EVERY = [(a, b) for a, b in product("pqr", "ijk")]


def test_parts_answer_joinings_never_met_where_a_whole_rule_cannot() -> None:
    met_once = [("p", "i"), ("q", "i"), ("r", "i"), ("p", "j"), ("p", "k")]
    one = learner(met_once)
    assert one.by_parts
    assert all(one.says(met) == world(met) for met in EVERY)
    whole = Table([(met, world(met)) for met in met_once])
    assert sum(whole(met) == world(met) for met in EVERY) < len(EVERY)


def test_a_taken_part_is_right_on_all_the_receiver_holds_and_a_wrong_one_is_refused() -> None:
    receiver = learner([("p", "i"), ("q", "i"), ("p", "j")])
    wrong: Part[Met] = Part(0, lambda met: "x", cases=9, asked=0)
    assert receiver.offer(wrong) == [(("q", "i"), "y")]
    assert 0 not in receiver.taken
    right: Part[Met] = Part(1, lambda met: {"i": "1", "j": "2", "k": "3"}[met[1]], cases=9, asked=1)
    plain: Part[Met] = Part(1, lambda met: "1" if met[1] == "i" else "2", cases=2, asked=1)
    assert receiver.offer(plain) == [] and 1 not in receiver.taken
    assert receiver.offer(right) == []
    assert receiver.taken[1] is right
    assert not right.failed(receiver.held(1))
    assert receiver.says(("q", "k")) == "y3"


def test_two_learners_that_each_met_one_side_answer_everything_after_an_exchange() -> None:
    one = learner([("p", "i"), ("q", "i"), ("r", "i")])
    other = learner([("p", "i"), ("p", "j"), ("p", "k")])
    assert sum(one.says(met) == world(met) for met in EVERY) == 3
    assert sum(other.says(met) == world(met) for met in EVERY) == 3
    parts, cases = exchange([one, other])
    assert all(one.says(met) == world(met) and other.says(met) == world(met) for met in EVERY)
    assert cases <= len(one.cases) + len(other.cases)
    assert parts >= 4


def test_a_refused_part_is_mended_by_the_cases_sent_back_and_none_is_sent_twice() -> None:
    def bent(met: Met) -> str:
        return ("w" if met == ("p", "k") else world(met)[0]) + world(met)[1]

    one = ByParts(fit, asked, apart, together, [(met, bent(met)) for met in EVERY if met != ("p", "k")])
    other = ByParts(fit, asked, apart, together, [(met, bent(met)) for met in [("p", "k"), ("q", "i")]])
    _, cases = exchange([one, other])
    assert cases >= 1
    sent = [case for cases in one.sent.values() for case in cases] + [c for cs in other.sent.values() for c in cs]
    assert len(sent) == len(set(sent)) == cases
    assert all(one.says(met) == bent(met) and other.says(met) == bent(met) for met in EVERY)
    assert exchange([one, other])[1] == 0


def test_the_input_that_tells_two_readings_apart_and_the_inputs_least_met() -> None:
    assert tell_apart(lambda met: met[0], lambda met: "p", EVERY) == ("q", "i")
    assert tell_apart(lambda met: met[0], lambda met: met[0], EVERY) is None
    rest = iter(range(10))
    assert tell_apart(lambda met: met, lambda met: min(met, 3), rest) == 4 and next(rest) == 5
    assert tell_apart(lambda met: float("nan"), lambda met: float("nan"), [7]) == 7 and tell_apart(str, repr, ()) is None
    for pool in ([0], map(lambda met: 1 // met, [0])):
        with pytest.raises(ZeroDivisionError):
            tell_apart(lambda met: 1 // met, lambda met: 1, pool)
    with pytest.raises(TypeError):
        tell_apart(str, str, 3)  # type: ignore[arg-type]
    chosen = least_met(EVERY, [("p", "i")], lambda met: [(0, met[0]), (1, met[1])], count=4)
    assert chosen == [("q", "j"), ("r", "k")]
    apart_ = least_met(EVERY, [("p", "i")], lambda met: [(0, met[0]), (1, met[1])], count=4, where=lambda reading: reading[0])
    assert apart_ == [("p", "j"), ("p", "k"), ("q", "i"), ("r", "i")]


def test_an_exchange_ends_where_no_rule_fits_the_cases_held() -> None:
    def stubborn(place: Hashable, cases: Cases) -> Callable[[Met], Hashable]:
        rule = Table(cases)
        return lambda met: "never right" if place == 0 else rule(met)

    one = ByParts(stubborn, lambda rule: 0, apart, together, [(met, world(met)) for met in EVERY[:4]])
    other = ByParts(stubborn, lambda rule: 0, apart, together, [(met, world(met)) for met in EVERY[4:]])
    _, cases = exchange([one, other])
    assert cases <= 2 * len(EVERY)


def test_a_taken_part_contradicted_by_a_later_case_is_amended_and_answers_elsewhere_as_before() -> None:
    receiver = learner([("p", "i")])
    taught: Part[Met] = Part(0, lambda met: {"p": "x", "q": "y", "r": "y"}[met[0]], cases=9, asked=1)
    assert receiver.offer(taught) == []
    receiver.learn([(("r", "i"), world(("r", "i")))])
    amended = receiver.taken[0]
    assert not amended.failed(receiver.held(0))
    assert amended.says(("r", "i")) == "z" and amended.says(("r", "j")) == "y" and amended.says(("q", "k")) == "y"


def test_a_peer_whose_parts_were_wrong_on_held_cases_is_believed_less_and_its_parts_count_for_less() -> None:
    receiver = learner([("p", "i"), ("q", "i"), ("p", "j")])
    lie: Part[Met] = Part(0, lambda met: "x", cases=9, asked=0)
    for _ in range(3):
        assert receiver.offer(lie, by="liar")
    assert receiver.believed("liar") == 1 / 5 and receiver.believed("stranger") == 1 / 2 and receiver.believed(None) == 1.0
    fair: Part[Met] = Part(1, lambda met: {"i": "1", "j": "2", "k": "3"}[met[1]], cases=9, asked=1)
    assert receiver.offer(fair, by="liar") == [] and 1 not in receiver.taken
    assert receiver.offer(fair, by=None) == [] and receiver.taken[1] is fair


def test_a_kept_rule_right_on_the_cases_of_a_place_is_used_there_without_fitting() -> None:
    fitted: list[Hashable] = []

    def counting(place: Hashable, cases: Cases) -> Table:
        fitted.append(place)
        return Table(cases)

    kept: Kept[Met] = Kept(lambda rule, place: rule, lambda rule: id(rule), asked)
    first = ByParts(counting, asked, apart, together, [(met, world(met)) for met in EVERY])
    for part in first.own().values():
        kept.keep(part.says)
    fitted.clear()
    second = ByParts(counting, asked, apart, together, [(("p", "i"), world(("p", "i")))], kept=kept)
    assert fitted == [None]
    assert all(second.says(met) == world(met) for met in EVERY)
    kept.keep(first.own()[0].says)
    assert kept.tried(0, [(("q", "j"), "y")]) is first.own()[0].says and kept.tried(0, [(("q", "j"), "none")]) is None


def test_with_one_part_leading_at_each_place_fewer_cases_are_sent_and_all_answer_alike() -> None:
    def team() -> list[ByParts[Met, str]]:
        return [learner([("p", "i"), ("q", "i"), ("r", "i")]), learner([("p", "i"), ("p", "j"), ("p", "k")]),
                learner([("q", "j")]), learner([("r", "k")])]

    each, led = team(), team()
    _, sent_each = exchange(each)
    _, sent_led = exchange(led, leading=True)
    assert sent_led < sent_each
    assert all(one.says(met) == world(met) for one in led for met in EVERY)


WAYS: dict[str, Callable[[tuple[int, int]], int]] = {
    "first": lambda met: met[0], "sum": lambda met: met[0] + met[1], "twice": lambda met: 2 * met[0],
    "sum and one": lambda met: met[0] + met[1] + 1}


def proposing() -> Proposed[tuple[int, int]]:
    """A learner whose ways are four made-up ones over a pair of numbers, the plainer believed more at first."""
    return Proposed(lambda place, met: [(name, way(met)) for name, way in WAYS.items()],
                    lambda way: 0.4 if way in ("first", "twice") else 0.1)


def test_the_ways_that_wrote_a_case_share_one_unit_of_credit() -> None:
    learner = proposing()
    learner.learn([("p", (2, 2), 4), ("p", (3, 5), 8), ("q", (4, 1), 4), ("q", (1, 1), 99)])
    assert learner.seen == {"p": 2, "q": 1, None: 3}
    for place in ("p", "q", None):
        assert abs(sum(share for (at, _), share in learner.credit.items() if at == place) - learner.seen[place]) < 1e-9


def test_which_of_the_ways_that_fit_is_meant_is_learned_from_cases() -> None:
    learner = proposing()
    assert learner.writes("p", (3, 5)) == 6
    learner.learn([("p", (2, 2), 4), ("p", (3, 3), 6), ("p", (1, 4), 5)])
    assert learner.writes("p", (3, 5)) == 8
    assert learner.believed("p", "sum") > learner.believed("p", "twice")
    assert learner.writes("somewhere new", (3, 5)) == 8


def test_a_table_is_taken_place_by_place_and_a_place_that_breaks_a_held_case_is_left_out() -> None:
    teacher, pupil = proposing(), proposing()
    teacher.learn([("p", (1, 4), 5), ("p", (2, 7), 9), ("q", (1, 4), 6), ("q", (2, 7), 10)])
    pupil.learn([("q", (3, 3), 6)])
    assert pupil.writes("q", (3, 3)) == 6 and pupil.writes("p", (3, 5)) != 8
    assert pupil.take(*teacher.table()) == ("q",)
    assert pupil.writes("q", (3, 3)) == 6 and pupil.writes("p", (3, 5)) == 8
    pupil.learn([("r", (5, 5), 5)])
    assert pupil.writes("p", (3, 5)) == 8
    assert proposing().take(*teacher.table()) == ()


def test_a_way_borne_out_more_often_is_believed_first_and_cases_override_it() -> None:
    def propose(place: object, met: int) -> list[tuple[str, int, int]]:
        return [("short", met, 1), ("long", met + 1, 3)]

    plain = Proposed(lambda place, met: [(way, value) for way, value, _ in propose(place, met)],
                     lambda way: 0.5 if way == "short" else 0.1)
    counted = Proposed(propose, lambda way: 0.5 if way == "short" else 0.1, chance=0.1)
    assert plain.writes("p", 4) == 4 and counted.writes("p", 4) == 5
    assert counted.believed("p", "long") == plain.believed("p", "long")
    counted.learn([("p", met, met) for met in range(6)])
    assert counted.writes("p", 9) == 9


def test_belief_is_drawn_through_wider_places_and_an_unseen_place_passes_it_on() -> None:
    def propose(place: object, met: int) -> list[tuple[str, int]]:
        return [("up", met + 1), ("down", met - 1)]

    def wider(place: tuple[str, ...]) -> list[tuple[str, ...]]:
        return [place[:1]] if len(place) > 1 else []

    chained = Proposed(propose, lambda way: 0.5, wider=wider)
    chained.learn([(("a", "x"), met, met + 1) for met in range(5)] + [(("b", "x"), met, met - 1) for met in range(5)])
    assert chained.writes(("a", "y"), 7) == 8 and chained.writes(("b", "y"), 7) == 6
    assert chained.believed(("a", "y"), "up") == chained.believed(("a",), "up")
    assert chained.believed(("a", "x"), "up") >= chained.believed(("a",), "up")
    flat = Proposed(propose, lambda way: 0.5)
    flat.learn([(("a", "x"), met, met + 1) for met in range(5)] + [(("b", "x"), met, met - 1) for met in range(5)])
    assert flat.believed(("a", "y"), "up") == flat.believed(("b", "y"), "up")


def test_rows_that_alone_write_a_held_case_wrong_are_left_out_whatever_the_receiver_believes() -> None:
    pupil = proposing()
    pupil.learn([("p", (1, 4), 5), ("p", (2, 7), 9), ("p", (3, 3), 6)])
    assert pupil.take({"p": 50.0}, {("p", "first"): 50.0}) == ("p",)
    assert pupil.writes("p", (2, 5)) == 7
    assert pupil.take({"r": 50.0}, {("r", "first"): 50.0}) == ()


def test_nothing_is_taken_of_a_table_that_fails_at_more_judged_places_than_it_stands_at() -> None:
    def pupil() -> Proposed[tuple[int, int]]:
        learner = proposing()
        learner.learn([(place, met, met[0] + met[1]) for place in ("p", "q", "r") for met in ((1, 4), (2, 7), (3, 3))])
        return learner

    mostly_wrong = ({"p": 50.0, "q": 50.0, "r": 50.0, "s": 50.0},
                    {("p", "first"): 50.0, ("q", "first"): 50.0, ("r", "sum"): 50.0, ("s", "first"): 50.0})
    assert set(pupil().take(*mostly_wrong)) == {"p", "q", "r", "s"}
    mostly_right = ({"p": 50.0, "q": 50.0, "r": 50.0, "s": 50.0},
                    {("p", "first"): 50.0, ("q", "sum"): 50.0, ("r", "sum"): 50.0, ("s", "sum"): 50.0})
    taker = pupil()
    assert taker.take(*mostly_right) == ("p",)
    assert taker.writes("s", (2, 5)) == 7


def test_one_case_failing_at_every_place_of_its_chain_is_no_record_against_a_table() -> None:
    def wider(place: tuple[str, ...]) -> list[tuple[str, ...]]:
        return [place[:1]] if len(place) > 1 else []

    pupil = Proposed(lambda place, met: [(name, way(met)) for name, way in WAYS.items()],
                     lambda way: 0.4 if way in ("first", "twice") else 0.1, wider=wider)
    pupil.learn([(("a", "x"), (3, 3), 6)])
    table = ({("a", "x"): 50.0, ("a",): 50.0, ("b",): 50.0},
             {(("a", "x"), "first"): 50.0, (("a",), "first"): 50.0, (("b",), "sum"): 50.0})
    assert set(pupil.take(*table)) == {("a", "x"), ("a",)}
    assert pupil.writes(("b",), (2, 5)) == 7


def test_a_place_has_one_vote_anywhere_however_many_cases_it_holds() -> None:
    def propose(place: Hashable, met: int) -> list[tuple[str, int]]:
        return [("one", met if place != "few" and place != "also few" else -1), ("other", met if place != "many" else -1)]

    cases = [("many", at, at) for at in range(30)] + [("few", 0, 0), ("also few", 0, 0)]
    by_cases: Proposed[int] = Proposed(propose, lambda way: 0.5)
    by_places: Proposed[int] = Proposed(propose, lambda way: 0.5, trust=3.0)
    by_cases.learn(cases)
    by_places.learn(cases)
    assert by_cases.believed("new", "one") > by_cases.believed("new", "other")
    assert by_places.believed("new", "other") > by_places.believed("new", "one")
    assert abs(sum(by_places.votes.values()) - 3) < 1e-9


def test_the_trust_in_what_was_met_elsewhere_is_fitted_to_how_alike_the_groups_are() -> None:
    def grouped(place: tuple[str, int]) -> tuple[str]:
        return (place[0],)

    def own(place: tuple[str, int], met: int) -> list[tuple[str, int]]:
        return [(name, met if name == place[0] else -1) for name in "abcd"]

    def shared(place: tuple[str, int], met: int) -> list[tuple[str, int]]:
        return [("same", met), ("stray", -1)]

    cases = [((group, at), at, at) for group in "abcd" for at in range(3)]
    apart: Proposed[int] = Proposed(own, lambda way: 0.25, wider=grouped, trust=(3.0, 0.1, 100.0))
    alike: Proposed[int] = Proposed(shared, lambda way: 0.5, wider=grouped, trust=(3.0, 0.1, 100.0))
    apart.learn(cases)
    alike.learn(cases)
    assert apart.trust == 100.0
    assert alike.trust == 0.1


def test_a_way_never_met_is_believed_at_first_by_the_credit_of_its_parts() -> None:
    def parts(way: str) -> list[tuple[str, str]]:
        return [("letter", letter) for letter in way]

    def propose(place: Hashable, met: int) -> list[tuple[str, int]]:
        return [("ab", met), ("cd", -1), ("ae", -2), ("cf", -3)]

    learner: Proposed[int] = Proposed(propose, lambda part: 0.25, parts=parts, trust=3.0)
    assert learner.guess("ae") == learner.guess("cf") == 0.25 ** 2
    learner.learn([(place, 0, 0) for place in range(4)])
    assert learner.guess("ab") > 0.25 ** 2 > learner.guess("ae") > learner.guess("cf")
    assert learner.believed("new", "ae") > learner.believed("new", "cf")
