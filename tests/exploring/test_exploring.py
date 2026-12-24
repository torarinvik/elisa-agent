"""What to explore and what to practise (§87)."""
from collections.abc import Hashable, Mapping
from pathlib import Path
from random import Random
from types import SimpleNamespace

import pytest

from nca.abi import Contract, Manifest, Request
from nca.exploring import (
    Changed,
    Counts,
    Exploring,
    Hypotheses,
    Offer,
    Practice,
    Standing,
    Weighing,
    Windows,
    Wondering,
)
from nca.kernel import Kernel
from nca.memory import Store, WorkingMemory
from nca.thinking import Thresholds, think, through
from nca.workspace import Workspace


def test_worth_weighs_the_four_together() -> None:
    weighing = Weighing(opportunities=10.0, risk_limit=0.1)
    answer = Offer("answer", usefulness=3.0)
    dear = Offer("dear test", knowledge=1.0, cost=9.0)
    cheap = Offer("cheap test", knowledge=0.6, cost=1.0)
    risky = Offer("risky", usefulness=100.0, risk=0.2, harm=1.0)
    assert weighing.worth(cheap) == pytest.approx(5.0)
    assert weighing.choose([answer, dear, cheap, risky]) is cheap
    assert Weighing(opportunities=1.0).choose([answer, dear, cheap]) is answer
    assert weighing.choose([risky]) is None


def test_offers_are_checked() -> None:
    with pytest.raises(ValueError):
        Offer("x", knowledge=-1.0)
    with pytest.raises(ValueError):
        Offer("x", risk=1.5)


def test_what_exploring_gives_up_is_within_the_allowance() -> None:
    """Proposition 87.2, by trial."""
    random = Random(0)
    exploring = Exploring(Weighing(), {"noise": lambda name: random.random()}, rate=0.05, cap=1.0, trust=5.0)
    explored = 0
    for step in range(1, 2001):
        taken = exploring.choose([Offer(arm, usefulness=random.random()) for arm in range(6)])
        assert taken is not None and exploring.allowance >= 0.0
        explored += taken.gap > 0.0
        assert exploring.given_up <= 0.05 * step + 1e-9
    assert explored > 100


def test_exploring_never_ends_and_never_passes_the_risk_limit() -> None:
    """Proposition 87.3: with every gap under the cap, the action in doubt is taken again and again."""
    counts = Counts()
    exploring = Exploring(Weighing(risk_limit=0.1), {"stale": counts.stale}, rate=0.1, cap=1.0, trust=2.0)
    offers = [Offer("known", usefulness=1.0), Offer("doubted", usefulness=0.5),
              Offer("forbidden", usefulness=9.0, risk=0.5)]
    taken = []
    for _ in range(400):
        choice = exploring.choose(offers)
        assert choice is not None
        counts.note(choice.offer.name)
        taken.append(choice.offer.name)
    assert "forbidden" not in taken
    assert taken[300:].count("doubted") > 3 and taken.count("known") > 300


def test_trust_follows_what_explored_actions_paid() -> None:
    exploring = Exploring(Weighing(), {"right": lambda name: float(name == "hidden"),
                                       "wrong": lambda name: float(name == "dud")},
                          rate=0.5, cap=1.0, trust=0.5)
    pays = {"plain": 1.0, "hidden": 2.0, "dud": 0.0}
    for _ in range(300):
        taken = exploring.choose([Offer("plain", usefulness=1.0), Offer("hidden", usefulness=0.6),
                                  Offer("dud", usefulness=0.7)])
        assert taken is not None
        exploring.paid(taken, pays[taken.offer.name])
    assert exploring.trust["right"] > 1.0 > 0.5 > exploring.trust["wrong"] >= exploring.floor


def test_windows_measure_progress_without_sign() -> None:
    windows = Windows(width=2)
    for score in (0.1, 0.1, 0.5):
        windows.note("a", score)
    assert windows.of("a") is None
    windows.note("a", 0.5)
    assert windows.of("a") == pytest.approx(0.4)
    for score in (0.1, 0.1):
        windows.note("a", score)
    assert windows.of("a") == pytest.approx(0.4)


def test_practice_goes_where_scores_move_and_returns_to_the_rest() -> None:
    """A mastered thing and one out of reach are both set aside; each is still practised within K·m turns."""
    random = Random(1)
    skill = {"mastered": 1.0, "learnable": 0.0, "out of reach": 0.0}
    practice = Practice(Windows(width=4), back=5)
    turns: list[Hashable] = []
    for _ in range(600):
        item = practice.next(list(skill))
        if item == "learnable":
            skill[item] = min(1.0, skill[item] + 0.004)
        practice.note(item, skill[item] + random.uniform(-0.01, 0.01))
        turns.append(item)
    assert turns.count("learnable") > 300
    for start in range(len(turns) - 15):
        assert set(turns[start:start + 15]) == set(skill)


def test_practice_weighs_progress_by_cost() -> None:
    class Fixed:
        def note(self, item: Hashable, score: float) -> None: ...

        def of(self, item: Hashable) -> float | None:
            return {"fast": 0.3, "slow": 0.2}[str(item)]

    assert Practice(Fixed(), back=100).next(["slow", "fast"]) == "fast"
    assert Practice(Fixed(), back=100, costs={"fast": 3.0}).next(["slow", "fast"]) == "slow"


def _store(path: Path) -> Store:
    return Store(path / "memory.sqlite", capacity_bytes=1 << 20)


def test_hypotheses_stand_by_what_was_shown_and_are_kept(tmp_path: Path) -> None:
    store = _store(tmp_path)
    hypotheses = Hypotheses(store)
    rules = {"even": {n: n % 2 == 0 for n in range(8)}, "small": {n: n < 4 for n in range(8)},
             "all": dict.fromkeys(range(8), True)}
    for name, rule in rules.items():
        assert hypotheses.propose(name, rule)
    assert not hypotheses.propose("even", rules["even"])
    test = hypotheses.next_test(range(8))
    assert test is not None
    hypotheses.show(test, rules["even"][test])
    hypotheses.show(5, False)
    assert hypotheses.standing("all") is Standing.REFUTED and hypotheses.refuting("all") in (test, 5)
    assert hypotheses.standing("even") is Standing.OPEN
    store.close()

    store = _store(tmp_path)
    again = Hypotheses(store)
    assert again.shown == hypotheses.shown and again.proposed == rules
    assert again.standing("all") is Standing.REFUTED
    again.show(5, False)
    with pytest.raises(Changed):
        again.show(5, True)
    assert again.shown[5] is False
    with pytest.raises(ValueError):
        again.propose("even", rules["small"])
    store.close()


def test_refuted_stays_refuted_as_more_is_shown(tmp_path: Path) -> None:
    """Proposition 87.5, by trial."""
    random = Random(2)
    hypotheses = Hypotheses(_store(tmp_path))
    truth = {n: random.randrange(3) for n in range(30)}
    for index in range(40):
        hypotheses.propose(str(index), {n: truth[n] if random.random() < 0.9 else 3 for n in range(30)})
    before = set(hypotheses.proposed)
    for test in random.sample(range(30), 30):
        hypotheses.show(test, truth[test])
        now = set(hypotheses.open())
        assert now <= before
        before = now


def test_wondering_proposes_only_what_is_new_and_fits(tmp_path: Path) -> None:
    hypotheses = Hypotheses(_store(tmp_path))
    hypotheses.show(1, "a")

    def maker(shown: Mapping[Hashable, Hashable]) -> list[tuple[str, dict[Hashable, Hashable]]]:
        return [("fits", {1: "a", 2: "b"}), ("denied", {1: "b"}), ("partial", {2: "c"})]

    assert hypotheses.wonder(maker) == ["fits", "partial"]
    assert hypotheses.wonder(maker) == []
    assert hypotheses.next_test([1, 2]) == 2


def _wondering(tmp_path: Path, price: float, truth: dict[int, bool], weighing: Weighing = Weighing()) -> tuple[Wondering, WorkingMemory, Kernel]:
    hypotheses = Hypotheses(_store(tmp_path))
    for name, rule in {"even": {n: n % 2 == 0 for n in range(8)}, "small": {n: n < 4 for n in range(8)},
                       "all": dict.fromkeys(range(8), True), "none": dict.fromkeys(range(8), False)}.items():
        hypotheses.propose(name, rule)
    held = WorkingMemory({"wanted": 1})
    held.write("wanted", 6)
    kernel = Kernel([SimpleNamespace(manifest=Manifest("probe", "1", Contract(("test.hypothetical",), "shown.hypothetical")),
                                     invoke=lambda test: truth[test])])
    concept = Wondering(hypotheses, lambda memory: memory.back("wanted", 0), lambda memory: range(8),
                        lambda test: Request("shown.hypothetical", (("test.hypothetical", test),)), price=price, weighing=weighing)
    return concept, held, kernel


def test_a_concept_has_tests_made_until_the_answer_is_sure(tmp_path: Path) -> None:
    """§87.6: tests are asked of the kernel while one is worth more than answering, and kept as shown."""
    truth = {n: n % 2 == 0 for n in range(8)}
    concept, held, kernel = _wondering(tmp_path, 0.05, truth)
    thought = think([concept], held, Thresholds(prob=0.9), ask=through(kernel, Workspace(), budget=2), rounds=6)
    assert thought.out is True and thought.chance == 1.0
    assert 1 <= thought.asks <= 3 and len(concept.hypotheses.shown) == thought.asks
    assert all(truth[test] == outcome for test, outcome in concept.hypotheses.shown.items())
    again = think([concept], held, Thresholds(prob=0.9), ask=through(kernel, Workspace(), budget=2), rounds=6)
    assert again.out is True and again.asks == 0


def test_a_test_that_costs_more_than_it_tells_is_not_made(tmp_path: Path) -> None:
    concept, held, kernel = _wondering(tmp_path, 0.9, {n: n % 2 == 0 for n in range(8)})
    thought = think([concept], held, Thresholds(prob=0.9), ask=through(kernel, Workspace(), budget=2), rounds=6)
    assert thought.out is None and thought.asks == 0 and thought.chance == pytest.approx(0.5)
    assert concept.hypotheses.shown == {}


class Unwilling(Weighing):
    """Does not make the test 4, however much it would tell."""

    def worth(self, offer: Offer) -> float | None:
        return None if offer.name == 4 else super().worth(offer)


def test_the_worth_that_a_program_sees_in_a_test_decides(tmp_path: Path) -> None:
    truth, shown = {n: n % 2 == 0 for n in range(8)}, []
    for name, weighing in (("rule", Weighing()), ("own", Unwilling())):
        (tmp_path / name).mkdir()
        concept, held, kernel = _wondering(tmp_path / name, 0.05, truth, weighing)
        thought = think([concept], held, Thresholds(prob=0.9), ask=through(kernel, Workspace(), budget=2), rounds=6)
        assert thought.out is True and thought.chance == 1.0
        shown.append(set(concept.hypotheses.shown))
    # The first of the tests that tell the outcome of 6 for sure is 4, and the next is 6 itself.
    assert shown == [{4}, {6}]


def test_a_test_that_shows_another_outcome_is_reported_and_left(tmp_path: Path) -> None:
    truth = {n: n % 2 == 0 for n in range(8)}
    concept, held, kernel = _wondering(tmp_path, 0.05, truth)
    first = concept.think(held)
    assert first.hypotheses is not None and isinstance(first.hypotheses[-1], Request)
    test = dict(first.hypotheses[-1].inputs)["test.hypothetical"]
    concept.hypotheses.show(test, not truth[test])  # the thing was otherwise when this was kept
    held.scratch.note("shown.hypothetical", truth[test], life=1)
    concept.think(held)
    assert concept.changed == [test] and concept.hypotheses.shown[test] is (not truth[test])
