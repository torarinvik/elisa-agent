"""The native askings, worths, readings and decisions agree with those that were in Python (§76.13 to §76.23)."""
from __future__ import annotations

import math
import random
from collections.abc import Hashable, Mapping, Sequence
from typing import Any

import numpy as np
import pytest
from reference import asking as reference
from repeated import growth
from without_kernel import without_kernel

from nca import asking, native
from nca.abi import Request
from nca.asking import OVER, Askings, Learning, Promise, Standing, Sureness, Trust, Unsure, Worth
from nca.memory.working import WorkingMemory

pytestmark = pytest.mark.skipif(native.load("asking") is None, reason="needs the native asking kernel")
ASKINGS = ("again", "closely", "around")
REQUESTS = {asking: Request(f"{asking}.hypothetical", ()) for asking in (*ASKINGS, "namer")}


def recorded(module: Any, rng: random.Random, bands: int, places: int, back: bool) -> Any:
    """Askings that lead from each place to the next, or back to any."""
    askings = module.Askings(bands)
    for _ in range(rng.choice([0, 3, 30, 200])):
        at = rng.randrange(places)
        askings.note(at, rng.random(), rng.choice(ASKINGS), rng.randrange(places) if back else at + 1, rng.random())
    for _ in range(rng.choice([0, 20])):
        askings.judged(rng.randrange(places), rng.random(), rng.random())
    return askings


def tables(askings: Any) -> list[tuple[object, list[object]]]:
    return [(key, table.tolist()) for part in (askings.counts, askings.answers) for key, table in part.items()]


@pytest.mark.parametrize("seed", range(80))
def test_records_and_worths_match_the_reference(seed: int) -> None:
    def told(module: Any) -> tuple[list[object], list[float | None]]:
        rng = random.Random(seed)
        places = rng.randint(1, 6)
        askings = recorded(module, rng, rng.choice([1, 3, 10, 50]), places, back=seed % 2 == 0)
        worth = module.Worth(askings, {asking: rng.choice([0.0, 0.01, 0.1, 1.0]) for asking in ASKINGS},
                             read=rng.choice([None, np.square]), price=rng.choice([None, {"again": 0.2}]),
                             pull=rng.choice([0.5, 8.0]), told=rng.choice([None, 0.0, 2.0]))
        askings.judged(0, 0.5, 0.25)  # an answer judged since then counts where answering is weighed
        askings.note(0, 0.5, "later", 1, 0.5)  # an asking recorded since then has no worth
        exact: list[object] = [askings.noted, tables(askings)]
        near: list[float | None] = []
        for _ in range(60):
            place: Hashable = rng.randrange(places + 2)
            chance, one = rng.random(), rng.choice([*ASKINGS, "later", "never"])
            offer = worth.offer(place, chance, rng.sample([*ASKINGS, "later", "never"], rng.randint(0, 5)))
            exact += [askings.seen(place, chance, one), askings.visits(place, chance), offer and offer[1]]
            near += [offer and offer[0], worth.of(place, chance, one), worth.answer(place, chance), worth.had(place, chance)]
        return exact, near

    (exact, near), (expected, close) = told(asking), told(reference)
    assert exact == expected and near == pytest.approx(close, abs=1e-13)


@pytest.mark.parametrize("seed", range(20))
def test_the_power_of_drifting_chances_matches_the_reference(seed: int) -> None:
    rng = random.Random(seed)
    shrink, errors = rng.choice([0.0, 0.5, 1.0]), rng.choice([0.0, 1.0, 2.0])
    sure, old = Sureness(shrink, errors), reference.Sureness(shrink, errors)
    drift, stated = rng.choice([-0.1, 0.0, 0.1]), np.array([[0.0, 0.3], [0.9, 1.0]])
    for _ in range(rng.choice([1, 2, 30, 300])):
        before = rng.random()
        after = min(1.0, max(0.0, before + rng.gauss(drift, 0.1)))
        sure.note(before, after)
        old.note(before, after)
    assert sure.before == old.before and sure.after == old.after
    assert sure.power() == pytest.approx(old.power(), abs=1e-13) and sure.drift(1.3) == pytest.approx(old.drift(1.3), abs=1e-13)
    read = sure.reading()(stated)
    assert np.asarray(read) == pytest.approx(old.reading()(stated), abs=1e-14) and read.shape == stated.shape
    assert sure.reading()(0.9) == read[1, 0]


class World:
    """An inquiry that draws where it comes to and how sure it is of its answers."""

    def __init__(self, seed: int, places: int, sources: int) -> None:
        self.rng, self.places, self.sources, self.taken = random.Random(seed), places, sources, 0
        self._draw()

    def _draw(self) -> None:
        rng = self.rng
        answers = 3 if rng.random() < 0.8 else 2
        chances = [rng.random() for _ in range(answers)]
        opened = rng.sample(sorted(REQUESTS), rng.randint(0, 4))
        said = {f"source {source}": [rng.gauss(0.0, 1.0) for _ in range(3)] for source in range(self.sources) if rng.random() < 0.8}
        said["namer"] = [float(at == self.taken % 3) for at in range(3)]
        self.now = Standing([chance / sum(chances) for chance in chances] if not self.sources else [0.5, 0.25, 0.25],
                            rng.randrange(self.places), {name: REQUESTS[name] for name in opened}, said=said if self.sources else None)

    def standing(self) -> Standing:
        return self.now

    def take(self, asking: Hashable, answer: object) -> None:
        self.taken += 1
        self._draw()


def lived(module: Any, seed: int) -> tuple[list[object], list[float]]:
    """What inquiries of one asker decide, and what it has kept after them."""
    rng = random.Random(seed)
    charge: float | dict[str, float] = rng.choice([0.02, {**dict.fromkeys(ASKINGS, 0.05), "namer": 0.1}])
    limit = {"closely": 0.2, "namer": 0.1} if isinstance(charge, dict) and rng.random() < 0.6 else None
    askings = module.Askings(rng.choice([4, 20]))
    sure = rng.choice([None, module.Sureness(errors=1.0)])
    learning = module.Learning(askings, charge, rng.choice([0, 2, {"again": 3, "namer": 1}]), every=rng.choice([1, 7]), sure=sure,
                               limit=limit, step=0.1, told=rng.choice([None, 1.0]))
    trusting = seed % 2
    trust = module.Trust("namer", 0.9, start=0.2, every=rng.choice([1, 3]), coin=rng.choice([0.0, 1.0])) if trusting else None
    promise = rng.choice([None, module.Promise()])
    exact: list[object] = []
    near: list[float] = []
    for number in range(25):
        worth = learning if number % 5 else learning.worth
        unsure = module.Unsure(World(100 * seed + number, 4, 3 * trusting), worth, trust=trust, promise=promise)
        memory = WorkingMemory({})
        for _ in range(6):
            opinion = unsure.think(memory)
            near += opinion.chances
            exact.append(opinion.hypotheses)
            asked = opinion.hypotheses[-1]
            if not isinstance(asked, Request):
                unsure.judged(rng.random())
                break
            if rng.random() < 0.1:
                unsure.over(rng.random())
                break
            memory.scratch.note(asked.type_id, rng.choice([1, 1, 1, None]))
    exact += [askings.noted, tables(askings)]
    near += learning.price.values()
    if trust is not None:
        exact += [list(trust.named), sorted(trust.weights)]
        near += [trust.weights[source] for source in sorted(trust.weights)]
    if promise is not None:
        exact.append(promise.inquiries)
        near += [promise.over, promise.of(0.5)]
    if sure is not None:
        near += sure.before + sure.after
    return exact, near


@pytest.mark.parametrize("seed", range(120))
def test_askers_decide_as_the_reference(seed: int) -> None:
    (exact, near), (expected, close) = lived(asking, seed), lived(reference, seed)
    assert exact == expected and near == pytest.approx(close, abs=1e-9)


def test_a_record_is_made_again_from_what_it_gives() -> None:
    askings = recorded(asking, random.Random(3), 10, 5, True)
    again = Askings(10, askings.counts, askings.answers)
    assert tables(again) == tables(askings)
    assert Worth(again, 0.1).had(0, 0.4) == Worth(askings, 0.1).had(0, 0.4)
    with pytest.raises(ValueError, match="record of askings"):
        Askings(2, {("a", "b", "c"): np.full((2, 2), -1.0)})


def test_what_is_refused_is_not_recorded() -> None:
    askings = Askings(4)
    for wrong in (lambda: askings.note("a", 0.5, "again", "b", math.nan), lambda: askings.judged("a", 1.5, 0.5)):
        with pytest.raises(ValueError, match="between nought and one"):
            wrong()
    with pytest.raises(TypeError, match="unhashable"):
        askings.note([], 0.5, "again", "b", 0.5)  # type: ignore[arg-type]
    assert askings.noted == 0 and not askings.counts and not askings.answers


def test_an_error_of_the_inquiry_or_the_reading_is_raised() -> None:
    def broken(chance: np.ndarray) -> np.ndarray:
        raise LookupError("no reading")

    with pytest.raises(LookupError, match="no reading"):
        Worth(Askings(4), 0.1, read=broken)

    class Word(Sequence[float]):
        def __len__(self) -> int:
            return 2

        def __getitem__(self, place: Any) -> Any:
            raise LookupError("no word")

    with pytest.raises(LookupError, match="no word"):
        Trust("namer", 0.9).chances({"one": Word()})


def test_a_coin_names_its_share() -> None:
    trust = Trust("namer", 0.9, coin=0.25, seed=5)
    assert 0.2 < sum(trust.tossed() for _ in range(4000)) / 4000 < 0.3
    assert [Trust("namer", 0.9, coin=0.5, seed=1).tossed() for _ in range(3)] == [Trust("namer", 0.9, coin=0.5, seed=1).tossed()] * 3


def test_askers_need_the_kernel() -> None:
    with without_kernel("asking"):
        for made in (Askings, Sureness, Promise, lambda: Trust("namer", 0.9)):
            with pytest.raises(RuntimeError, match="nca.native"):
                made()


def test_long_askers_keep_no_more_than_their_record() -> None:
    share = growth("""
from nca.abi import Request
from nca.asking import Askings, Learning, Promise, Standing, Sureness, Trust, Unsure
from nca.memory.working import WorkingMemory
again = {"again": Request("again.hypothetical", ())}
class One:
    place = 0
    def standing(self):
        return Standing((), self.place, again if self.place < 2 else {}, said={"one": (0.1 * self.place, 0.4), "two": (0.3, 0.0)})
    def take(self, asking, answer):
        self.place += 1
learning = Learning(Askings(bands=20), 0.01, tries=10**9, every=5)
trust, promise = Trust("namer", 0.9), Promise()
def inquire():
    unsure, memory = Unsure(One(), learning, trust=trust, promise=promise), WorkingMemory({})
    for _ in range(3):
        opinion = unsure.think(memory)
        if len(opinion.chances) > 2:
            memory.scratch.note("again.hypothetical", 1)
    unsure.judged(1.0)
""", "inquire()", 200, 4000)
    assert share < 0.1


def said_of(rng: random.Random) -> Mapping[Hashable, Sequence[float]]:
    return {source: [rng.gauss(0.0, 1.0) for _ in range(3)] for source in rng.sample(["namer", "a", "b", 3], rng.randint(1, 4))}


@pytest.mark.parametrize("seed", range(20))
def test_trust_given_weights_and_names_matches_the_reference(seed: int) -> None:
    rng = random.Random(seed)
    settings: dict[str, Any] = dict(start=rng.uniform(-0.5, 0.5), pull=rng.choice([0.25, 4.0]), every=rng.choice([1, 4]))
    trusts: list[Any] = [Trust("namer", 0.9, **settings), reference.Trust("namer", 0.9, **settings)]
    for _ in range(40):
        said, named, given = said_of(rng), rng.randrange(3), {"a": rng.gauss(0.0, 1.0), "new": 1.0} if rng.random() < 0.1 else None
        for trust in trusts:
            trust.note(said, named)
            if given is not None:
                trust.weights = given
        new, old = (trust.fixed() for trust in trusts)
        assert dict(new.weights) == pytest.approx(dict(old.weights), abs=1e-9)
        assert trusts[0].chances(said) == pytest.approx(trusts[1].chances(said), abs=1e-9)


def test_the_end_of_an_inquiry_is_a_place_of_its_own() -> None:
    learning = Learning(Askings(4), 0.1, tries=1)
    unsure = Unsure(World(1, 2, 0), learning)
    unsure.over(0.5)  # nothing was asked
    assert learning.askings.noted == 0 and OVER not in learning.askings.answers
