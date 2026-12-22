"""The native record of askings, its worths and the power read from it agree with their Python reference (§76.13 to
§76.23)."""

import random
from collections.abc import Hashable
from types import ModuleType

import numpy as np
import pytest

from nca import native
from nca.asking import Askings, Sureness, Worth, readings, record, reference

KERNEL = native.load("stats")
pytestmark = pytest.mark.skipif(KERNEL is None, reason="Elisa statistics kernel is not built")
ASKINGS = ("again", "closely", "around")


def recorded(rng: random.Random, bands: int, places: int, back: bool) -> Askings:
    """Askings that lead from each place to the next, or back to any."""
    askings = Askings(bands)
    for _ in range(rng.choice([0, 3, 30, 200])):
        at = rng.randrange(places)
        askings.note(at, rng.random(), rng.choice(ASKINGS), rng.randrange(places) if back else at + 1, rng.random())
    for _ in range(rng.choice([0, 20])):
        askings.judged(rng.randrange(places), rng.random(), rng.random())
    return askings


@pytest.mark.parametrize("seed", range(40))
def test_records_and_worths_match_the_reference(seed: int, monkeypatch: pytest.MonkeyPatch) -> None:
    def told(kernel: ModuleType) -> tuple[list[object], list[float | None], list[np.ndarray]]:
        monkeypatch.setattr(record, "_KERNEL", kernel)
        rng = random.Random(seed)
        places = rng.randint(1, 6)
        askings = recorded(rng, rng.choice([1, 3, 10, 50]), places, back=seed % 2 == 0)
        worth = Worth(askings, {asking: rng.choice([0.0, 0.01, 0.1, 1.0]) for asking in ASKINGS},
                      price=rng.choice([None, {"again": 0.2}]), told=rng.choice([None, 0.0, 2.0]))
        askings.judged(0, 0.5, 0.25)  # an answer judged since then counts where answering is weighed
        exact: list[object] = [askings.noted]
        near: list[float | None] = []
        for _ in range(60):
            place: Hashable = rng.randrange(places + 2)
            chance, asking = rng.random(), rng.choice(ASKINGS)
            offer = worth.offer(place, chance, rng.sample(ASKINGS, rng.randint(0, 3)))
            exact += [askings.seen(place, chance, asking), askings.visits(place, chance), offer and offer[1]]
            near += [offer and offer[0], worth.of(place, chance, asking), worth.answer(place, chance), worth.had(place, chance)]
        return exact, near, [*askings.counts.values(), *askings.answers.values()]

    assert KERNEL is not None
    (exact, near, tables), (expected, close, kept) = told(KERNEL), told(reference)
    assert exact == expected and near == pytest.approx(close, abs=1e-14)
    assert len(tables) == len(kept) and all(np.array_equal(table, other) for table, other in zip(tables, kept))


@pytest.mark.parametrize("seed", range(20))
def test_the_power_of_drifting_chances_matches_the_reference(seed: int, monkeypatch: pytest.MonkeyPatch) -> None:
    rng = random.Random(seed)
    sure = Sureness(errors=rng.choice([0.0, 1.0, 2.0]))
    drift, stated = rng.choice([-0.1, 0.0, 0.1]), np.array([[0.0, 0.3], [0.9, 1.0]])
    for _ in range(rng.choice([0, 1, 2, 30, 300])):
        before = rng.random()
        sure.note(before, min(1.0, max(0.0, before + rng.gauss(drift, 0.1))))
    power, read = sure.power(), sure.reading()(stated)
    monkeypatch.setattr(readings, "_KERNEL", reference)
    assert power == pytest.approx(sure.power(), abs=1e-13) and read == pytest.approx(sure.reading()(stated), abs=1e-14)
    assert read.shape == stated.shape
