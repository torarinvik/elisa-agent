from collections.abc import Hashable, Sequence
from itertools import combinations
from random import Random

import numpy as np
import pytest

from nca import native
from nca.learning.inquiry import Inquiry

Situation = tuple[int, ...]


def read(situation: Situation, probe: int) -> int:
    return situation[probe]


def _reference_costs(codes: np.ndarray, actions: np.ndarray, good: np.ndarray, largest: int, view: Sequence[int],
                     price: float) -> tuple[float, np.ndarray]:
    """The counting ``Inquiry._costs`` did in NumPy before it was native, kept as the reference."""
    values, probes, kinds = int(codes.max()) + 1, codes.shape[1], int(actions.max()) + 1
    least, offers = np.full(kinds, np.inf), np.full((probes, kinds), np.inf)
    for size in range(min(largest, len(view) + 1)):
        for subset in combinations(view, size):
            _, classes = np.unique(codes[:, subset], axis=0, return_inverse=True)
            classes = classes.reshape(-1) * kinds + actions
            span = (int(classes.max()) // kinds + 1) * kinds
            if not size:
                counts = [np.bincount(actions[verdict], minlength=kinds) for verdict in (good, ~good)]
                least = np.minimum(*counts) + price * (counts[0] + counts[1] > 0)
            keys = classes[:, None] + span * codes + np.arange(probes) * (span * values)
            counts = [np.bincount(keys[verdict].ravel(), minlength=probes * span * values)
                      .reshape(probes, values, span // kinds, kinds) for verdict in (good, ~good)]
            offers = np.minimum(offers, np.minimum(*counts).sum(axis=(1, 2))
                                + price * np.count_nonzero(counts[0] + counts[1], axis=(1, 2)))
    least = np.minimum(least, offers[list(view)].min(axis=0, initial=np.inf))
    return float(least.sum()), np.minimum(offers, least).sum(axis=1)


@pytest.mark.parametrize("seed", range(12))
def test_native_probe_costs_match_the_reference(seed: int) -> None:
    generator = np.random.default_rng(seed)
    rows, probes = int(generator.integers(1, 40)), int(generator.integers(1, 9))
    codes = generator.integers(0, int(generator.integers(1, 5)), size=(rows, probes))
    actions = generator.integers(0, int(generator.integers(1, 4)), size=rows)
    good = generator.random(rows) < 0.5
    view = [int(probe) for probe in generator.permutation(probes)[:int(generator.integers(0, min(probes, 4) + 1))]]
    largest, price = int(generator.integers(1, 4)), float(generator.choice([0.0, 0.5, 1.0]))
    inquiry = Inquiry(range(probes), read, largest=largest, price=price)
    inquiry.view = view
    least, offers = inquiry._costs(codes, actions, good, largest)
    expected_least, expected_offers = _reference_costs(codes, actions, good, largest, view, price)
    assert least == expected_least
    np.testing.assert_array_equal(offers, expected_offers)


@pytest.mark.parametrize("seed", range(8))
def test_single_probe_cost_matches_the_reference(seed: int) -> None:
    generator = np.random.default_rng(seed)
    codes = generator.integers(0, 4, size=(int(generator.integers(1, 30)), 6))
    good = generator.random(len(codes)) < 0.5
    inquiry = Inquiry(range(6), read, largest=2, price=float(generator.choice([0.0, 1.0])))
    expected = min(float(_reference_ranked(codes, good, inquiry.price).min()), min(good.sum(), (~good).sum()) + inquiry.price)
    assert inquiry._single(codes, good) == expected


def _imaged(inquiry: Inquiry, codes: np.ndarray, same: Sequence[int], pivot: int | None) -> np.ndarray:
    """Compare one group at a time against the grouped projection."""
    episodes = native.load("episodes")
    assert episodes is not None
    turns = np.asarray([inquiry.turns[0], *(inquiry.turns[index] for index in same)], dtype=np.int64)
    turned = np.empty(codes.shape, dtype=np.int64)
    episodes.ordered_images(codes.ravel(), codes.shape[1], turns.ravel(), np.asarray(inquiry.view, dtype=np.int64),
                            -1 if pivot is None else pivot, turned.ravel())
    return turned


def _reference_imaged(codes: np.ndarray, turns: np.ndarray, order: np.ndarray) -> np.ndarray:
    """The NumPy choice of each row's first image, kept as the reference."""
    seen = codes[:, order]
    first = np.ones(seen.shape[:2], dtype=bool)
    for column in range(seen.shape[2]):
        values = np.where(first, seen[:, :, column], np.iinfo(seen.dtype).max)
        first &= values == values.min(axis=1, keepdims=True)
    return np.take_along_axis(codes, turns[first.argmax(axis=1)], axis=1)


@pytest.mark.parametrize("seed", range(8))
def test_first_images_match_the_reference(seed: int) -> None:
    generator = np.random.default_rng(seed)
    probes = 5
    turns = [tuple(range(probes)), *(tuple(int(p) for p in generator.permutation(probes)) for _ in range(3))]
    inquiry = Inquiry(range(probes), read, largest=2, turns=turns)
    inquiry.view = [int(p) for p in generator.permutation(probes)[:int(generator.integers(0, 4))]]
    codes = generator.integers(0, 3, size=(int(generator.integers(1, 30)), probes))
    same, pivot = (1, 2, 3), (None if seed % 2 else int(generator.integers(0, probes)))
    chosen = np.array(turns)[[0, *same]]
    order = np.hstack((chosen[:, [] if pivot is None else chosen[:, pivot]], chosen[:, inquiry.view])).astype(int)
    np.testing.assert_array_equal(_imaged(inquiry, codes, same, pivot), _reference_imaged(codes, chosen, order))


def _reference_growth(learner: Inquiry) -> list[int]:
    """The view ``_grow`` reaches by its Python loop, pairs and coarsest choice included, from the learner's view."""
    view = list(learner.view)
    codes, actions, good = learner._shared()
    while True:
        current, offers = learner._costs(codes, actions, good, learner.largest, view)
        offers[view] = np.inf
        best = int(offers.argmin())
        if learner.coarsest and offers[best] < current:
            best = min(np.flatnonzero(offers <= offers[best] + 1e-9).tolist(), key=lambda index: len(np.unique(codes[:, index])))
        if learner.limit is not None and len(view) >= learner.limit:
            break
        if offers[best] < current:
            view.append(best)
            continue
        found, least = None, current
        for first in range(len(learner.probes)) if learner.pairs else ():
            if first not in view:
                widened = learner._costs(codes, actions, good, learner.largest, [*view, first])[1]
                widened[[*view, first]] = np.inf
                if widened.min() < least:
                    least, found = float(widened.min()), (first, int(widened.argmin()))
        if found is None:
            break
        view.extend(found)
    return view


@pytest.mark.parametrize("seed", range(12))
def test_native_view_growth_matches_the_python_loop(seed: int) -> None:
    drawn = Random(seed)
    probes, largest = drawn.randint(3, 9), drawn.randint(1, 3)
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=largest,
                      price=drawn.choice([0.0, 0.5, 1.0]), limit=drawn.choice([None, 1, 2]))
    target = drawn.sample(range(probes), 2)
    for _ in range(drawn.randint(5, 80)):
        situation = tuple(drawn.randrange(3) for _ in range(probes))
        learner.cases.append((situation, situation[0] % 2, situation[target[0]] == situation[target[1]]))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(learner.cases[-1][2])
    learner.view = drawn.sample(range(probes), drawn.randint(0, 1))
    held, expected = len(learner.view), _reference_growth(learner)
    assert learner._grow() == (len(expected) > held)
    assert learner.view == expected


@pytest.mark.parametrize("seed", range(40))
def test_native_growth_takes_pairs_and_the_coarsest_probe_as_the_python_loop(seed: int) -> None:
    """Probes that matter only together are taken up as a pair, and ties go to the probe reading fewest values."""
    drawn = Random(seed)
    probes = drawn.randint(3, 8)
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=drawn.choice([1, 1, 2, 3]),
                      price=drawn.choice([0.0, 0.5, 1.0]), limit=drawn.choice([None, None, 1, 3]),
                      pairs=drawn.random() < 0.8, coarsest=drawn.random() < 0.5)
    target = drawn.sample(range(probes), 2)
    for _ in range(drawn.randint(20, 70)):
        situation = tuple(drawn.randrange(drawn.choice([2, 4])) for _ in range(probes))
        learner.cases.append((situation, 0, (situation[target[0]] + situation[target[1]]) % 2 == 0))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(learner.cases[-1][2])
    learner.view = drawn.sample(range(probes), drawn.randint(0, 1))
    held, expected = len(learner.view), _reference_growth(learner)
    assert learner._grow() == (len(expected) > held)
    assert learner.view == expected


def _reference_shed(learner: Inquiry) -> list[int]:
    """The view ``_shed`` kept by its NumPy search: only the probes of each action's cheapest set of the view; among equals the smallest, then first."""
    codes, actions, good = learner._shared()
    kinds = int(actions.max()) + 1
    least, kept = np.full(kinds, np.inf), [()] * kinds
    for size in range(min(learner.largest, len(learner.view)) + 1):
        for subset in combinations(learner.view, size):
            _, classes = np.unique(codes[:, subset], axis=0, return_inverse=True)
            keys = classes.reshape(-1) * kinds + actions
            counts = [np.bincount(keys[verdict], minlength=(int(keys.max()) // kinds + 1) * kinds)
                      .reshape(-1, kinds) for verdict in (good, ~good)]
            costs = np.minimum(*counts).sum(axis=0) + learner.price * np.count_nonzero(counts[0] + counts[1], axis=0)
            for kind in np.flatnonzero(costs < least):
                least[kind], kept[kind] = costs[kind], subset
    used = {index for subset in kept for index in subset}
    return [index for index in learner.view if index in used]


@pytest.mark.parametrize("seed", range(30))
def test_native_shedding_keeps_what_the_numpy_search_keeps(seed: int) -> None:
    drawn = Random(seed)
    probes = drawn.randint(2, 7)
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=drawn.randint(0, 3),
                      price=drawn.choice([0.0, 0.5, 1.0, 3.0]))
    target = drawn.sample(range(probes), 2)
    for _ in range(drawn.randint(1, 60)):
        situation = tuple(drawn.randrange(3) for _ in range(probes))
        learner.cases.append((situation, drawn.randrange(3), situation[target[0]] == situation[target[1]]))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(learner.cases[-1][2])
    learner.view = drawn.sample(range(probes), drawn.randint(0, probes))
    expected = _reference_shed(learner)
    learner._shed()
    assert learner.view == expected


def _reference_align(learner: Inquiry) -> dict[Hashable, tuple[Hashable, int]]:
    """The frames ``_align`` chose by its NumPy search: let each action join an earlier one under the turn that explains the two most cheaply together."""
    raw, good = np.array(learner._codes), np.array(learner._good)
    labels = [action for _, action, _ in learner.cases]
    turns = np.array(learner.turns)
    frames: dict[Hashable, tuple[Hashable, int]] = {}
    groups: dict[Hashable, tuple[np.ndarray, np.ndarray, float]] = {}
    for action in dict.fromkeys(labels):
        rows = np.array([label == action for label in labels])
        mine, verdicts = raw[rows], good[rows]
        alone = learner._single(mine, verdicts)
        offers = [(apart + alone - learner._single(np.vstack((codes, mine[:, turns[place]])),
                                                np.concatenate((others, verdicts))),
                   (len(others) + len(verdicts)) ** 0.5 if learner.alike or learner.steady else 0.0, other, place)
                  for other, (codes, others, apart) in groups.items() for place in range(len(turns))]
        group, turn = action, 0
        if offers:
            best = max(offers, key=lambda offer: offer[0])
            held = learner.frames.get(action)
            kept = next((offer for offer in offers if offer[2:] == held and offer[0] >= best[0] - offer[1]), best)
            if kept[0] > -kept[1]:
                group, turn = kept[2:]
        frames[action] = group, turn
        if group == action:
            groups[action] = mine, verdicts, alone
        else:
            codes, others = np.vstack((groups[group][0], mine[:, turns[turn]])), np.concatenate((groups[group][1], verdicts))
            groups[group] = codes, others, learner._single(codes, others)
    return frames


@pytest.mark.parametrize("seed", range(30))
def test_native_alignment_joins_actions_as_the_numpy_search(seed: int) -> None:
    """Actions mirrored by a turn join one group under that turn, and a held join stays within its weight."""
    drawn = Random(seed)
    probes = drawn.choice([2, 4])
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=1,
                      turns=[tuple(reversed(range(probes)))], alike=drawn.random() < 0.5,
                      price=drawn.choice([0.0, 0.5, 1.0]))
    for _ in range(drawn.randint(1, 60)):
        situation = tuple(drawn.randrange(3) for _ in range(probes))
        action = drawn.randrange(4)
        read = situation[0] if action % 2 == 0 else situation[-1]
        learner.cases.append((situation, action, read == 1 if drawn.random() < 0.9 else read != 1))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(learner.cases[-1][2])
    actions = list(dict.fromkeys(action for _, action, _ in learner.cases))
    learner.frames = {action: (drawn.choice(actions), drawn.randrange(2)) for action in actions if drawn.random() < 0.5}
    expected = _reference_align(learner)
    learner._align()
    assert learner.frames == expected


def _reference_liken(learner: Inquiry) -> dict[Hashable, tuple[int, ...]]:
    """The likenesses ``_liken`` took by its NumPy search: for each shared action, take each turn for a likeness unless its judgements and their turned copies cost
    more together than twice apart by more than chance allows (54.10)."""
    codes, actions, good, groups = learner._plain()
    likenesses: dict[Hashable, tuple[int, ...]] = {}
    for kind, group in enumerate(groups):
        mine, verdicts = codes[actions == kind], good[actions == kind]
        most = 2 * learner._single(mine, verdicts) + len(verdicts) ** 0.5
        same = tuple(place for place in range(1, len(learner.turns))
                     if learner._single(np.vstack((mine, mine[:, learner.turns[place]])), np.tile(verdicts, 2)) < most)
        if same:
            likenesses[group] = same
    return likenesses


@pytest.mark.parametrize("seed", range(30))
def test_native_likenesses_are_those_of_the_numpy_search(seed: int) -> None:
    drawn = Random(seed)
    probes = drawn.choice([2, 4])
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=1,
                      turns=[tuple(reversed(range(probes))), tuple(range(1, probes)) + (0,)],
                      price=drawn.choice([0.0, 0.5, 1.0]))
    symmetric = drawn.random() < 0.5
    for _ in range(drawn.randint(1, 60)):
        situation = tuple(drawn.randrange(3) for _ in range(probes))
        verdict = (situation[0] == situation[-1]) if symmetric else situation[0] == 1
        learner.cases.append((situation, drawn.randrange(3), verdict if drawn.random() < 0.9 else not verdict))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(learner.cases[-1][2])
    expected = _reference_liken(learner)
    learner._liken()
    assert learner.same == expected


def _reference_pivot(learner: Inquiry) -> dict[Hashable, int]:
    """The pivots ``_pivot`` chose by its Python search: for each shared action with a likeness, tell the alike images apart by the probe that leaves its
    judgements cheapest to explain by one probe."""
    codes, actions, good, groups = learner._plain()
    pivots: dict[Hashable, int] = {}
    for kind, group in enumerate(groups):
        same = learner.same.get(group)
        if not same:
            continue
        mine, verdicts = codes[actions == kind], good[actions == kind]
        candidates = (range(len(learner.probes)) if learner.shortlist is None
                      else np.argsort(_reference_ranked(mine, verdicts, learner.price), kind="stable")[:learner.shortlist].tolist())
        best = learner.pivot.get(group)
        least = learner._single(_imaged(learner, mine, same, best), verdicts)
        for pivot in candidates:
            offer = learner._single(_imaged(learner, mine, same, pivot), verdicts)
            if offer < least:
                least, best = offer, pivot
        if best is not None:
            pivots[group] = best
    return pivots


@pytest.mark.parametrize("seed", range(30))
def test_native_pivots_are_those_of_the_python_search(seed: int) -> None:
    drawn = Random(seed)
    probes = drawn.choice([3, 4])
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=1,
                      turns=[tuple(reversed(range(probes))), tuple(range(1, probes)) + (0,)],
                      price=drawn.choice([0.0, 0.5, 1.0]), shortlist=drawn.choice([None, 2]))
    for _ in range(drawn.randint(2, 60)):
        situation = tuple(drawn.randrange(3) for _ in range(probes))
        verdict = situation[0] < situation[-1] if drawn.random() < 0.9 else situation[1] == 0
        learner.cases.append((situation, drawn.randrange(3), verdict))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(verdict)
    learner.view = drawn.sample(range(probes), drawn.randint(0, 2))
    groups = list(dict.fromkeys(action for _, action, _ in learner.cases))
    learner.same = {group: tuple(drawn.sample([1, 2], drawn.randint(1, 2))) for group in groups if drawn.random() < 0.8}
    learner.pivot = {group: drawn.randrange(probes) for group in learner.same if drawn.random() < 0.4}
    expected = _reference_pivot(learner)
    learner._pivot()
    assert learner.pivot == expected


def _reference_ranked(codes: np.ndarray, good: np.ndarray, price: float) -> np.ndarray:
    """The cost of explaining judgements by each probe alone, by NumPy counts."""
    values, probes = int(codes.max()) + 1, codes.shape[1]
    keys = codes + np.arange(probes) * values
    counts = [np.bincount(keys[verdict].ravel(), minlength=probes * values).reshape(probes, values)
              for verdict in (good, ~good)]
    return np.minimum(*counts).sum(axis=1) + price * np.count_nonzero(counts[0] + counts[1], axis=1)


def _reference_offers(learner: Inquiry, view: list[int]) -> tuple[float, np.ndarray]:
    """The cost ``view`` leaves and each probe's offer, a shortlist counted exactly as the earlier Python growth did."""
    codes, actions, good = learner._shared()
    if learner.shortlist is None or learner.largest <= 2 or codes.shape[1] <= learner.shortlist + len(view):
        return learner._costs(codes, actions, good, learner.largest, view)
    _, rough = learner._costs(codes, actions, good, 2, view)
    rough[view] = np.inf
    listed = np.array([*view, *np.argsort(rough, kind="stable")[:learner.shortlist]])
    least, exact = learner._costs(codes[:, listed], actions, good, learner.largest, range(len(view)))
    offers = np.full(codes.shape[1], np.inf)
    offers[listed] = exact
    return least, offers


def _reference_listed_growth(learner: Inquiry) -> list[int]:
    """The view the earlier Python growth loop reached with a shortlist, pairs and the coarsest choice."""
    view = list(learner.view)
    codes = learner._shared()[0]
    while True:
        current, offers = _reference_offers(learner, view)
        offers[view] = np.inf
        best = int(offers.argmin())
        if learner.coarsest and offers[best] < current:
            best = min(np.flatnonzero(offers <= offers[best] + 1e-9).tolist(), key=lambda index: len(np.unique(codes[:, index])))
        if learner.limit is not None and len(view) >= learner.limit:
            break
        if offers[best] < current:
            view.append(best)
            continue
        found, least = None, current
        for first in range(len(learner.probes)) if learner.pairs else ():
            if first not in view:
                widened = _reference_offers(learner, [*view, first])[1]
                widened[[*view, first]] = np.inf
                if widened.min() < least:
                    least, found = float(widened.min()), (first, int(widened.argmin()))
        if found is None:
            break
        view.extend(found)
    return view


@pytest.mark.parametrize("seed", range(30))
def test_native_growth_with_a_shortlist_is_the_python_loop(seed: int) -> None:
    """With a shortlist, only the probes cheapest by sets of two are counted exactly, as the Python loop did."""
    drawn = Random(seed)
    probes = drawn.randint(5, 9)
    learner = Inquiry(range(probes), lambda situation, probe: situation[probe], largest=3,
                      price=drawn.choice([0.0, 0.5, 1.0]), limit=drawn.choice([None, None, 3]),
                      shortlist=drawn.randint(1, 3), pairs=drawn.random() < 0.5, coarsest=drawn.random() < 0.5)
    target = drawn.sample(range(probes), 3)
    for _ in range(drawn.randint(20, 70)):
        situation = tuple(drawn.randrange(drawn.choice([2, 3])) for _ in range(probes))
        verdict = (situation[target[0]] + situation[target[1]] + situation[target[2]]) % 2 == 0
        learner.cases.append((situation, drawn.randrange(2), verdict))
        learner._codes.append([learner._names.setdefault(reading, len(learner._names)) for reading in situation])
        learner._good.append(verdict)
    learner.view = drawn.sample(range(probes), drawn.randint(0, 1))
    held, expected = len(learner.view), _reference_listed_growth(learner)
    assert learner._grow() == (len(expected) > held)
    assert learner.view == expected


@pytest.mark.parametrize("seed", range(20))
def test_native_pivot_candidates_are_the_cheapest_probes_alone(seed: int) -> None:
    generator = np.random.default_rng(seed)
    codes = generator.integers(0, 4, size=(int(generator.integers(1, 30)), 6))
    good = generator.random(len(codes)) < 0.5
    price, count = float(generator.choice([0.0, 0.5, 1.0])), int(generator.integers(1, 7))
    listed = np.zeros(count, dtype=np.int64)
    found = native.load("episodes").pivot_candidates(codes.astype(np.int64).ravel(), 6, good.astype(np.uint8), price, listed)
    expected = np.argsort(_reference_ranked(codes, good, price), kind="stable")[:count]
    assert listed[:found].tolist() == expected.tolist()


@pytest.mark.parametrize(("turns", "selected", "pivot"), [
    ([], [0], -1), ([0], [0], -1), ([-1, 0], [0], -1), ([0, 2], [0], -1),
    ([0, 1], [-1], -1), ([0, 1], [2], -1), ([0, 1], [], -2), ([0, 1], [], 2),
])
def test_invalid_image_order_leaves_destination_untouched(turns: list[int], selected: list[int], pivot: int) -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    codes = np.array([2, 1], dtype=np.int64)
    turned = np.full_like(codes, -1)
    with pytest.raises(episodes.EpisodeError):
        episodes.ordered_images(codes, 2, np.array(turns, dtype=np.int64), np.array(selected, dtype=np.int64),
                                pivot, turned)
    assert turned.tolist() == [-1, -1]


@pytest.mark.parametrize("seed", range(12))
def test_grouped_projection_matches_independent_images(seed: int) -> None:
    generator = np.random.default_rng(seed)
    inquiry = Inquiry(range(4), lambda row, probe: row[probe], largest=2, turns=[(1, 0, 3, 2), (3, 2, 1, 0)])
    inquiry.same = {"a": (1, 2), "b": (2,)}
    inquiry.pivot = {"a": 2}
    inquiry.view = [int(p) for p in generator.permutation(4)[:seed % 5]]
    groups = ["unchanged", "a", "b", "other"]
    actions = generator.integers(0, len(groups), size=40, dtype=np.int64)
    codes = generator.integers(0, 3, size=(40, 4), dtype=np.int64)
    expected = codes.copy()
    for kind, group in enumerate(groups):
        if group in inquiry.same:
            rows = actions == kind
            expected[rows] = _imaged(inquiry, codes[rows], inquiry.same[group], inquiry.pivot.get(group))
    full = inquiry._project(codes, actions, groups, full=True)
    np.testing.assert_array_equal(full, expected.ravel())
    projected = inquiry._project(codes, actions, groups)
    np.testing.assert_array_equal(projected, expected[:, inquiry.view].ravel())


@pytest.mark.parametrize("rows, selected", [(0, [1]), (3, []), (4, [2, 0, 2]), (5, [1])])
def test_plain_projection_preserves_selection_order(rows: int, selected: list[int]) -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    codes = np.arange(rows * 3, dtype=np.int64).reshape(rows, 3)
    output = np.empty(rows * len(selected), dtype=np.int64)
    episodes.project_readings(codes.ravel(), 3, np.array(selected, dtype=np.int64), output)
    np.testing.assert_array_equal(output, codes[:, selected].ravel())


@pytest.mark.parametrize("probes, selected, size", [(0, [0], 2), (3, [0], 2), (2, [0, -1], 4),
                                                   (2, [0, 2], 4), (2, [0], 3), (2, [0], 4)])
def test_plain_projection_checks_all_columns_before_writing(probes: int, selected: list[int], size: int) -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    output = np.full(size, -1, dtype=np.int64)
    with pytest.raises(episodes.EpisodeError):
        episodes.project_readings(np.arange(4), probes, np.array(selected), output)
    assert np.all(output == -1)


@pytest.mark.parametrize("bounds", [[0], [1, 2, 4], [0, -2, 4], [0, 3, 4], [0, 6, 4], [0, 2, 6]])
def test_projection_rejects_bad_group_boundaries_before_writing(bounds: list[int]) -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    output = np.full(2, -1, dtype=np.int64)
    with pytest.raises(episodes.EpisodeError):
        episodes.project_images(np.arange(4), 2, np.arange(2), np.array([0, 1, 1, 0]),
                                np.array(bounds), np.array([-1, 0]), np.array([0]), output)
    assert output.tolist() == [-1, -1]


@pytest.mark.parametrize("equivalent", [False, True])
def test_replay_owns_projected_rows_and_snapshots_shared_columns(equivalent: bool) -> None:
    from nca.learning.relevance import ReplayedRelevance

    inquiry = Inquiry(range(2), lambda row, probe: row[probe], largest=1, turns=[(1, 0)])
    inquiry.view = [0]
    if equivalent:
        inquiry.same = {"first": (1,)}
    codes = np.array([[1, 0], [1, 1]], dtype=np.int64)
    actions = np.array([0, 1], dtype=np.int64)
    good = np.array([True, False])
    groups = ["first", "second"]
    projected = inquiry._project(codes, actions, groups)
    learner = ReplayedRelevance(1, largest=1, values={0: 0, 1: 1})
    learner._append_columns(projected, actions, good, groups)
    assert learner._pending[0] is projected
    codes.fill(0)
    actions.fill(0)
    good.fill(False)
    learner.judge((0,), "third", True)
    assert learner.votes((0 if equivalent else 1,), "first") == (2, 0)
    assert learner.votes((1,), "second") == (0, 2)
    assert learner.votes((0,), "third") == (2, 0)


@pytest.mark.parametrize("full", [False, True])
def test_projection_validates_width_before_writing(full: bool) -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    output = np.full(2 if full else 4, -1, dtype=np.int64)
    with pytest.raises(episodes.EpisodeError):
        episodes.project_images(np.arange(4), 2, np.zeros(2, dtype=np.int64), np.array([0, 1]),
                                np.array([0, 2]), np.array([-1]), np.array([0]), output, full)
    assert np.all(output == -1)


@pytest.mark.parametrize("seed", range(8))
def test_action_cost_matches_grouped_majorities(seed: int) -> None:
    rng = Random(seed)
    learner = Inquiry(range(3), lambda row, probe: row[probe], largest=2, price=0.3, turns=[(2, 0, 1)])
    learner.frames = {"other": ("shared", 1)}
    learner.same = {"shared": (1,)}
    learner.pivot = {"shared": 1}
    learner.view = [2, 0]
    for _ in range(80):
        learner._recorded(tuple(rng.randrange(3) for _ in range(3)), rng.choice(["shared", "other", "third"]),
                          rng.choice([True, False]))
    codes, actions, good = learner._shared()
    groups = learner._plain()[3]
    for subset in ([], [0], [1, -1], [2, 1, 2], [True, False, True]):
        for action in ("shared", "other", "third", "missing"):
            classes: dict[tuple[int, ...], list[int]] = {}
            for row, kind, verdict in zip(codes[:, subset], actions, good, strict=True):
                if groups[kind] == action:
                    classes.setdefault(tuple(row), [0, 0])[int(verdict)] += 1
            expected = sum(min(pair) for pair in classes.values()) + learner.price * len(classes)
            assert learner.cost(subset, action) == expected


def test_action_cost_handles_colliding_sparse_codes_and_empty_rows() -> None:
    learner = Inquiry([0], lambda row, probe: row[probe], largest=1, coded=True)
    assert learner.cost([], "a") == 0.0
    for reading in (0, 2147483647, 2**63 - 1):
        learner._recorded((reading,), "a", reading == 0)
    assert learner.cost([0], "a") == 3.0
    assert learner.cost([], "a") == 2.0
    with pytest.raises(IndexError):
        learner.cost([1], "a")
    empty = Inquiry([], lambda row, probe: row[probe], largest=0)
    empty._recorded((), "a", True)
    assert empty.cost([], "a") == 1.0


def test_native_action_cost_rejects_invalid_verdict_and_member() -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    for verdict, member in [(2, 0), (0, -1), (0, 1)]:
        with pytest.raises(episodes.EpisodeError):
            episodes.probe_set_cost(np.array([0]), np.array([0]), np.array([verdict], dtype=np.uint8),
                                    1, np.array([member]), 0, 1.0)


@pytest.mark.parametrize("action", ["left", "right", "missing"])
def test_candidate_costs_preserve_order_and_scalar_indexing(action: str) -> None:
    learner = Inquiry(range(3), lambda row, probe: row[probe], largest=2, price=0.3, turns=[(2, 1, 0)])
    learner.view = [0, 2]
    learner.same = {"left": (1,)}
    learner.pivot = {"left": 0}
    for i in range(64):
        learner._recorded((i % 3, i % 5, i % 7), "left" if i % 2 else "right", i % 3 == 1)
    subsets: list[list[int]] = [[], [1], [2, 2, -1], [True, False, True], [0, 2], [], [1]]
    assert learner.costs([], action).shape == (0,)
    np.testing.assert_array_equal(learner.costs(subsets, action), [learner.cost(row, action) for row in subsets])
    with pytest.raises(IndexError):
        learner.costs([[0], [3]], action)


@pytest.mark.parametrize("ends", [[], [0, 1], [1, 1, 2], [0, -1, 2], [0, 3, 2], [0, 1, 3]])
def test_candidate_costs_validate_all_boundaries_before_writing(ends: list[int]) -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    result = np.full(2, -1.0)
    episodes_args = (np.arange(4), np.array([0, 0]), np.array([0, 1], dtype=np.uint8), 2, np.arange(2), 0, 1.0)
    with pytest.raises(episodes.EpisodeError):
        episodes.probe_set_costs(*episodes_args, np.asarray(ends, dtype=np.int64), result)
    assert result.tolist() == [-1.0, -1.0]


def test_candidate_layout_reuse_tracks_current_rows_and_judgements() -> None:
    learner = Inquiry(range(2), lambda row, probe: row[probe], largest=1, price=0.25)
    learner._recorded((0, 0), "a", True)
    candidates = [(0,), (1,)]
    assert learner.costs(candidates, "a").tolist() == [0.25, 0.25]
    layout = learner._candidates
    assert layout is not None and "_candidates" not in learner.__getstate__()
    learner._recorded((1, 0), "a", False)
    assert learner.costs(candidates, "a").tolist() == [0.5, 1.25]
    assert learner._candidates is layout
    candidates.reverse()
    assert learner.costs(candidates, "a").tolist() == [1.25, 0.5]
    mutable = [[0]]
    assert learner.costs(mutable, "a").tolist() == [0.5]
    mutable[0][0] = 1
    assert learner.costs(mutable, "a").tolist() == [1.25]
    assert learner.costs([(0, 1)], "a").tolist() == [0.5]
    assert learner.costs([(False, True)], "a").tolist() == [1.25]


def test_batched_image_costs_follow_current_frame_view_and_pivot() -> None:
    learner = Inquiry(range(3), lambda row, probe: row[probe], largest=2, price=0.3, turns=[(2, 0, 1), (1, 2, 0)])
    learner.frames = {"right": ("left", 1)}
    learner.same = {"left": (1, 2), "other": (2,)}
    rng = Random(712)
    for _ in range(80):
        learner._recorded(tuple(rng.randrange(3) for _ in range(3)), rng.choice(["left", "right", "other"]),
                          rng.choice([True, False]))
    candidates = [(), (0,), (1, 2), (0, 2, 1)]
    for view in ([], [2], [0, 1]):
        learner.view = view
        for pivots in ({}, {"left": 1}, {"other": 0, "left": 2}):
            learner.pivot = {name: value for name, value in pivots.items()}
            for group in ("left", "other", "right"):
                expected = [learner.cost(subset, group) for subset in candidates]
                np.testing.assert_array_equal(learner.costs(candidates, group), expected)


def test_invalid_image_cost_order_preserves_output() -> None:
    episodes = native.load("episodes")
    assert episodes is not None
    result = np.full(2, -1.0)
    with pytest.raises(episodes.EpisodeError):
        episodes.image_set_costs(np.arange(4), np.array([0, 1]), np.array([1, 0], dtype=np.uint8),
                                 2, np.array([0, 1]), 0, 1.0, np.array([0, 1, 2]), np.array([0, 1]),
                                 np.array([0, 2]), -1, result)
    assert result.tolist() == [-1.0, -1.0]


def test_shared_views_refresh_after_appends_and_changed_frames() -> None:
    learner = Inquiry(range(2), lambda row, probe: row[probe], largest=1, turns=[(1, 0)])
    learner._recorded((0, 1), "a", True)
    initial = learner._plain()
    assert learner._plain()[0] is initial[0]
    assert all(not column.flags.writeable for column in initial[:3])
    initial[3].clear()
    assert learner._plain()[3] == ["a"]
    learner._recorded((1, 0), "b", False)
    assert learner._plain()[0].tolist() == [[0, 1], [1, 0]]
    assert initial[0].tolist() == [[0, 1]]
    learner.frames = {"b": ("a", 1)}
    readings, actions, good, groups = learner._plain()
    assert readings.tolist() == [[0, 1], [0, 1]]
    assert actions.tolist() == [0, 0] and good.tolist() == [True, False] and groups == ["a"]


def test_projection_columns_follow_group_order_turns_and_pivots() -> None:
    learner = Inquiry(range(3), lambda row, probe: row[probe], largest=2, turns=[(2, 0, 1), (1, 2, 0)])
    learner.same = {"a": (1,), "b": (2,)}
    groups = ["a", "b"]
    original = learner._projection_columns(groups)
    assert "_projection" not in learner.__getstate__()
    learner.view = [2, 1]
    assert learner._projection_columns(groups) is original
    groups.reverse()
    turns, offsets, pivots = learner._projection_columns(groups)
    assert turns.tolist() == [0, 1, 2, 1, 2, 0, 0, 1, 2, 2, 0, 1]
    assert offsets.tolist() == [0, 6, 12]
    assert pivots.tolist() == [-1, -1]
    learner.pivot["b"] = 1
    assert learner._projection_columns(groups)[2].tolist() == [1, -1]
    del learner.same["a"]
    assert learner._projection_columns(groups)[1].tolist() == [0, 6, 6]
    learner.turns = (learner.turns[0], learner.turns[2], learner.turns[1])
    assert learner._projection_columns(groups)[0].tolist() == [0, 1, 2, 2, 0, 1]
