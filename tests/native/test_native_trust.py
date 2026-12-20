"""Trust is fitted natively, through Elisa Learn's Cholesky solve, as the Newton fit it replaced (§76.17)."""

import math
import random
from array import array
from collections.abc import Hashable

import numpy as np
import pytest

from nca import native
from nca.asking import Trust

pytestmark = pytest.mark.skipif(native.load("episodes") is None, reason="needs the native episodes kernel")


def newton_reference(said: list[dict[Hashable, tuple[float, ...]]], named: list[int], start: float, pull: float,
                     weights: dict[Hashable, float]) -> dict[Hashable, float]:
    """The dense NumPy fit that ran before the native one, kept as an independent reference."""
    sources = sorted({source for words in said for source in words}, key=repr)
    answers = len(next(word for words in said for word in words.values()))
    words = np.zeros((len(said), len(sources), answers))
    for i, spoken in enumerate(said):
        for s, source in enumerate(sources):
            if source in spoken:
                words[i, s] = spoken[source]
    picked, fitted = np.array(named), np.array([weights.get(source, start) for source in sources])
    for _ in range(Trust.STEPS):
        score = np.einsum("s,isk->ik", fitted, words)
        chance = np.exp(score - score.max(1, keepdims=True))
        chance /= chance.sum(1, keepdims=True)
        mean = np.einsum("ik,isk->is", chance, words)
        slope = (words[np.arange(len(picked)), :, picked] - mean).sum(0) - pull * (fitted - start)
        spread = np.einsum("ik,isk,itk->st", chance, words, words) - mean.T @ mean
        step = np.linalg.solve(spread + pull * np.eye(len(sources)), slope)
        fitted = fitted + step
        if np.abs(step).max() < Trust.TOLERANCE:
            break
    return dict(zip(sources, (float(weight) for weight in fitted)))


def spoken(rng: random.Random, sources: int, answers: int) -> dict[Hashable, tuple[float, ...]]:
    """What some of the sources say at one standing; the namer always speaks, the others now and then."""
    said: dict[Hashable, tuple[float, ...]] = {"namer": tuple(float(answer == 0) for answer in range(answers))}
    for source in range(sources):
        if rng.random() < 0.7:
            said[f"source-{source}"] = tuple(rng.gauss(0.0, 1.0) for _ in range(answers))
    return said


@pytest.mark.parametrize("seed", range(6))
def test_native_fit_matches_the_newton_reference(seed: int) -> None:
    rng = random.Random(seed)
    sources, answers, every = rng.randint(1, 7), rng.randint(2, 5), rng.choice([1, 7, 40])
    trust = Trust("namer", 0.9, start=rng.uniform(-0.5, 0.5), pull=rng.choice([0.25, 1.0, 4.0]), every=every)
    kept: list[dict[Hashable, tuple[float, ...]]] = []
    named: list[int] = []
    reference: dict[Hashable, float] = {}
    for _ in range(120):
        said = spoken(rng, sources, answers)
        right = rng.randrange(answers)
        trust.note(said, right)
        kept.append({source: word for source, word in said.items() if source != "namer"})
        named.append(right)
        if len(named) % every == 0 and any(kept):
            reference = newton_reference(kept, named, trust.start, trust.pull, reference)
    assert trust.weights.keys() == reference.keys()
    for source, weight in reference.items():
        assert trust.weights[source] == pytest.approx(weight, rel=1e-9, abs=1e-9)


def test_names_with_no_other_source_fit_nothing() -> None:
    trust = Trust("namer", 0.9)
    trust.note({"namer": (1.0, 0.0)}, 0)
    assert trust.weights == {}
    trust.note({"namer": (1.0, 0.0), "other": (0.5, -0.5)}, 1)
    assert set(trust.weights) == {"other"}


def test_names_must_agree_on_the_answers() -> None:
    trust = Trust("namer", 0.9, every=10)
    trust.note({"one": (1.0, 0.0, 0.0)}, 2)
    with pytest.raises(ValueError, match="same answers"):
        trust.note({"one": (1.0, 0.0)}, 0)
    with pytest.raises(ValueError, match="same answers"):
        trust.note({"one": (1.0, 0.0, 0.0)}, 3)
    with pytest.raises(ValueError, match="same answers"):
        trust.note({"one": (1.0, 0.0, 0.0)}, -1)


def test_the_kernel_refuses_malformed_names() -> None:
    episodes = native.load("episodes")
    pulled = dict(start=0.0, pull=1.0, steps=25, tolerance=1e-6)

    def fit(columns: list[int], ends: list[int], named: list[int], *, pull: dict[str, float] = pulled,
            sources: int = 2, answers: int = 2) -> int:
        names = dict(columns=array("q", columns), words=array("d", [0.5] * (answers * len(columns))),
                     ends=array("q", ends), named=array("q", named))
        return episodes.fit_trust(names, answers, pull, array("d", [0.0] * sources), array("d", [0.0] * sources),
                                  array("d", [0.0] * sources ** 2), array("d", [0.0] * sources),
                                  array("d", [0.0] * answers), array("d", [0.0] * sources))

    assert fit([0, 1, 0], [2, 3], [1, 0]) >= 1
    for columns, ends, named in (([0, 2], [2], [0]), ([0, 1], [1], [0]), ([0, 1], [2], [2]), ([0, 1, 0, 1], [3, 1], [0, 1]),
                                 ([0, 1, 0], [3], [0])):
        with pytest.raises(episodes.EpisodeError) as failure:
            fit(columns, ends, named)
        assert failure.value.code == 2
    # The pull overflows the first step's move to infinity, so the second step finds no factor; the
    # weights the fit began from are put back.
    weights = array("d", [1e308, 1e308])
    with pytest.raises(episodes.EpisodeError) as failure:
        episodes.fit_trust(dict(columns=array("q", [0, 1, 0]), words=array("d", [0.5, -0.5, 0.0, 0.0, 0.25, 0.25]),
                                ends=array("q", [2, 3]), named=array("q", [1, 0])), 2, dict(pulled, start=-1e308),
                           weights, *(array("d", [0.0] * size) for size in (2, 4, 2, 2, 2)))
    assert failure.value.code == 2 and list(weights) == [1e308, 1e308]
    for pull in (dict(pulled, pull=0.0), dict(pulled, steps=-1), dict(pulled, start=float("nan"))):
        with pytest.raises(episodes.EpisodeError) as failure:
            fit([0, 1], [2], [0], pull=pull)
        assert failure.value.code == 1


@pytest.mark.parametrize("word", [2.0, -2.0, math.nan])
def test_invalid_answer_scores_restore_weights(word: float) -> None:
    episodes = native.load("episodes")
    names = dict(columns=array("q", [0]), words=array("d", [word, word]),
                 ends=array("q", [1]), named=array("q", [0]))
    weights = array("d", [1e308])
    pull = dict(start=1e308, pull=1.0, steps=1, tolerance=1e-6)
    with pytest.raises(episodes.EpisodeError) as failure:
        episodes.fit_trust(names, 2, pull, weights, *(array("d", [0.0] * size) for size in (1, 1, 1, 2, 1)))
    assert failure.value.code == 2
    assert list(weights) == [1e308]


def test_a_failed_fit_leaves_the_weights_as_they_were() -> None:
    trust = Trust("namer", 0.9, every=100)
    for named in (0, 1, 0, 1):
        trust.note({"namer": (1.0, 0.0), "one": (0.5, -0.5), "two": (0.2, 0.1)}, named)
    trust.fit()
    fitted = dict(trust.weights)
    # A word too large to weigh makes a later Newton step find no factor.
    trust.note({"namer": (1.0, 0.0), "one": (1e308, -1e308), "two": (0.2, 0.1)}, 0)
    with pytest.raises(native.load("episodes").EpisodeError):
        trust.fit()
    assert trust.weights == fitted
    trust.weights = {"one": 0.25}
    assert trust.weights == {"one": 0.25} and trust.chances({"one": (1.0, 0.0)}) == pytest.approx(
        [math.exp(0.25) / (math.exp(0.25) + 1.0), 1.0 / (math.exp(0.25) + 1.0)])
    with pytest.raises(TypeError):
        trust.weights["one"] = 1.0  # type: ignore[index]


@pytest.mark.skipif(native.load("decoding") is None, reason="needs the native decoding kernel")
def test_trust_normalizes_each_answer_through_learn(monkeypatch: pytest.MonkeyPatch) -> None:
    decoder = native.load("decoding")
    assert decoder is not None
    normalize = decoder.calibrated_group_rows_into
    widths: list[int] = []

    def checked(scores: np.ndarray, groups: np.ndarray, output: np.ndarray, entries: int,
                temperature: float, logarithmic: bool) -> int:
        widths.append(entries)
        np.testing.assert_array_equal(groups, np.arange(entries))
        return int(normalize(scores, groups, output, entries, temperature, logarithmic))

    monkeypatch.setattr(decoder, "calibrated_group_rows_into", checked)
    trust = Trust("namer", 0.9, start=1.0)
    assert trust.chances({"a": [42.0]}) == [1.0]
    assert trust.chances({"a": [1000.0, 1000.0, -math.inf]}) == [0.5, 0.5, 0.0]
    assert trust.chances({"namer": [0.0, 1.0], "a": [math.log(3.0), 0.0]}) == pytest.approx([0.25, 0.75])
    for value in (math.nan, math.inf, -math.inf):
        assert all(math.isnan(p) for p in trust.chances({"a": [value, value]}))
    assert widths == [1, 3, 2, 2, 2, 2]
