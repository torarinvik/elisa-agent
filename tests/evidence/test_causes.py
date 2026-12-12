"""Watching, doing and what would have been (THEORY §91)."""

from __future__ import annotations

from random import Random

import pytest

from nca.evidence.causes import Causal, Mechanism, Structures, structures

COIN = {0: 0.5, 1: 0.5}


def confounded(driven: bool) -> Causal:
    """A hidden coin ``u`` that ``x`` follows nine times in ten where ``driven``; ``y`` is ``u``, whatever ``x``."""
    return Causal({
        "u": Mechanism((), COIN, lambda parents, noise: noise),
        "x": Mechanism(("u",), {0: 0.9, 1: 0.1} if driven else COIN,
                       lambda parents, noise: parents[0] ^ noise if driven else noise),
        "y": Mechanism(("u", "x"), {0: 1.0}, lambda parents, noise: parents[0]),
    })


def sample(model: Causal, random: Random, settings: dict[str, int] | None = None) -> dict[object, object]:
    noises = {name: random.choices(list(mechanism.noise), weights=list(mechanism.noise.values()))[0]
              for name, mechanism in model.mechanisms.items()}
    return model.made(noises, settings)


def test_watching_misleads_where_a_common_cause_drives_both_and_not_otherwise() -> None:
    driven = confounded(True)
    assert driven.chances("y", given={"x": 1})[1] == pytest.approx(0.9)
    assert driven.chances("y", settings={"x": 1})[1] == pytest.approx(0.5)
    free = confounded(False)
    assert free.chances("y", given={"x": 1})[1] == pytest.approx(free.chances("y", settings={"x": 1})[1])


def test_doing_does_not_settle_what_would_have_been() -> None:
    def model(flips: bool) -> Causal:
        return Causal({"x": Mechanism((), COIN, lambda parents, noise: noise),
                       "u": Mechanism((), COIN, lambda parents, noise: noise),
                       "y": Mechanism(("x", "u"), {0: 1.0},
                                      lambda parents, noise: parents[0] ^ parents[1] if flips else parents[1])})

    first, second = model(True), model(False)
    for x in (0, 1):
        assert first.chances("y", settings={"x": x}) == pytest.approx(second.chances("y", settings={"x": x}))
    seen = {"x": 1, "y": 1}
    assert first.would_have("y", seen=seen, settings={"x": 0}) == {0: 1.0}
    assert second.would_have("y", seen=seen, settings={"x": 0}) == {1: 1.0}
    assert first.would_have("y", seen=seen, settings={"x": 1}) == {1: 1.0}


def test_structures_are_every_choice_of_parents_without_a_cycle() -> None:
    assert len(structures(["a", "b"], 1)) == 3
    assert len(structures(["a", "b", "c"], 2)) == 25
    with pytest.raises(ValueError, match="before"):
        Causal({"y": Mechanism(("x",), COIN, lambda parents, noise: noise)})


def test_watching_cannot_tell_which_way_a_cause_runs_and_doing_can() -> None:
    random = Random(0)
    truth = Causal({"x": Mechanism((), COIN, lambda parents, noise: noise),
                    "y": Mechanism(("x",), {0: 0.8, 1: 0.2}, lambda parents, noise: parents[0] ^ noise)})
    candidates = [{"x": (), "y": ("x",)}, {"x": ("y",), "y": ()}, {"x": (), "y": ()}]
    weighed = Structures({"x": (0, 1), "y": (0, 1)}, candidates)
    for _ in range(300):
        weighed.seen(sample(truth, random))
    forward, backward, apart = weighed.weights()
    assert forward == pytest.approx(backward, rel=1e-9) and apart < 1e-6
    assert weighed.telling({}) < 1e-4 < weighed.telling({"x": 0})
    for index in range(40):
        setting = {"x": index % 2}
        weighed.seen(sample(truth, random, setting), setting)
    assert weighed.weights()[0] > 0.99


def test_invalid_interventions_and_noises_do_not_silently_change_the_model() -> None:
    weights = dict(COIN)
    model = Causal({"x": Mechanism((), weights, lambda parents, noise: noise)})
    weights.clear()
    assert model.chances("x") == COIN
    with pytest.raises(ValueError):
        model.chances("x", settings={"unknown": 1})
    with pytest.raises(ValueError):
        Causal({"x": Mechanism((), {0: -1.0, 1: 2.0}, lambda parents, noise: noise)})


def test_structures_require_valid_graphs_domains_and_priors() -> None:
    domains = {"x": (0, 1), "y": (0, 1)}
    for invalid in ({"x": ()}, {"x": ("y",), "y": ("x",)}, {"x": (), "y": ("x", "x")}):
        with pytest.raises(ValueError):
            Structures(domains, [invalid])
    for prior in ([], [0], [1, 1], [-1], [float("inf")]):
        with pytest.raises(ValueError):
            Structures(domains, [{"x": (), "y": ()}], prior=prior)
    with pytest.raises(ValueError):
        Structures({"x": (0, 0)}, [{"x": ()}])
    with pytest.raises(ValueError):
        Structures(domains, structures(list(domains), 1), sample_size=0)


def test_invalid_rows_never_update_the_posterior() -> None:
    domains = {"x": (0, 1), "y": (0, 1)}
    model = Structures(domains, structures(list(domains), 1))
    initial = model.weights()
    for row, settings in [({"x": 0}, ()), ({"x": 0, "y": 2}, ()), ({"x": 0, "y": 1}, ("z",))]:
        with pytest.raises(ValueError):
            model.seen(row, settings)
    assert model.weights() == initial
    assert model.predictive(0, {"x": 0, "y": 0}) == pytest.approx(0.25)


def test_learning_survives_joint_likelihood_underflow() -> None:
    domains = {i: (0, 1) for i in range(1100)}
    model = Structures(domains, [dict.fromkeys(domains, ())])
    model.seen(dict.fromkeys(domains, 0))
    assert model.weights() == [1.0]


def test_rare_positive_evidence_remains_conditionable() -> None:
    model = Causal({v: Mechanism((), {0: 1.0, 1: 1e-200}, lambda parents, noise: noise)
                    for v in ("x", "y")})
    seen = {"x": 1, "y": 1}
    assert model.chances("x", given=seen) == {1: 1.0}
    assert model.would_have("y", seen=seen, settings={"x": 0}) == {1: 1.0}
