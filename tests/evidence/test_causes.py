"""Watching, doing and what would have been (THEORY §91)."""

from __future__ import annotations

import pickle
from array import array
from random import Random
from typing import Any

import pytest
from reference.evidence.structures import WeighedStructures
from reference.evidence.structures import structures as reference_structures

from nca import native
from nca.evidence import causes
from nca.evidence.causes import Causal, CausalQuery, Mechanism, StructureBatch, Structures, structures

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


@pytest.mark.parametrize(("nodes", "cap"), [(0, 0), (4, 0), (4, 1), (4, 2), (4, 9), (5, 2)])
def test_native_graph_search_preserves_reference_order(nodes: int, cap: int) -> None:
    if native.load("causal") is None:
        pytest.skip("requires the native causal extension")
    variables = tuple(("node", n) for n in reversed(range(nodes)))
    generated = structures(variables, cap)
    assert structures(variables, cap, max_graphs=len(generated)) == generated
    if len(generated) > 1:
        with pytest.raises(ValueError, match="resource budget"):
            structures(variables, cap, max_graphs=len(generated) - 1)
    assert reference_structures(variables, cap) == generated


def test_graphs_install_directly_into_native_learner() -> None:
    if native.load("causal") is None:
        pytest.skip("requires the native causal extension")
    domains = {"a": (0, 1), "b": (0, 1, 2), "c": (0, 1)}
    learner = StructureBatch.generate(domains, 2, max_graphs=25)
    assert learner.candidate_count == 25
    reference = WeighedStructures(domains, structures(tuple(domains), 2))
    assert learner.weights() == pytest.approx(reference.weights())
    rows = [
        ({"a": 1, "b": 2, "c": 0}, ("a",)),
        ({"a": 0, "b": 1, "c": 1}, ("b", "c")),
        ({"a": 1, "b": 2, "c": 0}, ()),
    ] * 20
    for row, fixed in rows:
        reference.seen(row, fixed)
    assert learner.learn(rows) == pytest.approx(reference.weights(), abs=1e-13)
    settings = [{}, {"b": 2}, {"a": 1, "c": 0}]
    assert learner.information(settings) == pytest.approx([reference.telling(s) for s in settings], abs=1e-13)
    before = learner.weights()
    with pytest.raises(ValueError):
        learner.apply_encoded(array("q", [1, 2, 0, 0, 3, 1]))
    assert learner.weights() == before
    learner.apply_encoded(array("q", [-2, 2, 0]))
    reference.seen({"a": 1, "b": 2, "c": 0}, ("a",))
    assert learner.weights() == pytest.approx(reference.weights(), abs=1e-13)
    for budget in ({"max_graphs": 24}, {"max_cells": 1}):
        with pytest.raises(ValueError, match="resource budget"):
            StructureBatch.generate(domains, 2, **budget)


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


def test_installed_batch_conditions_and_intervenes_using_the_same_noise() -> None:
    if native.load("causal") is None:
        pytest.skip("requires the native causal extension")
    model = Causal({"x": Mechanism((), COIN, lambda _, noise: noise),
                    "u": Mechanism((), COIN, lambda _, noise: noise),
                    "y": Mechanism(("x", "u"), {0: 1.0}, lambda parents, _: parents[0] ^ parents[1])})
    batch = model.prepare(dict.fromkeys(model.mechanisms, (0, 1)))
    intervention = {"x": 0}
    results = batch.evaluate([
        CausalQuery("y", evidence={"x": 1, "y": 1}, hypothetical=intervention),
        CausalQuery("y", observed=intervention, hypothetical=intervention),
        CausalQuery("x", evidence={"y": 1}),
    ])
    assert results == [{0: 1.0}, COIN, COIN]
    assert batch.evaluate([]) == []
    with pytest.raises(ValueError, match="evidence has no chance"):
        batch.evaluate([CausalQuery("x", evidence={"x": 1}, observed=intervention)])
    with pytest.raises(ValueError, match="noise case budget"):
        model.prepare(dict.fromkeys(model.mechanisms, (0, 1)), max_cases=3).evaluate([CausalQuery("y")])


def test_encoded_queries_write_the_same_distributions_into_a_buffer() -> None:
    if native.load("causal") is None:
        pytest.skip("requires the native causal extension")
    model = Causal({"x": Mechanism((), COIN, lambda _, noise: noise),
                    "u": Mechanism((), {0: .7, 1: .3}, lambda _, noise: noise),
                    "y": Mechanism(("x", "u"), {0: 1.0}, lambda parents, _: parents[0] ^ parents[1])})
    batch = model.prepare(dict.fromkeys(model.mechanisms, (0, 1)))
    queries = [CausalQuery("y", evidence={"x": 1, "y": 1}, hypothetical={"x": 0}),
               CausalQuery("y", observed={"u": 1}), CausalQuery("x", evidence={"y": 1})]
    requests = batch.encode(queries)
    masses = array("d", [0.]) * batch.masses(requests)
    batch.evaluate_encoded(requests, masses)
    expected = [mass for result in batch.evaluate(queries) for mass in (result.get(0, -1.), result.get(1, -1.))]
    assert list(masses) == expected
    with pytest.raises(ValueError, match="invalid causal model or query"):
        batch.evaluate_encoded(requests, array("d", [0.]) * (len(masses) + 1))
    with pytest.raises(ValueError, match="evidence has no chance"):
        impossible = batch.encode([CausalQuery("x", evidence={"x": 1}, observed={"x": 0})])
        batch.evaluate_encoded(impossible, array("d", [0.]) * 2)


def test_installed_batch_preserves_underflowing_evidence_and_checks_snapshot_domains() -> None:
    if native.load("causal") is None:
        pytest.skip("requires the native causal extension")
    model = Causal({v: Mechanism((), {0: 1.0, 1: 1e-200}, lambda _, noise: noise) for v in ("x", "y")})
    with pytest.raises(ValueError, match="outside its declared domain"):
        model.prepare({"x": [0], "y": [0, 1]})
    batch = model.prepare({"x": [0, 1], "y": [0, 1]})
    query = CausalQuery("y", evidence={"x": 1, "y": 1}, hypothetical={"x": 0})
    assert batch.evaluate([query]) == [{1: 1.0}]


def test_installed_mechanisms_with_unequal_radices_match_the_callback_reference() -> None:
    if native.load("causal") is None:
        pytest.skip("requires the native causal extension")
    model = Causal({
        "source": Mechanism((), {"a": .6, "b": .3, "c": .1}, lambda _, noise: noise),
        "step": Mechanism(("source",), {"yes": .25, "no": .75},
                          lambda parents, noise: (parents[0] == "a") == (noise == "yes")),
        "result": Mechanism(("step", "source"), {0: 1.},
                            lambda parents, _: parents[1] if parents[0] else "c"),
    })
    batch = model.prepare({"source": ("a", "b", "c"), "step": (False, True), "result": ("a", "b", "c")})
    queries = [CausalQuery("result", {"source": source}, hypothetical={"step": step})
               for source in ("a", "b", "c") for step in (False, True)]
    results = batch.evaluate(queries)
    for found, query in zip(results, queries, strict=True):
        assert found == pytest.approx(model.would_have("result", seen=query.evidence, settings=query.hypothetical))


@pytest.mark.parametrize("generated", [False, True])
def test_structure_encoding_snapshots_labels_in_declared_order(generated: bool) -> None:
    if native.load("causal") is None:
        pytest.skip("requires the native causal extension")
    domains = {"x": ("high", "low"), "y": ("red", "blue", "green")}
    model = WeighedStructures(domains, structures(tuple(domains), 1))
    learner = StructureBatch.generate(domains, 1) if generated else model.native().prepare()
    before = learner.weights()
    row = {"y": "green", "x": "high"}
    observations = [(row, ("x", "x")), ({"x": "low", "y": "blue"}, ("y",))]
    packed = learner.encode((values, iter(settings)) for values, settings in observations)
    assert packed == array("q", [-1, 2, 1, -2])
    for invalid in [({"x": "low", "z": "red"}, ()), (row, ("z",)), ({"x": "red", "y": "red"}, ())]:
        with pytest.raises(ValueError):
            learner.learn([observations[0], invalid])
    assert learner.weights() == before
    row["x"] = "low"
    assert learner.encode(observations)[0] == -2
    assert packed[0] == -1
    for _ in range(2):
        model.seen({"x": "high", "y": "green"}, ("x",))
        model.seen({"x": "low", "y": "blue"}, ("y",))
        assert learner.learn_encoded(packed) == pytest.approx(model.weights())


@pytest.mark.parametrize("generated", [False, True])
def test_flagged_interventions_validate_every_row_before_updating(generated: bool) -> None:
    if native.load("causal") is None:
        pytest.skip("requires the native causal extension")
    domains = {"x": (0, 1), "y": (0, 1, 2)}
    model = WeighedStructures(domains, structures(tuple(domains), 1))
    learner = StructureBatch.generate(domains, 1) if generated else model.native().prepare()
    values = array("q", [1, 2, 0, 1])
    flags = bytes([1, 0, 0, 1])
    before = learner.weights()
    for invalid, mask in [(values, flags[:-1]), (values[:-1], flags[:-1]), (values, bytes([1, 0, 0, 2])),
                          (array("q", [1, 2, 0, -1]), flags), (array("q", [1, 2, 0, 3]), flags)]:
        with pytest.raises(ValueError):
            learner.apply_flagged(invalid, mask)
        assert learner.weights() == before
    for _ in range(3):
        learner.apply_flagged(values, flags)
        model.seen({"x": 1, "y": 2}, ("x",))
        model.seen({"x": 0, "y": 1}, ("y",))
        assert learner.weights() == pytest.approx(model.weights())
    assert values.tolist() == [1, 2, 0, 1]


def test_native_structure_learning_keeps_shared_counts_across_batches() -> None:
    if native.load("causal") is None:
        pytest.skip("requires the native causal extension")
    first = {"x": (), "y": ("x",)}
    second = {"x": ("y",), "y": ()}
    reference = WeighedStructures({"x": (0, 1), "y": (0, 1)}, [first, second, first, first],
                           prior=[1., 1., 2., 0.], sample_size=.8)
    generator = Random(21)
    truth = Causal({"x": Mechanism((), COIN, lambda _, noise: noise),
                    "y": Mechanism(("x",), {0: .8, 1: .2}, lambda parent, noise: parent[0] ^ noise)})
    for _ in range(20):
        reference.seen(sample(truth, generator))
    learner = reference.native().prepare()
    for settings in ({}, {"x": 0}, {"y": 1}, {}):
        observations = [(sample(truth, generator, settings), settings) for _ in range(24)]
        native_weights = learner.learn(observations)
        for row, fixed in observations:
            reference.seen(row, fixed)
        assert native_weights == pytest.approx(reference.weights(), rel=1e-11)
        assert native_weights[2] == pytest.approx(2 * native_weights[0])
        assert native_weights[3] == 0.
    before = learner.weights()
    valid = ({"x": 0, "y": 1}, ())
    with pytest.raises(ValueError):
        learner.learn([valid, ({"x": 0, "y": 7}, ())])
    assert learner.weights() == before
    assert learner.learn([]) == before
    assert learner.learn([(valid[0], ("x", "y"))]) == before
    reference.seen(*valid)
    assert learner.learn([valid]) == pytest.approx(reference.weights(), rel=1e-11)
    prior = learner.weights()
    with pytest.raises(ValueError):
        learner.apply_encoded(array("q", [-1, 1, -2, 10]))
    assert learner.weights() == prior
    with pytest.raises(ValueError):
        learner.learn_encoded(array("q", [-1, 1, -2, 10]))
    assert learner.weights() == prior
    learner.apply_encoded(array("q", [-1, 1, -2, 0]))
    reference.seen({"x": 0, "y": 1}, ("x",))
    reference.seen({"x": 1, "y": 0}, ("x",))
    assert learner.weights() == pytest.approx(reference.weights(), rel=1e-11)
    posterior = learner.learn_encoded(array("q", [1, -1, 0, 1]))
    reference.seen({"x": 1, "y": 0}, ("y",))
    reference.seen({"x": 0, "y": 1}, ())
    assert posterior == pytest.approx(reference.weights(), rel=1e-11)
    assert learner.weights() == posterior
    with pytest.raises(ValueError, match="cell budget"):
        reference.native().prepare(max_cells=1)


def test_native_information_matches_labeled_reference_without_changing_beliefs() -> None:
    if native.load("causal") is None:
        pytest.skip("requires the native causal extension")
    candidates = structures(("x", "y", "z"), 1)
    model = WeighedStructures({"x": (0, 1), "y": (0, 1, 2), "z": (0, 1)}, candidates,
                       prior=[1. if index % 4 else 0. for index in range(len(candidates))])
    random = Random(92)
    for index in range(40):
        x = random.randrange(2)
        row = {"x": x, "y": (x + int(random.random() < .2)) % 3, "z": random.randrange(2)}
        model.seen(row, ("x",) if index % 7 == 0 else ())
    batch = model.native().prepare()
    settings = [{}, {"x": 0}, {"y": 2}, {"x": 1, "z": 1}, {"x": 1, "y": 2, "z": 1}]
    before = batch.weights()
    assert batch.information(settings) == pytest.approx([model.telling(s) for s in settings], abs=1e-14)
    assert batch.information([settings[-1]]) == [0.]
    assert batch.information([]) == []
    with pytest.raises(ValueError, match="outcome budget"):
        batch.information([settings[-1], {}], max_outcomes=1)
    with pytest.raises(ValueError, match="outside"):
        batch.information([{"y": 3}])
    assert batch.weights() == before
    row = {"x": 1, "y": 1, "z": 0}
    model.seen(row)
    assert batch.learn([(row, ())]) == pytest.approx(model.weights())
    assert batch.information(settings) == pytest.approx([model.telling(s) for s in settings], abs=1e-14)


@pytest.mark.parametrize("whole", [0, 20, 1 << 22])
@pytest.mark.parametrize("seed", range(20))
def test_structures_weigh_as_the_reference_however_counts_are_held(monkeypatch: pytest.MonkeyPatch, seed: int,
                                                                   whole: int) -> None:
    monkeypatch.setattr(causes, "_WHOLE", whole)
    draw = Random(seed)
    domains = {name: tuple(range(draw.randint(1, 3))) for name in "abcd"[:draw.randint(1, 4)]}
    graphs = draw.choices(structures(tuple(domains), draw.randint(0, 2)), k=draw.randint(1, 6))
    graphs = [{child: tuple(draw.sample(parents, len(parents))) for child, parents in graph.items()} for graph in graphs]
    reference = WeighedStructures(domains, graphs, prior=[1.0, *(draw.choice([0.0, 0.5]) for _ in graphs[1:])],
                                  sample_size=draw.choice([0.5, 2.0]))
    model = reference.native()
    for _ in range(12):
        row = {name: draw.choice(values) for name, values in domains.items()}
        settings = [name for name in domains if draw.random() < 0.3]
        index = draw.randrange(len(graphs))
        assert model.predictive(index, row, settings) == pytest.approx(reference.predictive(index, row, settings), rel=1e-12)
        fixed = {name: row[name] for name in settings}
        assert model.telling(fixed) == pytest.approx(reference.telling(fixed), abs=1e-13)
        model.seen(row, settings)
        reference.seen(row, settings)
        assert model.weights() == pytest.approx(reference.weights(), rel=1e-11)
    assert pickle.loads(pickle.dumps(model)).weights() == model.weights()


def test_large_domains_hold_only_the_counts_that_occur() -> None:
    # The last variable's parents have ten billion combinations.
    domains = {f"v{place}": tuple(range(1000)) for place in range(4)} | {"y": tuple(range(5))}
    chain: dict[Any, tuple[Any, ...]] = {name: () for name in domains}
    chain["y"] = ("v0", "v1", "v2")
    model = Structures(domains, [chain, dict.fromkeys(domains, ())])
    draw = Random(1)
    rows = [{name: draw.choice(values) for name, values in domains.items()} for _ in range(3)] * 4
    for row in rows:
        model.seen(row, ("v0", "v1", "v2", "v3"))
    weights = model.weights()
    assert weights[0] > weights[1] and model.predictive(0, rows[0], ("v0", "v1", "v2", "v3")) > 0.8
    # Two families were counted, one of them for three combinations: 4 * 6 counts, and each new combination needs 6 more.
    batch = model.prepare(max_cells=30)
    batch.learn([(rows[0], ("v0", "v1", "v2", "v3"))])
    before = batch.weights()
    unseen = [(rows[0] | {"v0": value}, ("v0", "v1", "v2", "v3")) for value in range(1000) if value != rows[0]["v0"]][:2]
    with pytest.raises(ValueError):
        batch.learn(unseen)
    assert batch.weights() == before
    # What was opened from bytes, and a copy, take up counts that they had not.
    again = pickle.loads(pickle.dumps(model.prepare(max_cells=30)))
    again.learn([(rows[0], ("v0", "v1", "v2", "v3"))])
    assert again.learn(unseen[:1]) == batch.learn(unseen[:1])
    with pytest.raises(ValueError, match="cell budget"):
        model.prepare(max_cells=23)
