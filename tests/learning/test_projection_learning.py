"""Acquire intermediate features beyond fixed coordinate partitions."""

import random
from dataclasses import dataclass
from typing import Any, cast

import pytest

from nca import native
from nca.abi import Contract, Manifest
from nca.learning.discovery import discover
from nca.learning.projections import ProjectionEncoder, propose_projections

# Least squares are fitted only by the native episodes kernel.
fitted_natively = pytest.mark.skipif(native.load("episodes") is None, reason="needs the native episodes kernel")


@dataclass
class Measurement:
    manifest = Manifest("measurement", "1", Contract(("input",), "vector"), effects=frozenset())

    def invoke(self, value: Any) -> Any:
        return value


class Baseline:
    manifest = Manifest("baseline", "1", Contract(("input",), "output"), effects=frozenset())

    def invoke(self, value: Any) -> bool:
        return True


def test_acquire_oblique_type_and_select_on_fresh_rows() -> None:
    rng = random.Random(70)
    rows = [((rng.uniform(-1, 1), rng.uniform(-1, 1)),) for _ in range(1000)]
    labels = [row[0][0] + row[0][1] >= 0 for row in rows]
    sizes = []

    def propose(train: Any, targets: Any) -> Any:
        sizes.append(len(train))
        return propose_projections(Baseline(), Measurement(), train, targets, limit=1,
                                   projection_cost=1, encoding_cost=1, decoder_cost=1)

    result = discover(Baseline(), propose, rows, labels, lambda a, b: a == b)
    assert sizes == [500]
    assert result.chosen is not None
    assert sum(result.trials[0].outcomes) >= 475
    proposal = propose(rows[:500], labels[:500])[0]
    assert len(proposal.constructors) == 2
    projection, partition = proposal.constructors
    assert projection.type() != partition.type()
    assert proposal.expert.feature.measurement.manifest.contract.output == projection.type()


def test_coincident_centroids_and_invalid_observations() -> None:
    rows = [((-1.0, -1.0),), ((1.0, 1.0),), ((-1.0, 1.0),), ((1.0, -1.0),)]
    options = dict(limit=1, projection_cost=1, encoding_cost=1, decoder_cost=1)
    assert propose_projections(Baseline(), Measurement(), rows, [True, True, False, False],
                               **options) == []
    for bad in [[((0.0,),), ((0.0, 1.0),)], [((float("nan"),),), ((1.0,),)]]:
        with pytest.raises(ValueError):
            propose_projections(Baseline(), Measurement(), bad, [True, False], **options)
    projection = ProjectionEncoder(Measurement(), (1.0, 2.0), 1)
    with pytest.raises(ValueError, match="dimension"):
        projection.invoke((1.0,))


def test_pair_search_budget() -> None:
    rows = [((float(i),),) for i in range(6)]
    labels = [i // 2 for i in range(6)]
    assert len(propose_projections(Baseline(), Measurement(), rows, labels, limit=2,
                                  projection_cost=0, encoding_cost=0, decoder_cost=0)) == 2


def test_polynomial_lift_budget_semantics_and_finiteness() -> None:
    from nca.learning.projections import PolynomialEncoder

    lift = PolynomialEncoder(Measurement(), 2, 2, max_terms=5, cost=1)
    assert lift.invoke((2.0, 3.0)) == (2.0, 3.0, 4.0, 6.0, 9.0)
    assert lift.manifest.contract.output == lift.constructor.type()
    cubic = PolynomialEncoder(Measurement(), 1, 3, max_terms=3, cost=0)
    assert cubic.invoke((2.0,)) == (2.0, 4.0, 8.0)
    assert PolynomialEncoder(Measurement(), 0, 3, max_terms=1, cost=0).invoke(()) == ()
    with pytest.raises(ValueError, match="term budget"):
        PolynomialEncoder(Measurement(), 100, 5, max_terms=10, cost=1)
    with pytest.raises(ValueError, match="finite"):
        lift.invoke((1e308, 1.0))
    with pytest.raises(ValueError, match="dimension"):
        lift.invoke((1.0,))


def test_nonlinear_decomposition_overcomes_equal_centroids() -> None:
    from nca.learning.projections import propose_polynomial_partitions

    rows = [((s * a, t * a),) for a in (0.1, 1.0)
            for s, t in ((1, 1), (-1, -1), (1, -1), (-1, 1))]
    targets = [True, True, False, False] * 2
    kwargs = dict(limit=1, projection_cost=1, encoding_cost=1, decoder_cost=1)
    assert propose_projections(Baseline(), Measurement(), rows, targets, **kwargs) == []
    proposals = propose_polynomial_partitions(Baseline(), Measurement(), rows, targets,
                degrees=(1, 2), max_terms=5, lifting_cost=1, **kwargs)
    assert len(proposals) == 1
    proposal = proposals[0]
    assert len(proposal.constructors) == 3
    assert len({c.type() for c in proposal.constructors}) == 3
    assert proposal.expert.invoke((0.3, 0.7)) is True
    assert proposal.expert.invoke((0.3, -0.7)) is False
    assert proposal.expert.invoke((-0.8, -0.2)) is True
    assert proposal.expert.invoke((-0.8, 0.2)) is False


def test_gap_policy_reaches_nonlinear_partition_without_runtime_callback() -> None:
    from nca.learning.numeric import midpoint_boundary
    from nca.learning.projections import propose_polynomial_partitions

    calls = []

    def placement(lower: float, upper: float) -> float:
        calls.append((lower, upper))
        return midpoint_boundary(lower, upper)

    rows = [((s * 1.0, t * 1.0),) for s, t in ((1, 1), (-1, -1), (1, -1), (-1, 1))]
    proposal = propose_polynomial_partitions(Baseline(), Measurement(), rows,
                [True, True, False, False], degrees=(2,), max_terms=5, limit=1,
                lifting_cost=0, projection_cost=0, encoding_cost=0, decoder_cost=0,
                place_boundary=placement)[0]
    assert len(calls) == 1
    assert proposal.expert.invoke((0.2, -0.3)) is False
    assert proposal.expert.invoke((0.2, 0.3)) is True
    assert len(calls) == 1


def test_reuse_preserves_models_and_avoids_repeated_training_measurements() -> None:
    from nca.learning.projections import propose_polynomial_partitions

    class Counting(Measurement):
        def __init__(self) -> None:
            self.calls = 0

        def invoke(self, value: Any) -> tuple[float, ...]:
            self.calls += 1
            return tuple(value)

    source = Counting()
    # Lists make the rows unhashable: reuse is by training position, not input keys.
    rows = [([float(i), float(i % 2)],) for i in range(6)]
    labels = [i // 2 for i in range(6)]
    kwargs = dict(degrees=(2,), max_terms=5, limit=3, lifting_cost=1,
                  projection_cost=1, encoding_cost=1, decoder_cost=1)
    reference = propose_polynomial_partitions(Baseline(), source, rows, labels, **kwargs)
    assert source.calls == 25
    source.calls = 0
    reused = propose_polynomial_partitions(Baseline(), source, rows, labels,
                                          reuse_observations=True, **kwargs)
    assert source.calls == 7
    assert len(reused) == len(reference) == 3
    for before, after in zip(reference, reused, strict=True):
        assert before.constructors == after.constructors
        assert before.expert.manifest == after.expert.manifest
        assert after.expert.feature.measurement.measurement.measurement is source
        count = source.calls
        assert after.expert.invoke([0.37, 0.62]) == before.expert.invoke([0.37, 0.62])
        assert source.calls == count + 2


@pytest.mark.parametrize("effects", [None, frozenset({"external"})])
def test_reuse_rejects_unknown_or_nonempty_effects_before_invocation(effects: Any) -> None:
    from dataclasses import replace

    from nca.learning.projections import propose_polynomial_partitions

    class Unusable(Measurement):
        manifest = replace(Measurement.manifest, effects=effects)

        def invoke(self, value: Any) -> Any:
            pytest.fail("unsafe measurement must be rejected before invocation")

    kwargs = dict(limit=1, projection_cost=0, encoding_cost=0, decoder_cost=0,
                  reuse_observations=True)
    rows = [((0.0,),), ((1.0,),)]
    with pytest.raises(ValueError, match="known empty effects"):
        propose_projections(Baseline(), Unusable(), rows, [True, False], **kwargs)
    with pytest.raises(ValueError, match="known empty effects"):
        propose_polynomial_partitions(Baseline(), Unusable(), rows, [True, False],
                                      degrees=(2,), max_terms=2, lifting_cost=0, **kwargs)


def test_reuse_rejects_slots_even_with_empty_declared_effects() -> None:
    from dataclasses import replace

    slots = ((("input",), "slot-output"),)
    source = Measurement()
    source.manifest = replace(source.manifest,
                              contract=replace(source.manifest.contract, slots=slots))
    baseline = Baseline()
    baseline.manifest = replace(baseline.manifest,
                                contract=replace(baseline.manifest.contract, slots=slots))
    with pytest.raises(ValueError, match="no slots"):
        propose_projections(baseline, source, [(None, (0.0,)), (None, (1.0,))],
                            [True, False], limit=1, projection_cost=0, encoding_cost=0,
                            decoder_cost=0, reuse_observations=True)


def test_native_polynomials_match_reference_bits_and_failures(monkeypatch: pytest.MonkeyPatch) -> None:
    from array import array

    from nca.learning import polynomial

    native = polynomial._NATIVE
    if native is None:
        pytest.skip("polynomial kernel not built or disabled")
    rng = random.Random(3628)
    cases = [(tuple(rng.uniform(-2, 2) for _ in range(6)), 3) for _ in range(100)]
    cases += [((1e-300, -1e-300), 3), ((0.0, -0.0), 3),
              ((1e308, -1e308), 3), ((5e-324, -5e-324), 3), ((), 3)]
    for value, degree in cases:
        model = polynomial.PolynomialEncoder(Measurement(), len(value), degree,
                                           max_terms=100, cost=0)
        results = []
        for backend in (None, native):
            monkeypatch.setattr(polynomial, "_NATIVE", backend)
            try:
                results.append(array("d", model.invoke(value)).tobytes())
            except ValueError as error:
                results.append(str(error))
        assert results[0] == results[1]


def test_native_polynomials_validate_packed_indices() -> None:
    from array import array

    from nca.learning import polynomial

    native = polynomial._NATIVE
    if native is None:
        pytest.skip("polynomial kernel not built or disabled")
    for offsets, indices in [([], []), ([1], []), ([0, 2], [0]),
                              ([0, -1, 1], [0]), ([0, 1], [-1]),
                              ([0, 1], [1]), ([0, 2, 1], [0])]:
        assert native.monomials(array("d", [2.0]), array("q", offsets),
                                array("q", indices)) == []
    assert native.monomials(array("d", [2.0]), array("q", [0, 0, 2]),
                            array("q", [0, 0])) == [1.0, 4.0]


def test_auxiliary_projection_routes_original_object_targets() -> None:
    from collections import Counter
    from nca.learning.discovery import Proposal
    from nca.learning.numeric import midpoint_boundary
    from nca.learning.projections import fit_projection_encoders
    from nca.learning.regional import propose_failure_partitions

    class Expert:
        def __init__(self, manifest: Manifest, function: Any) -> None:
            self.manifest, self.function = manifest, function

        def invoke(self, *args: Any) -> Any:
            return self.function(*args)

    incumbent = Expert(Baseline.manifest, lambda xy: None)
    rng = random.Random(3641)
    rows = [((rng.uniform(-1, 1), rng.uniform(-1, 1)),) for _ in range(1000)]
    targets = [{"kind": "left" if sum(row[0]) < 0 else "right"} for row in rows]
    seen, measurement_calls = [], []

    def learn(train: Any, categories: Any, budget: int) -> Any:
        measurement_calls.append((tuple(train), tuple(categories), budget))
        return [Proposal(encoder, (encoder.constructor,))
                for encoder in fit_projection_encoders(Measurement(), train, categories,
                                                       limit=budget, projection_cost=1)]

    def propose(train: Any, labels: Any) -> Any:
        def acquire(subset: Any, original: Any) -> Any:
            seen.extend(zip(subset, original, strict=True))
            modal = Counter(target["kind"] for target in original).most_common(1)[0][0]
            return [Proposal(Expert(incumbent.manifest, lambda xy: {"kind": modal}))]

        return propose_failure_partitions(incumbent, [], acquire, train, labels,
                    lambda a, b: a == b, max_measurements=1, max_regions=2,
                    encoding_cost=1, overhead_cost=1, max_combinations=1,
                    place_boundary=midpoint_boundary,
                    routing_signal=lambda row, prediction, target: frozenset({target["kind"]}),
                    propose_measurements=learn)

    result = discover(incumbent, propose, rows, targets, lambda a, b: a == b)
    assert result.chosen is not None
    assert len(result.chosen.constructors) == 2
    assert measurement_calls == [(tuple(rows[:500]),
        tuple(frozenset({t["kind"]}) for t in targets[:500]), 1)]
    assert sum(result.trials[-1].outcomes) > 475
    assert sorted((row, target["kind"]) for row, target in seen) == (
        sorted((row, target["kind"]) for row, target in zip(rows[:500], targets[:500])))


def test_projection_encoder_fitting_is_label_agnostic_and_bounded() -> None:
    from nca.learning.projections import fit_projection_encoders

    rows = [((-2.0, 0.0),), ((-1.0, 0.0),), ((1.0, 0.0),), ((2.0, 0.0),)]
    first = fit_projection_encoders(Measurement(), rows, ["a", "a", "b", "b"],
                                    limit=1, projection_cost=0)
    renamed = fit_projection_encoders(Measurement(), rows, [17, 17, 93, 93],
                                      limit=1, projection_cost=0)
    assert first[0].direction == renamed[0].direction == (3.0, 0.0)
    assert first[0].constructor == renamed[0].constructor
    assert fit_projection_encoders(Measurement(), rows, [0] * 4,
                                   limit=1, projection_cost=0) == []
    with pytest.raises(ValueError, match="arity"):
        fit_projection_encoders(Measurement(), [(), ()], [0, 1], limit=1, projection_cost=0)


@fitted_natively
def test_regression_projection_acquires_a_continuous_intermediate_type() -> None:
    from nca.learning.affine import fit_affine
    from nca.learning.discovery import Proposal
    from nca.learning.interfaces import propose_heads
    from nca.learning.projections import fit_regression_projection

    rng = random.Random(3644)
    rows = [((rng.uniform(-1, 1), rng.uniform(-1, 1)),) for _ in range(400)]
    targets = [2 * v[0] - 3 * v[1] + 0.7 for v, in rows]
    observed = []

    def propose(train: Any, labels: Any) -> Any:
        observed.append((tuple(train), tuple(labels)))
        encoder = fit_regression_projection(Measurement(), train, labels, projection_cost=1)
        assert encoder is not None
        assert encoder.direction == pytest.approx((2.0, -3.0))
        return propose_heads(Baseline(), [Proposal(encoder, (encoder.constructor,))],
            lambda contract, values, targets, budget: [
                Proposal(fit_affine(contract, values, targets, cost=1))],
            train, labels, max_features=1, max_heads=1)

    result = discover(Baseline(), propose, rows, targets, lambda a, b: abs(a - b) < 1e-9)
    assert result.chosen is not None
    assert sum(result.trials[0].outcomes) == 200
    assert len(result.chosen.constructors) == 1
    assert observed == [(tuple(rows[:200]), tuple(targets[:200]))]


@fitted_natively
def test_regression_projection_finite_data_and_degenerate_design() -> None:
    from nca.learning.projections import fit_regression_projection

    fit = fit_regression_projection
    assert fit(Measurement(), [((1.0,),), ((2.0,),)], [1.0, 1.0], projection_cost=0) is None
    assert fit(Measurement(), [((),), ((),)], [1.0, 2.0], projection_cost=0) is None
    # Rank deficiency does not identify coefficients individually.
    model = fit(Measurement(), [((1.0, 1.0),), ((2.0, 2.0),)],
                [2.0, 4.0], projection_cost=0)
    assert model is not None and model.direction == pytest.approx((1.0, 1.0))
    with pytest.raises(ValueError, match="finite"):
        fit(Measurement(), [((1.0,),), ((2.0,),)], [1.0, float("nan")], projection_cost=0)
    with pytest.raises(ValueError, match="dimensions"):
        fit(Measurement(), [((1.0,),), ((2.0, 3.0),)], [1.0, 2.0], projection_cost=0)
    with pytest.raises(ValueError, match="aligned"):
        fit(Measurement(), [((1.0,),)], [], projection_cost=0)
    with pytest.raises(ValueError, match="arity"):
        fit(Measurement(), [(), ()], [1.0, 2.0], projection_cost=0)
    with pytest.raises(ValueError, match="cost"):
        fit(Measurement(), [((1.0,),), ((2.0,),)], [1.0, 2.0], projection_cost=-1)


@fitted_natively
def test_polynomial_growth_stops_when_training_feedback_is_explained() -> None:
    from nca.learning.affine import fit_affine
    from nca.learning.discovery import Proposal
    from nca.learning.interfaces import propose_heads
    from nca.learning.projections import fit_polynomial_regression_features

    rng = random.Random(3645)
    rows = [((rng.uniform(-1, 1), rng.uniform(-1, 1)),) for _ in range(400)]
    targets = [1.7 * v[0] * v[1] - 0.4 * v[0] ** 2 + 0.2 for v, in rows]
    degrees = []

    def propose(train: Any, labels: Any) -> Any:
        features = fit_polynomial_regression_features(Measurement(), train, labels,
                    max_degree=5, max_terms=100, max_error=1e-9,
                    lifting_cost=1, projection_cost=1)
        degrees.extend(f.expert.measurement.degree for f in features)
        assert all(len(f.constructors) == 2 for f in features)
        return propose_heads(Baseline(), features,
            lambda contract, values, targets, budget: [
                Proposal(fit_affine(contract, values, targets, cost=1))],
            train, labels, max_features=5, max_heads=1)

    result = discover(Baseline(), propose, rows, targets, lambda a, b: abs(a - b) < 1e-9)
    assert degrees == [1, 2]
    assert result.chosen is not None and len(result.chosen.constructors) == 2
    assert [sum(t.outcomes) for t in result.trials] == [0, 200]


@fitted_natively
def test_polynomial_regression_growth_respects_structural_budgets() -> None:
    from nca.learning.projections import fit_polynomial_regression_features

    rows = [((x, y),) for x in (-1.0, 0.0, 1.0) for y in (-1.0, 0.0, 1.0)]
    targets = [x + x * y for (x, y), in rows]

    def fit(**kwargs: Any) -> Any:
        return fit_polynomial_regression_features(Measurement(), rows, targets,
                    max_error=0, lifting_cost=0, projection_cost=0, **kwargs)

    assert fit(max_degree=5, max_terms=1) == []
    assert [p.expert.measurement.degree for p in fit(max_degree=5, max_terms=2)] == [1]
    assert [p.expert.measurement.degree for p in fit(max_degree=1, max_terms=100)] == [1]
    with pytest.raises(ValueError, match="budgets"):
        fit(max_degree=0, max_terms=100)
    with pytest.raises(ValueError, match="tolerance"):
        fit_polynomial_regression_features(Measurement(), rows, targets,
                    max_degree=2, max_terms=10, max_error=float("nan"),
                    lifting_cost=0, projection_cost=0)


@fitted_natively
def test_polynomial_growth_snapshot_reuse_preserves_models_and_runtime_source() -> None:
    from nca.learning.projections import fit_polynomial_regression_features

    class Counting(Measurement):
        def __init__(self) -> None:
            self.calls = 0

        def invoke(self, value: Any) -> Any:
            self.calls += 1
            return value

    source = Counting()
    rng = random.Random(3646)
    rows = [((rng.uniform(-1, 1), rng.uniform(-1, 1)),) for _ in range(100)]
    targets = [1.7 * x * y - 0.4 * x * x + 0.2 for (x, y), in rows]

    def fit(reuse: bool) -> Any:
        return fit_polynomial_regression_features(source, rows, targets,
                    max_degree=5, max_terms=100, max_error=1e-9,
                    lifting_cost=0, projection_cost=0, reuse_observations=reuse)

    reference = fit(False)
    assert source.calls == 401
    source.calls = 0
    cached = fit(True)
    assert source.calls == 100 and len(reference) == len(cached) == 2
    for a, b in zip(reference, cached, strict=True):
        assert a.constructors == b.constructors
        assert a.expert.direction == b.expert.direction
        assert a.expert.measurement.measurement is b.expert.measurement.measurement is source
        assert a.expert.invoke((0.3, -0.7)) == b.expert.invoke((0.3, -0.7))
    assert source.calls == 104  # Inference still invokes the original source.


@pytest.mark.parametrize("route", ["centroids", "capture", "reference"])
@pytest.mark.parametrize("change_at", [0, 2])
@pytest.mark.parametrize("change", ["effects", "contract"])
def test_reused_measurements_recheck_admission_even_without_a_host_restriction(
        route: str, change_at: int, change: str, monkeypatch: pytest.MonkeyPatch) -> None:
    from dataclasses import replace

    import nca.learning.projections as learning
    from nca.effects import EffectDenied

    calls = []

    class Changing(Measurement):
        def invoke(self, value: int) -> tuple[float, ...]:
            calls.append(value)
            if value == change_at:
                if change == "effects":
                    self.manifest = replace(self.manifest, effects=None)
                else:
                    self.manifest = replace(self.manifest, contract=Contract(("input",), "different"))
            return (float(value),)

    rows = [(0,), (1,), (2,)]
    if route == "reference":
        monkeypatch.setattr(learning, "load", lambda name: None)
    elif route == "capture" and native.load("episodes") is None:
        pytest.skip("needs the native episodes kernel")
    with pytest.raises(EffectDenied, match="snapshot reuse"):
        if route == "centroids":
            propose_projections(Baseline(), Changing(), rows, [False, True, True], limit=1,
                                projection_cost=0, encoding_cost=0, decoder_cost=0, reuse_observations=True)
        else:
            learning.fit_polynomial_regression_features(
                Changing(), rows, [1.0, 2.0, 3.0], max_degree=2, max_terms=10, max_error=0,
                lifting_cost=0, projection_cost=0, reuse_observations=True)
    assert calls == list(range(change_at + 1))


@fitted_natively
def test_snapshot_feedback_is_checked_before_any_callback() -> None:
    from nca.learning.projections import fit_polynomial_regression_features

    class Uncalled(Measurement):
        def invoke(self, value: Any) -> Any:
            pytest.fail("feedback must be admitted before observation")

    for feedback in ([1.0, float("nan")], (1.0, 2)):
        with pytest.raises(ValueError, match="finite floats"):
            fit_polynomial_regression_features(
                Uncalled(), [(0,), (1,)], feedback, max_degree=2, max_terms=10, max_error=0,
                lifting_cost=0, projection_cost=0, reuse_observations=True)


@fitted_natively
@pytest.mark.parametrize("scenario, failure, message, observed", [
    ("bad number", ValueError, "finite floats", [0, 1]),
    ("ragged", ValueError, "dimension differs", [0, 1, 2]),
    ("callback failure", RuntimeError, "measurement failed", [0, 1]),
    ("changed declaration", PermissionError, "effects", [0]),
])
def test_native_snapshot_capture_preserves_callback_and_failure_order(
        scenario: str, failure: type[Exception], message: str, observed: list[int],
        monkeypatch: pytest.MonkeyPatch) -> None:
    from dataclasses import replace

    from nca.effects import effect_scope
    from nca.learning.projections import fit_polynomial_regression_features

    kernel = native.load("episodes")
    capture = getattr(kernel, "capture_regression_examples", None)
    if capture is None:
        pytest.skip("needs native snapshot capture")
    invocations: list[int] = []
    boundaries = []

    class Source(Measurement):
        def invoke(self, value: int) -> tuple[float, ...]:
            invocations.append(value)
            if scenario == "changed declaration":
                self.manifest = replace(self.manifest, effects=frozenset({"hypothetical-effect"}))
            if value == 1:
                if scenario == "bad number":
                    return (float("nan"),)
                if scenario == "ragged":
                    return (1.0, 2.0)
                if scenario == "callback failure":
                    raise RuntimeError("measurement failed")
            return (float(value),)

    def record(*arguments: object) -> int:
        boundaries.append(1)
        return int(capture(*arguments))

    monkeypatch.setattr(kernel, "capture_regression_examples", record)
    with effect_scope(frozenset()), pytest.raises(failure, match=message):
        fit_polynomial_regression_features(Source(), [(0,), (1,), (2,)], [1.0, 2.0, 3.0],
                    max_degree=2, max_terms=10, max_error=0, lifting_cost=0, projection_cost=0,
                    reuse_observations=True)
    assert boundaries == [1]
    assert invocations == observed


@pytest.mark.parametrize("effects,slotted", [(None, False), (frozenset({"effect"}), False),
                                            (frozenset(), True)])
def test_polynomial_growth_snapshot_reuse_requires_pure_slot_free_source(
        effects: Any, slotted: bool) -> None:
    from dataclasses import replace

    from nca.learning.projections import fit_polynomial_regression_features

    class NeverCalled(Measurement):
        def invoke(self, value: Any) -> Any:
            pytest.fail("invalid reuse must reject before observing the source")

    source = NeverCalled()
    contract = source.manifest.contract
    if slotted:
        contract = replace(contract, slots=((("input",), "slot-output"),))
    source.manifest = replace(source.manifest, contract=contract, effects=effects)
    rows = [(None, (1.0,)), (None, (2.0,))] if slotted else [((1.0,),), ((2.0,),)]
    with pytest.raises(ValueError, match="known empty effects and no slots"):
        fit_polynomial_regression_features(source, rows, [1.0, 2.0], max_degree=2,
                    max_terms=10, max_error=0, lifting_cost=0, projection_cost=0,
                    reuse_observations=True)


def test_prototype_encoder_generates_vector_groups_with_stable_ties() -> None:
    from nca.learning.projections import PrototypeEncoder, fit_prototype_encoder

    rows = [((-2.0, 0.0),), ((-1.0, 0.0),), ((1.0, 0.0),), ((2.0, 0.0),)]
    model = fit_prototype_encoder(Measurement(), rows, ["a", "a", "b", "b"],
                                  max_centroids=2, encoding_cost=1)
    renamed = fit_prototype_encoder(Measurement(), rows, [17, 17, 93, 93],
                                    max_centroids=2, encoding_cost=1)
    assert model.centers == ((-1.5, 0.0), (1.5, 0.0))
    assert model.constructor == renamed.constructor
    assert model.invoke((-0.3, 0.2)) == 0
    assert model.invoke((0.3, 0.2)) == 1
    assert model.invoke((0.0, 0.0)) == 0
    merged = fit_prototype_encoder(Measurement(), [((1.0,),), ((1.0,),)], [0, 1],
                                   max_centroids=2, encoding_cost=0)
    assert merged.centers == ((1.0,),)
    with pytest.raises(ValueError, match="group budget"):
        fit_prototype_encoder(Measurement(), rows, [0, 0, 1, 1], max_centroids=1, encoding_cost=0)
    with pytest.raises(ValueError, match="dimensions"):
        fit_prototype_encoder(Measurement(), [((1.0,),), ((1.0, 2.0),)], [0, 1],
                              max_centroids=2, encoding_cost=0)
    with pytest.raises(ValueError, match="dimension"):
        model.invoke((1.0,))
    with pytest.raises(ValueError, match="finite"):
        model.invoke((float("nan"), 0.0))
    huge = PrototypeEncoder(Measurement(), ((-1.7e308,),), 0)
    with pytest.raises(ValueError, match="finite range"):
        huge.invoke((1.7e308,))


def test_multiple_prototypes_resolve_separated_modes_with_shared_category_means() -> None:
    from nca.learning.projections import fit_prototype_encoder

    rows = [((-2.0, -2.0),), ((2.0, 2.0),), ((-2.0, 2.0),), ((2.0, -2.0),)] * 5
    labels = ["a", "a", "b", "b"] * 5
    single = fit_prototype_encoder(Measurement(), rows, labels, max_centroids=4, encoding_cost=0)
    multi = fit_prototype_encoder(Measurement(), rows, labels, max_centroids=4, encoding_cost=0,
                                  centers_per_category=2, refinement_steps=3)
    assert single.centers == ((0.0, 0.0),)
    assert multi.centers == ((-2.0, -2.0), (2.0, 2.0), (-2.0, 2.0), (2.0, -2.0))
    assert [multi.invoke(*row) for row in rows[:4]] == [0, 1, 2, 3]
    assert multi.invoke((0.0, 0.0)) == 0
    duplicate = fit_prototype_encoder(Measurement(), [((1.0,),)] * 4, ["a"] * 4,
                    max_centroids=4, encoding_cost=0, centers_per_category=4)
    assert duplicate.centers == ((1.0,),)
    with pytest.raises(ValueError, match="total centroid budget"):
        fit_prototype_encoder(Measurement(), rows, labels, max_centroids=3, encoding_cost=0,
                              centers_per_category=2)
    with pytest.raises(ValueError, match="refinement steps"):
        fit_prototype_encoder(Measurement(), rows, labels, max_centroids=4, encoding_cost=0,
                              centers_per_category=2, refinement_steps=-1)
    with pytest.raises(ValueError, match="per-category budget"):
        fit_prototype_encoder(Measurement(), rows, labels, max_centroids=1, encoding_cost=0,
                              centers_per_category=2)


def test_native_prototype_choices_match_reference_and_extremes(monkeypatch: pytest.MonkeyPatch) -> None:
    import math

    import nca.learning.projections as learning

    native = learning._PROTOTYPE_NATIVE
    if native is None:
        pytest.skip("prototype kernel not built or disabled")
    rng = random.Random(3654)
    cases = [(tuple(rng.uniform(-3, 3) for _ in range(dimension)),
              tuple(tuple(rng.uniform(-3, 3) for _ in range(dimension)) for _ in range(5)))
             for dimension in range(9) for _ in range(60)]
    cases += [((0.0,), ((-1.0,), (1.0,))),
              ((0.0,), ((1.0,), (math.nextafter(1.0, math.inf),))),
              ((5e-324,), ((0.0,), (1e-323,))),
              ((1e308,), ((-1e308,), (0.0,))),
              ((1e-300,), ((-1e-300,), (0.0,))),
              ((0.0, -0.0), ((-0.0, 0.0), (0.0, 0.0)))]
    for value, centers in cases:
        model = learning.PrototypeEncoder(Measurement(), centers, 0)
        results = []
        for backend in (None, native):
            monkeypatch.setattr(learning, "_PROTOTYPE_NATIVE", backend)
            try:
                results.append(model.invoke(value))
            except ValueError as error:
                results.append(str(error))
        assert results[0] == results[1]


def test_native_prototype_distances_preserve_first_seen_rounding_ties() -> None:
    import math
    from array import array

    kernel = native.load("prototypes")
    if kernel is None:
        pytest.skip("prototype kernel not built or disabled")
    rng = random.Random(37)
    for _ in range(1000):
        width = rng.randrange(2, 10)
        first = [rng.uniform(-2.0, 2.0) for _ in range(width)]
        second = first.copy()
        index = rng.randrange(width)
        second[index] = math.nextafter(second[index], 0.0)
        origin = array("d", [0.0]) * width
        centers = array("d", first + second)
        expected = int(math.dist(origin, second) < math.dist(origin, first))
        assert kernel.closest(origin, centers) == expected
        assert kernel.nearest(origin, centers) in (-1, expected)


def test_native_prototype_fits_match_group_reference() -> None:
    import nca.learning.projections as learning

    if learning._PROTOTYPE_NATIVE is None:
        pytest.skip("prototype kernel not built or disabled")
    rng = random.Random(77)
    for _ in range(400):
        width = rng.randrange(1, 10)
        count = rng.randrange(1, 17)
        scale = rng.choice([1.0, 1e-311, 1e-320, 1e-200, 1e200, 1e306])
        group = [tuple(rng.uniform(-3, 3) * scale for _ in range(width)) for _ in range(count)]
        limit, steps = rng.randrange(1, 8), rng.randrange(5)
        assert learning._group_centers(group, limit, steps) == learning._reference_centers(group, limit, steps)
    assert learning._group_centers([(), ()], 4, 3) == ((),)
    assert learning._group_centers([(1e16,), (1.0,), (-1e16,)], 1, 0) == ((1.0 / 3.0,),)
    with pytest.raises(ValueError, match="finite range"):
        learning._group_centers([(1e308,), (-1e308,)], 2, 1)


def test_native_prototype_packed_shapes_and_ambiguous_cases() -> None:
    import math
    from array import array

    import nca.learning.projections as learning

    native = learning._PROTOTYPE_NATIVE
    if native is None:
        pytest.skip("prototype kernel not built or disabled")
    for width, limit, capacity in [(0, 2, 4), (3, 2, 4), (2, 0, 4), (2, 2, 3)]:
        with pytest.raises(native.PrototypeError):
            native.fit_centers(array("d", [0, 1, 2, 3]), width, limit, 2, array("d", [0]) * capacity)
    for group in ([(1.0,), (2.0,)], ((1.0,), (2.0,))):
        packed = array("d", [0, 0])
        assert native.pack_matrix(rows=group, width=1, values=packed)
        assert packed.tolist() == [1.0, 2.0]
    assert not native.pack_matrix([(1.0,), (math.inf,)], 1, array("d", [0, 0]))
    assert not native.pack_matrix(((1.0,), (2,)), 1, array("d", [0, 0]))
    assert not native.pack_matrix(((1.0,), (2.0,)), 1, array("d", [0]))
    for value, centers in [((), ()), ((1.0, 2.0), (1.0,)), ((1.0,), ()),
                            ((float("nan"),), (0.0,)), ((0.0,), (-1.0, 1.0)),
                            ((0.0,), (1.0, math.nextafter(1.0, math.inf)))]:
        assert native.nearest(array("d", value), array("d", centers)) == -1
    assert native.nearest(array("d", (1.0, 1.0)), array("d", (0.0, 0.0, 4.0, 4.0))) == 0


def test_prototype_growth_stops_after_explaining_training_ambiguity() -> None:
    from nca.learning.projections import fit_prototype_features

    rows = [((-2.0, -2.0),), ((2.0, 2.0),), ((-2.0, 2.0),), ((2.0, -2.0),)] * 5
    labels = ["a", "a", "b", "b"] * 5

    def fit(**kwargs: Any) -> Any:
        return fit_prototype_features(Measurement(), rows, labels, max_per_category=4,
                    encoding_cost=0, **kwargs)

    features = fit(max_centroids=8, max_errors=0)
    assert [len(p.expert.centers) for p in features] == [1, 4]
    assert all(p.constructors == (p.expert.constructor,) for p in features)
    assert len(fit(max_centroids=8, max_errors=10)) == 1
    assert len(fit(max_centroids=3, max_errors=0)) == 1
    assert fit(max_centroids=1, max_errors=0) == []
    with pytest.raises(ValueError, match="nonnegative"):
        fit(max_centroids=8, max_errors=-1)
    with pytest.raises(ValueError, match="positive"):
        fit(max_centroids=0, max_errors=0)


@fitted_natively
@pytest.mark.parametrize("subclass", [False, True])
def test_bulk_projection_rows_preserve_scalar_conversion(monkeypatch: pytest.MonkeyPatch, subclass: bool) -> None:
    from nca.learning.projections import _regression_direction

    kernel = native.load("episodes")
    pack = getattr(kernel, "pack_regression_examples", None)
    if pack is None:
        pytest.skip("needs the bulk regression row encoder")
    admitted: list[bool] = []
    converted: list[float] = []

    def record(*args: object) -> bool:
        answer = bool(pack(*args))
        admitted.append(answer)
        return answer

    class Feedback:
        def __float__(self) -> float:
            converted.append(17.0)
            return 17.0

    class DerivedFeedback(float):
        def __float__(self) -> float:
            converted.append(99.0)
            return 99.0

    monkeypatch.setattr(kernel, "pack_regression_examples", record)
    rows = [(1.0, 0.0), (2.0, 1.0), (3.0, 0.0), (5.0, 3.0)]
    targets = (3.0, 7.0, 7.0, 17.0)
    expected = _regression_direction(rows, targets)
    custom = DerivedFeedback(17.0) if subclass else cast(float, Feedback())
    actual = _regression_direction(rows, (*targets[:3], custom))
    assert actual == expected
    assert expected == pytest.approx((2.0, 2.0))
    assert admitted == [True, False]
    assert converted == ([] if subclass else [17.0])
    with pytest.raises(ValueError, match="inconsistent vector dimensions"):
        _regression_direction([rows[0], rows[1][1:]], targets[:2])


@fitted_natively
def test_packed_polynomial_fit_keeps_the_exact_residual_boundary() -> None:
    import math
    from array import array
    from itertools import chain

    from nca.learning.projections import PolynomialEncoder, ProjectionEncoder, _regression_direction

    rows = [(0.123, -0.456), (0.81, 0.238), (-0.625, 0.5), (0.125, -0.75), (0.25, 0.5)]
    targets = [x * y + 0.123 for x, y in rows]
    encoder = PolynomialEncoder(Measurement(), 2, 1, max_terms=4, cost=0)
    lifted = [encoder.encode(row) for row in rows]
    slopes = _regression_direction(lifted, targets)
    projection = ProjectionEncoder(encoder, slopes, 0)
    residuals = [target - projection.project(row) for row, target in zip(lifted, targets, strict=True)]
    offset = math.fsum(residual / len(residuals) for residual in residuals)
    boundary = max(abs(residual - offset) for residual in residuals)
    packed = memoryview(array("d", chain.from_iterable(rows)))
    feedback = array("d", targets)
    assert boundary > 0
    assert encoder.fit_packed(packed, feedback, boundary) == (slopes, True)
    assert encoder.fit_packed(packed, feedback, math.nextafter(boundary, 0.0)) == (slopes, False)


@fitted_natively
def test_packed_polynomial_fit_rejects_invalid_metadata_and_observations() -> None:
    from array import array

    episodes = native.load("episodes")
    inputs = array("d", [1.0, 2.0, 3.0])
    targets = array("d", [3.0, 5.0, 7.0])
    weights = array("d", [0.0])
    for offsets, indices, tolerance in (
        ([], [], 0.0), ([0, -1], [0], 0.0), ([0, 1], [1], 0.0),
        ([0, 2], [0], 0.0), ([0, 1], [0], float("inf")),
    ):
        with pytest.raises(episodes.EpisodeError) as failure:
            episodes.fit_polynomial_projection(inputs, 1, targets, array("q", offsets),
                array("q", indices), 1e-15, tolerance, weights)
        assert failure.value.code == 1
    with pytest.raises(episodes.EpisodeError) as failure:
        episodes.fit_polynomial_projection(array("d", [1.0, float("nan"), 3.0]), 1,
            targets, array("q", [0, 1]), array("q", [0]), 1e-15, 0.0, weights)
    assert failure.value.code == 2
    assert episodes.fit_polynomial_projection(inputs, 1, targets, array("q", [0, 1]),
                array("q", [0]), 1e-15, 1e-12, weights)
    assert weights == array("d", [2.0])


@fitted_natively
def test_retained_polynomial_fit_reuses_bases_with_changed_feedback() -> None:
    from array import array
    from itertools import chain

    from nca.learning.projections import PolynomialRegressionFitting, fit_polynomial_regression_packed

    rows = [(x, y) for x in (-1.0, 0.0, 1.0) for y in (-1.0, 0.0, 1.0)]
    observations = array("d", chain.from_iterable(rows))
    initial = array("d", [2.0 * x + 3.0 for x, _ in rows])
    changed = array("d", [x * y + y - 2.0 for x, y in rows])
    source = Measurement()
    settings = dict(dimension=2, max_degree=4, max_terms=100, max_error=1e-9,
                    lifting_cost=1, projection_cost=1)
    fit = PolynomialRegressionFitting(source, **settings)
    previous = fit.fit(observations, initial)
    proposals = fit.fit(observations, changed)
    reference = fit_polynomial_regression_packed(source, observations, changed, **settings)
    assert len(previous) == 1 and len(proposals) == len(reference) == 2
    assert previous[0].expert.measurement is proposals[0].expert.measurement
    for cached, fresh in zip(proposals, reference, strict=True):
        assert cached.expert.manifest == fresh.expert.manifest
        assert cached.expert.direction == fresh.expert.direction
    with pytest.raises(ValueError, match="rectangular"):
        fit.fit(observations[1:], changed)
    assert len(fit.fit(observations, changed)) == 2


@fitted_natively
def test_native_polynomial_growth_matches_each_complete_reference_basis() -> None:
    from array import array
    from itertools import chain, product

    from nca.learning.projections import PolynomialEncoder, fit_polynomial_regression_packed

    source = Measurement()
    rows = list(product((-1.0, 0.0, 0.5, 1.0), repeat=3))
    observations = array("d", chain.from_iterable(rows))
    feedback = array("d", (2.0 + x - x * y + x * y * z for x, y, z in rows))
    settings = dict(dimension=3, max_degree=1 << 70, max_error=1e-11,
                    lifting_cost=1, projection_cost=1)
    expected = []
    for degree in range(1, 4):
        lift = PolynomialEncoder(source, 3, degree, max_terms=19, cost=1)
        direction, stop = lift.fit_packed(observations, feedback, 1e-11)
        expected.append(direction)
        assert stop == (degree == 3)
    for budget, count in ((2, 0), (18, 2), (19, 3)):
        actual = fit_polynomial_regression_packed(source, observations, feedback, max_terms=budget, **settings)
        assert [proposal.expert.direction for proposal in actual] == expected[:count]
        assert [proposal.expert.measurement.degree for proposal in actual] == list(range(1, count + 1))
    constant = array("d", [2.0] * len(rows))
    assert fit_polynomial_regression_packed(source, observations, constant, max_terms=19, **settings) == []


@fitted_natively
def test_packed_polynomial_prediction_matches_scalar_and_stages_output() -> None:
    from array import array
    from itertools import chain

    from nca.learning.projections import PolynomialEncoder

    lift = PolynomialEncoder(Measurement(), 2, 2, max_terms=5, cost=0)
    model = ProjectionEncoder(lift, (0.25, -0.5, 1.0, -2.0, 0.75), 0)
    rows = [(1.5, -0.25), (-0.0, 0.0), (5e-324, -1e-300), (2.0, 3.0)]
    source = array("d", chain.from_iterable(rows))
    expected = array("d", (model.invoke(row) for row in rows))
    output = array("d", [10.0] * len(rows))

    model.project_polynomial_packed(memoryview(source).toreadonly(), output)
    assert output.tobytes() == expected.tobytes()
    original = source.tobytes()
    with pytest.raises(ValueError, match="shares memory"):
        model.project_polynomial_packed(source, memoryview(source)[2:6])
    assert source.tobytes() == original

    for invalid in (array("d", [1.0]), array("d", [1.0, 2.0, 1e308, 0.0])):
        unchanged = array("d", [10.0, 20.0])
        with pytest.raises(ValueError, match="aligned rows and finite"):
            model.project_polynomial_packed(invalid, unchanged)
        assert unchanged == array("d", [10.0, 20.0])

    zero = ProjectionEncoder(PolynomialEncoder(Measurement(), 0, 2, max_terms=5, cost=0), (), 0)
    zero.project_polynomial_packed(array("d"), output)
    assert output == array("d", [0.0] * len(rows))
