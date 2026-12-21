"""Acquire a vector interface from examples by least squares, and apply it (§36.19).

Run with ``benchmarks/episode_cpu.py learning.acquisition:<name> --kernel
episodes --entry <entry>`` and ``PYTHONPATH`` naming the ``benchmarks``
folder. Scalar controls ``scalar_fit`` and ``scalar_packed`` use
``scalar_regression`` on 4,096 pairs, including adapter construction. The packed
``scalar_changing`` control cycles through 256 distinct offsets to charge
manifest construction even when repeated candidates share metadata.
Each vector fit maps 256 examples of eight inputs to four outputs.

``vector_fit`` (entry ``fit_affine``) fits from tuples, as
``fit_vector_affine`` is called, including validation and packing of each row.
``packed_fit`` (entry ``fit_affine``) fits the same examples packed, with an
``AffineFitting`` reused from fit to fit, as an acquisition loop proposing
candidates does; a candidate's identity digest is made only once it is read.
``applying`` (entry ``apply_affine``) maps 4,096 packed vectors a crossing
with the fitted interface. Checks compare with the map the examples were made
from.

The centered projection controls (entry ``centered_regression``) fit one output
from 4,096 examples of eight inputs, presented either as Python rows or as
packed views. Both compare the fitted slopes with the generating slopes.
"""

from __future__ import annotations

import random
from array import array
from collections.abc import Callable, Iterator, Sequence
from itertools import chain

from nca import native
from nca.abi import Contract, Manifest
from nca.episodes import Packed, PreparedGraph
from nca.learning.affine import fit_affine
from nca.learning.discovery import Proposal
from nca.learning.numeric import regression_direction_packed
from nca.learning.projections import (
    PolynomialEncoder, PolynomialRegressionFitting, ProjectionEncoder, _group_centers, _reference_centers, _regression_direction,
    fit_graph_regression_projection,
    fit_polynomial_regression_features,
    fit_polynomial_regression_packed,
)
from nca.learning.vector import AffineFitting, VectorAffineAdapter, fit_vector_affine
from nca.objects import contract_data, digest

EXAMPLES, INPUTS, OUTPUTS, APPLIED = 256, 8, 4, 4096
Checked = tuple[Callable[[], int], Callable[[], None]]


def _projection_weights(rng: random.Random) -> list[list[float]]:
    return [[rng.gauss(0.0, 1.0) for _ in range(OUTPUTS)] for _ in range(INPUTS + 1)]


def _examples(count: int) -> tuple[list[tuple[float, ...]], list[tuple[float, ...]]]:
    rng = random.Random(0)
    truth = _projection_weights(rng)
    keys = [tuple(rng.gauss(0.0, 1.0) for _ in range(INPUTS)) for _ in range(count)]
    labels = [tuple(sum(key[i] * truth[i][o] for i in range(INPUTS)) + truth[INPUTS][o] for o in range(OUTPUTS))
              for key in keys]
    return keys, labels


def _close(found: array | tuple[float, ...], wanted: list[tuple[float, ...]]) -> bool:
    return all(abs(value - target) <= 1e-9 for value, target in zip(found, chain.from_iterable(wanted), strict=True))


CONTRACT = Contract(("hypothetical-input",), "hypothetical-output")


def _prototype_fit(limit: int, packed: bool) -> Checked:
    rng = random.Random(3654)
    group = [tuple(rng.uniform(-3, 3) for _ in range(INPUTS)) for _ in range(1024)]
    expected = _reference_centers(group, limit, 3)
    kernel = native.load("prototypes")
    if kernel is None:
        raise RuntimeError("native prototype fitting required")
    fit = kernel.fit_centers
    values = array("d", chain.from_iterable(group))
    output = array("d", [0.0]) * (limit * INPUTS)
    latest: tuple[tuple[float, ...], ...] = ()
    count = 0

    def run() -> int:
        nonlocal latest, count
        if packed:
            count = fit(values, INPUTS, limit, 3, output)
        else:
            latest = _group_centers(group, limit, 3)
        return len(group)

    def check() -> None:
        if packed:
            if count != len(expected) or tuple(output[:count * INPUTS]) != tuple(chain.from_iterable(expected)):
                raise RuntimeError("packed centers differ from the independent reference")
        elif latest != expected:
            raise RuntimeError("centers differ from the independent reference")

    return run, check


def prototype_fit() -> Checked:
    return _prototype_fit(4, False)


def prototype_packed() -> Checked:
    return _prototype_fit(4, True)


def centroid_fit() -> Checked:
    return _prototype_fit(1, False)


def centroid_packed() -> Checked:
    return _prototype_fit(1, True)


def _scalar_fit(*, packed_inputs: bool, packed_targets: bool) -> Checked:
    values = tuple(float(index % 79) for index in range(4096))
    targets = tuple(2.0 * value + 1.0 for value in values)
    inputs = array("d", values) if packed_inputs else values
    outputs = array("d", targets) if packed_targets else targets
    latest = fit_affine(CONTRACT, inputs, outputs, cost=1.0)

    def run() -> int:
        nonlocal latest
        latest = fit_affine(CONTRACT, inputs, outputs, cost=1.0)
        return len(values)

    def check() -> None:
        if latest.slope != 2.0 or latest.offset != 1.0:
            raise RuntimeError("scalar regression differs from the generating map")

    return run, check


def scalar_fit() -> Checked:
    return _scalar_fit(packed_inputs=False, packed_targets=False)


def scalar_packed() -> Checked:
    return _scalar_fit(packed_inputs=True, packed_targets=True)


def scalar_mixed() -> Checked:
    """Packed features and Python feedback, charging the conversion on every call."""
    return _scalar_fit(packed_inputs=True, packed_targets=False)


def _scalar_batches(inputs: tuple[Sequence[float], ...]) -> Checked:
    outputs = tuple(tuple(2.0 * value + offset for value in column) for offset, column in enumerate(inputs))
    current = 0
    latest = fit_affine(CONTRACT, inputs[current], outputs[current], cost=1.0)

    def run() -> int:
        nonlocal current, latest
        current = (current + 1) % len(inputs)
        latest = fit_affine(CONTRACT, inputs[current], outputs[current], cost=1.0)
        return len(inputs[current])

    def check() -> None:
        if latest.slope != 2.0 or latest.offset != current:
            raise RuntimeError("scalar regression reused stale observations")

    return run, check


def scalar_feedback() -> Checked:
    base = tuple(float(index % 79) for index in range(4096))
    return _scalar_batches((base, base))


def scalar_replaced() -> Checked:
    base = tuple(float(index % 79) for index in range(4096))
    return _scalar_batches((base, tuple(reversed(base))))


def scalar_interleaved() -> Checked:
    """Alternate immutable observations with a borrowed packed column."""
    base = tuple(float(index % 79) for index in range(4096))
    return _scalar_batches((base, array("d", reversed(base))))


def scalar_rotating() -> Checked:
    """Cycle more distinct columns than fit in the input budget."""
    inputs = tuple(tuple(float((index + shift) % 79) for index in range(4096)) for shift in range(32))
    return _scalar_batches(inputs)


def scalar_changing() -> Checked:
    inputs = array("d", (float(index % 79) for index in range(4096)))
    outputs = tuple(array("d", (2.0 * value + offset for value in inputs)) for offset in range(256))
    current = 0
    latest = fit_affine(CONTRACT, inputs, outputs[current], cost=1.0)

    def run() -> int:
        nonlocal current, latest
        current = (current + 1) % len(outputs)
        latest = fit_affine(CONTRACT, inputs, outputs[current], cost=1.0)
        return len(inputs)

    def check() -> None:
        if latest.slope != 2.0 or latest.offset != current:
            raise RuntimeError("scalar regression reused a stale fit")
        expected = digest({"contract": contract_data(CONTRACT), "slope": 2.0, "offset": float(current), "cost": 1.0})
        if latest.manifest.module_id != f"learned-affine/{expected}":
            raise RuntimeError("scalar regression reused a stale identity")

    return run, check


def vector_fit() -> Checked:
    """Fit from tuples every run."""
    keys, labels = _examples(EXAMPLES)
    latest = [fit_vector_affine(CONTRACT, keys, labels, cost=1.0)]

    def run() -> int:
        latest[0] = fit_vector_affine(CONTRACT, keys, labels, cost=1.0)
        return EXAMPLES

    def check() -> None:
        if not _close(latest[0].invoke(keys[0]), labels[:1]):
            raise RuntimeError("the fitted map misses the examples it was made from")

    return run, check


def packed_fit() -> Checked:
    """Fit packed examples every run, with buffers kept from fit to fit."""
    keys, labels = _examples(EXAMPLES)
    inputs, outputs = array("d", chain.from_iterable(keys)), array("d", chain.from_iterable(labels))
    fitting = AffineFitting(EXAMPLES, INPUTS, OUTPUTS)
    latest = [fitting.fit(CONTRACT, inputs, outputs, cost=1.0)]

    def run() -> int:
        latest[0] = fitting.fit(CONTRACT, inputs, outputs, cost=1.0)
        return EXAMPLES

    def check() -> None:
        if not _close(latest[0].invoke(keys[0]), labels[:1]):
            raise RuntimeError("the fitted map misses the examples it was made from")

    return run, check


def applying() -> Checked:
    """Map 4,096 packed vectors every run with an interface fitted once."""
    keys, labels = _examples(APPLIED)
    adapter: VectorAffineAdapter = fit_vector_affine(CONTRACT, keys[:EXAMPLES], labels[:EXAMPLES], cost=1.0)
    inputs, outputs = array("d", chain.from_iterable(keys)), array("d", bytes(8 * APPLIED * OUTPUTS))

    def run() -> int:
        adapter.invoke_into(inputs, outputs, APPLIED)
        return APPLIED

    def check() -> None:
        if not _close(outputs, labels):
            raise RuntimeError("the fitted map misses vectors drawn from the same map")

    return run, check


def _centered_projection(packed: bool) -> Checked:
    keys, labels = _examples(APPLIED)
    feedback = [label[0] for label in labels]
    if packed:
        design = array("d", chain.from_iterable(keys))
        targets = array("d", feedback)

        def fit() -> tuple[float, ...]:
            return regression_direction_packed(design, targets, INPUTS)
    else:
        def fit() -> tuple[float, ...]:
            return _regression_direction(keys, feedback)

    latest = [fit()]
    truth = tuple(row[0] for row in _projection_weights(random.Random(0))[:INPUTS])

    def run() -> int:
        latest[0] = fit()
        return APPLIED

    def check() -> None:
        if not _close(latest[0], [truth]):
            raise RuntimeError("the fitted projection differs from the slopes that generated the examples")

    return run, check


def centered_projection() -> Checked:
    """Fit slopes from Python observations, including recurring packing."""
    return _centered_projection(packed=False)


def packed_projection() -> Checked:
    """Fit slopes from packed training observations."""
    return _centered_projection(packed=True)


class Measurement:
    manifest = Manifest(module_id="hypothetical-vector", version="1", contract=CONTRACT,
                        effects=frozenset(), cost=0)

    def invoke(self, row: tuple[float, ...]) -> tuple[float, ...]:
        return row


def _polynomial_examples() -> tuple[list[tuple[tuple[float, ...]]], list[float]]:
    rng = random.Random(3646)
    rows: list[tuple[tuple[float, ...]]] = [((rng.uniform(-1, 1), rng.uniform(-1, 1)),) for _ in range(APPLIED)]
    return rows, [1.7 * x * y - 0.4 * x * x + 0.2 for (x, y), in rows]


def _polynomial_growth(fit: Callable[[], list[Proposal]]) -> Checked:
    latest: list[Proposal] = []

    def run() -> int:
        nonlocal latest
        latest = fit()
        return APPLIED

    def check() -> None:
        if len(latest) != 2:
            raise RuntimeError("polynomial growth did not stop at the generating degree")
        first, second = (entry.expert for entry in latest)
        if (not isinstance(first, ProjectionEncoder) or not isinstance(second, ProjectionEncoder)
                or not isinstance(first.measurement, PolynomialEncoder)
                or not isinstance(second.measurement, PolynomialEncoder)
                or (first.measurement.degree, second.measurement.degree) != (1, 2)
                or not _close(second.direction, [(0.0, 0.0, -0.4, 1.7, 0.0)])):
            raise RuntimeError("polynomial growth did not recover the generating polynomial")

    return run, check


def polynomial_snapshots() -> Checked:
    """Fit two bases, including observation collection and proposal construction."""
    rows, feedback = _polynomial_examples()
    measurement = Measurement()

    def fit() -> list[Proposal]:
        return fit_polynomial_regression_features(measurement, rows, feedback, max_degree=5,
            max_terms=100, max_error=1e-9, lifting_cost=0, projection_cost=0, reuse_observations=True)

    return _polynomial_growth(fit)


def polynomial_packed() -> Checked:
    """Fit two bases from packed observations and construct the proposals."""
    rows, feedback = _polynomial_examples()
    inputs = array("d", chain.from_iterable(row for row, in rows))
    targets = array("d", feedback)
    measurement = Measurement()

    def fit() -> list[Proposal]:
        return fit_polynomial_regression_packed(measurement, inputs, targets, dimension=2,
            max_degree=5, max_terms=100, max_error=1e-9, lifting_cost=0, projection_cost=0)

    return _polynomial_growth(fit)


def polynomial_retained_fit() -> Checked:
    """Use the same declared basis across packed fits, constructing each new proposal."""
    rows, feedback = _polynomial_examples()
    inputs = array("d", chain.from_iterable(row for row, in rows))
    targets = array("d", feedback)
    fitting = PolynomialRegressionFitting(Measurement(), dimension=2, max_degree=5, max_terms=100,
        max_error=1e-9, lifting_cost=0, projection_cost=0)

    def fit() -> list[Proposal]:
        return fitting.fit(inputs, targets)

    return _polynomial_growth(fit)


def polynomial_prediction() -> Checked:
    """Apply a fitted polynomial projection to 4,096 source rows in one call."""
    rows, feedback = _polynomial_examples()
    inputs = array("d", chain.from_iterable(row for row, in rows))
    fitting = PolynomialRegressionFitting(Measurement(), dimension=2, max_degree=5, max_terms=100,
        max_error=1e-9, lifting_cost=0, projection_cost=0)
    model = fitting.fit(inputs, array("d", feedback))[-1].expert
    if not isinstance(model, ProjectionEncoder):
        raise RuntimeError("expected a polynomial projection")
    expected = array("d", (model.invoke(*row) for row in rows)).tobytes()
    output = array("d", [0.0]) * APPLIED

    def run() -> int:
        model.project_polynomial_packed(inputs, output)
        return APPLIED

    def check() -> None:
        if output.tobytes() != expected:
            raise RuntimeError("packed polynomial scores differ from scalar predictions")

    return run, check


class SwapMeasurement:
    manifest = Manifest(module_id="hypothetical-swap", version="1",
                        contract=Contract(("source",), "observation"), effects=frozenset(), cost=1)

    def invoke(self, row: tuple[float, float]) -> tuple[float, float]:
        left, right = row
        return right, left


class MappedSwapMeasurement(SwapMeasurement):
    manifest = Manifest(module_id="hypothetical-mapped-swap", version="1",
                        contract=Contract(("seq[input-field]",), "observation"), effects=frozenset(), cost=3)

    def invoke(self, row: tuple[float, float]) -> tuple[float, float]:
        left, right = row
        return -right, -left


def _swap_graph(row_size: int) -> tuple[SwapMeasurement, PreparedGraph]:
    import os
    from pathlib import Path

    from nca.episodes import GraphSession, PortExpert

    measurement = SwapMeasurement()
    library = PortExpert(Path(os.environ["NCA_BENCH_FP64_ROWS"]))
    session = GraphSession([(measurement, library)], ["source"], ["observation"], allow=frozenset())
    handle = session.planner.type_handle
    session.planner.run(array("q", [handle("source")]), array("q", [1, handle("observation"), 3]))
    graph = session.prepare(0, steps=APPLIED, output_type="observation", capacity=24, budget=APPLIED,
                            confidence=1., scratch=bytearray(row_size))
    return measurement, graph


def _prepare_mapped_swap_graph(payload: bytes, row_size: int) -> tuple[SwapMeasurement, PreparedGraph, Packed]:
    import os
    from pathlib import Path

    from planning import Declaration

    from nca.episodes import GraphSession, PortExpert

    source, target = "seq[input-field]", "observation"
    library = PortExpert(Path(os.environ["NCA_BENCH_FP64_MAP_ROWS"]))
    negate = Manifest(module_id="negate-field", version="1",
                      contract=Contract(("input-field",), "negative-field"), effects=frozenset(), cost=1)
    swap = Manifest(module_id="swap-fields", version="1",
                    contract=Contract(("seq[negative-field]",), target), effects=frozenset(), cost=1)
    session = GraphSession([(Declaration(negate), library), (Declaration(swap), library)],
                           [source], [target], allow=frozenset())
    handle = session.planner.type_handle
    session.planner.run(array("q", [handle(source)]), array("q", [1, handle(target), 4]))
    graph = session.prepare_graph_maps(0, steps=APPLIED, output_type=target, capacity=24,
        budget=3 * APPLIED, confidence=1., scratch=bytearray(row_size * 2), map_scratch=bytearray(16),
        map_capacity=row_size, source_capacity=row_size, leaf_capacity=8)
    inputs = Packed(payload, array("q", range(row_size, len(payload) + 1, row_size)))
    return MappedSwapMeasurement(), graph, inputs


def _prepare_projection_graph(rows: list[tuple[tuple[float, ...]]],
                              mapped: bool) -> tuple[SwapMeasurement, PreparedGraph, Packed]:
    from struct import Struct

    if mapped:
        frame = Struct("<QQdQd")
        payload = b"".join(frame.pack(2, 8, -right, 8, -left) for (left, right), in rows)
        return _prepare_mapped_swap_graph(payload, frame.size)
    layout = Struct("<dd")
    payload = b"".join(layout.pack(right, left) for (left, right), in rows)
    measurement, graph = _swap_graph(layout.size)
    return measurement, graph, Packed(payload, array("q", range(layout.size, len(payload) + 1, layout.size)))


def _graph_projection(native_decode: bool, mapped: bool = False) -> Checked:
    from struct import Struct

    from nca.learning.observations import GraphFloatRows

    rows, feedback = _polynomial_examples()
    targets = array("d", feedback)
    measurement, graph, inputs = _prepare_projection_graph(rows, mapped)
    fitting = PolynomialRegressionFitting(measurement, dimension=2, max_degree=5, max_terms=100,
        max_error=1e-9, lifting_cost=0, projection_cost=0)
    if native_decode:
        source = GraphFloatRows(graph, width=2)

        def fit() -> list[Proposal]:
            return fitting.fit_graph(source, inputs, targets)
    else:
        layout = Struct("<dd")

        def fit() -> list[Proposal]:
            result = graph.run(inputs)

            def values() -> Iterator[float]:
                for row, length in enumerate(result.lengths):
                    if length != layout.size:
                        raise RuntimeError("graph did not supply a complete observation")
                    yield from layout.unpack_from(result.storage, row * result.capacity)

            return fitting.fit(array("d", values()), targets)

    return _polynomial_growth(fit)


def _swap_examples() -> tuple[list[tuple[tuple[float, ...]]], list[float]]:
    rows, feedback = _polynomial_examples()
    return [((right, left),) for (left, right), in rows], feedback


def polynomial_graph_rows() -> Checked:
    """Include ordinary argument rows, feedback conversion and graph execution on every fit."""
    from nca.learning.observations import GraphFloatRows

    rows, feedback = _swap_examples()
    measurement, graph = _swap_graph(16)
    source = GraphFloatRows(graph, width=2)
    fitting = PolynomialRegressionFitting(measurement, dimension=2, max_degree=5, max_terms=100,
        max_error=1e-9, lifting_cost=0, projection_cost=0)
    return _polynomial_growth(lambda: fitting.fit_graph_rows(source, rows, feedback, input_width=2))


def polynomial_graph_callbacks() -> Checked:
    """Observe the same arguments through individual Python calls."""
    rows, feedback = _swap_examples()
    measurement = SwapMeasurement()
    return _polynomial_growth(lambda: fit_polynomial_regression_features(measurement, rows, feedback,
        max_degree=5, max_terms=100, max_error=1e-9, lifting_cost=0, projection_cost=0, reuse_observations=True))


def polynomial_graph() -> Checked:
    """Collect native measurements and fit them without decoding individual Python rows."""
    return _graph_projection(native_decode=True)


def polynomial_graph_reference() -> Checked:
    """Decode the same native replies row by row in Python before fitting."""
    return _graph_projection(native_decode=False)


def polynomial_mapped_graph() -> Checked:
    """Fit a polynomial from native mapped measurements."""
    return _graph_projection(native_decode=True, mapped=True)


def _centered_graph(mapped: bool) -> Checked:
    from nca.learning.observations import GraphFloatRows

    rows, _ = _polynomial_examples()
    measurement, graph, inputs = _prepare_projection_graph(rows, mapped)
    source = GraphFloatRows(graph, width=2)
    feedback = array("d", (3.0 * left - 2.0 * right + 0.75 for (left, right), in rows))
    latest: ProjectionEncoder | None = None

    def run() -> int:
        nonlocal latest
        latest = fit_graph_regression_projection(measurement, source, inputs, feedback, projection_cost=0)
        return APPLIED

    def check() -> None:
        if latest is None or not _close(latest.direction, [(3.0, -2.0)]):
            raise RuntimeError("the fitted graph projection differs from the generating slopes")

    return run, check


def centered_graph() -> Checked:
    """Fit linear slopes from a prepared graph and FP64 supervision."""
    return _centered_graph(False)


def centered_mapped_graph() -> Checked:
    """Fit linear slopes from native mapped measurements."""
    return _centered_graph(True)
