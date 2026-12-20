"""Supervised oblique intermediate interfaces from vector observations (§36.20)."""

import math
from array import array
from collections import Counter
from collections.abc import Callable, Hashable, Iterator, Mapping, Sequence
from dataclasses import replace
from functools import cached_property
from heapq import heappop, heappush
from itertools import combinations
from typing import TYPE_CHECKING, Any

import numpy as np

from nca.abi import Manifest, Module
from nca.effects import check_snapshot, invoke_scoped, snapshot_results
from nca.episodes import Packed
from nca.learning.discovery import Proposal
from nca.native import load
from nca.learning.numeric import (
    _PRECISION, _observation, _partition_from_ordered, propose_partition, regression_direction_packed,
)
from nca.learning.observations import GraphFloatRows
from nca.learning.polynomial import PolynomialEncoder as PolynomialEncoder
from nca.objects import Constructor, canonical
from nca.learning.vector import _vector

if TYPE_CHECKING:
    from nca.native.episodes import PolynomialGrowth


_PROTOTYPE_NATIVE = load("prototypes")


class ProjectionEncoder:
    """A supplied measurement followed by a learned finite linear projection."""

    def __init__(self, measurement: Module, direction: tuple[float, ...], cost: float) -> None:
        self.measurement, self.direction = measurement, _vector(direction)
        if not math.isfinite(cost) or cost < 0:
            raise ValueError("projection cost must be finite and nonnegative")
        # A fit may be discarded unpublished, so its identity is built on first use.
        self._identity, self._cost = tuple(direction), cost

    @cached_property
    def constructor(self) -> Constructor:
        return Constructor("learned-vector-projection", "1", 0,
            canonical({"source": self.measurement.manifest.contract.output,
                       "direction": self._identity, "meaning": "dot product with direction"}).decode())

    @cached_property
    def manifest(self) -> Manifest:
        source, output = self.measurement.manifest, self.constructor.type()
        return replace(source, module_id=f"{source.module_id}/projection/{output}",
                       contract=replace(source.contract, output=output), cost=source.cost + self._cost)

    def invoke(self, *inputs: Any) -> float:
        value = _vector(invoke_scoped(self.measurement, *inputs))
        if len(value) != len(self.direction):
            raise ValueError("projection input dimension differs from training")
        return self.project(value)

    def project(self, value: tuple[float, ...]) -> float:
        """Project an already validated immutable training observation."""
        result = math.fsum(a * b for a, b in zip(value, self.direction, strict=True))
        if not math.isfinite(result):
            raise ValueError("projection exceeds finite range")
        return result

    def project_polynomial_packed(self, observations: array | memoryview,
                                  output: array | memoryview) -> None:
        """Project packed FP64 rows from the source measurement before the lift.

        Pass disjoint input and output buffers. The native operation writes one
        score per row to the writable output buffer after the whole batch succeeds.
        """
        lift = self.measurement
        if not isinstance(lift, PolynomialEncoder):
            raise ValueError("packed polynomial projection requires a polynomial measurement")
        module = load("episodes")
        if module is None or not hasattr(module, "project_polynomial_rows"):
            raise RuntimeError("packed polynomial projection requires the compiled episodes kernel")
        offsets, indices = lift._packed_basis
        try:
            module.project_polynomial_rows(observations, lift.dimension, offsets, indices,
                                           array("d", self.direction), output)
        except module.EpisodeError as error:
            raise ValueError("polynomial projection needs aligned rows and finite products and scores") from error


def _fit_projections(measurement: Module, rows: Sequence[tuple[Any, ...]],
                     labels: Sequence[Hashable], limit: int, cost: float,
                     reuse_observations: bool
                     ) -> tuple[list[ProjectionEncoder], list[tuple[tuple[float, ...], Hashable]]]:
    if type(limit) is not int or limit < 1:
        raise ValueError("projection limit must be a positive integer")
    if len(rows) < 2 or len(rows) != len(labels):
        raise ValueError("projection fitting needs aligned observations")
    contract = measurement.manifest.contract
    if any(len(row) != len(contract.inputs) + len(contract.slots) for row in rows):
        raise ValueError("training row arity differs from contract")
    if not math.isfinite(cost) or cost < 0:
        raise ValueError("costs must be finite and nonnegative")
    if reuse_observations and (measurement.manifest.effects != frozenset() or contract.slots):
        raise ValueError("observation reuse requires known empty effects and no slots")
    centroids, observations = _centroid_training(measurement, rows, labels, reuse_observations)
    projections = []
    for index, (a, b) in enumerate(combinations(centroids, 2)):
        if index >= limit:
            break
        direction = _vector(tuple(y - x for x, y in zip(a, b, strict=True)))
        if any(direction):
            projections.append(ProjectionEncoder(measurement, direction, cost))
    return projections, observations


def _centroid_training(measurement: Module, rows: Sequence[tuple[Any, ...]],
                       labels: Sequence[Hashable], reuse_observations: bool,
                       max_groups: int | None = None,
                       centers_per_group: int | Mapping[Hashable, int] = 1,
                       refinement_steps: int = 0
                       ) -> tuple[tuple[tuple[float, ...], ...], list[tuple[tuple[float, ...], Hashable]]]:
    if len(rows) < 2 or len(rows) != len(labels):
        raise ValueError("centroid fitting needs aligned observations")
    contract = measurement.manifest.contract
    if any(len(row) != len(contract.inputs) + len(contract.slots) for row in rows):
        raise ValueError("training row arity differs from contract")
    observations = []
    groups: dict[Hashable, list[tuple[float, ...]]] = {}
    dimension = None
    for row, label in zip(rows, labels, strict=True):
        if reuse_observations:
            row = tuple(row)
            check_snapshot(measurement, contract)
        value = _vector(invoke_scoped(measurement, *row))
        if dimension is not None and len(value) != dimension:
            raise ValueError("inconsistent vector dimensions")
        dimension = len(value)
        if reuse_observations:
            observations.append((value, label))
        if label not in groups and max_groups is not None and len(groups) >= max_groups:
            raise ValueError("centroid group budget exceeded")
        groups.setdefault(label, []).append(value)
    if reuse_observations:
        check_snapshot(measurement, contract)
    centroids: list[tuple[float, ...]] = []
    for label, group in groups.items():
        limit = (centers_per_group if isinstance(centers_per_group, int)
                 else centers_per_group[label])
        fitted = _group_centers(group, limit, refinement_steps)
        if max_groups is not None and len(centroids) + len(fitted) > max_groups:
            raise ValueError("total centroid budget exceeded")
        centroids.extend(fitted)
    return tuple(centroids), observations


def _prototype_distances(value: tuple[float, ...],
                         centers: Sequence[tuple[float, ...]]) -> tuple[float, ...]:
    distances = tuple(math.dist(value, center) for center in centers)
    if any(not math.isfinite(distance) for distance in distances):
        raise ValueError("prototype distances exceed finite range")
    return distances


def _group_centers(group: Sequence[tuple[float, ...]], limit: int,
                   steps: int) -> tuple[tuple[float, ...], ...]:
    if _PROTOTYPE_NATIVE is None:
        return _reference_centers(group, limit, steps)
    width = len(group[0])
    if not width:
        return ((),)
    # The binding fills every element before the fit can read this private buffer.
    values = np.empty(len(group) * width, dtype=np.float64)
    rows = group if type(group) in (list, tuple) else tuple(group)
    if not _PROTOTYPE_NATIVE.pack_matrix(rows, width, values):
        raise ValueError("prototype fitting requires aligned finite rows")
    centers = array("d", [0.0]) * (min(len(group), limit) * width)
    try:
        count = _PROTOTYPE_NATIVE.fit_centers(values, width, limit, steps, centers)
    except _PROTOTYPE_NATIVE.PrototypeError as error:
        raise ValueError("prototype distances or means exceed finite range") from error
    if count == 1 and len(centers) == width:
        return (tuple(centers),)
    return tuple(tuple(centers[i:i + width]) for i in range(0, count * width, width))


def _reference_centers(group: Sequence[tuple[float, ...]], limit: int,
                       steps: int) -> tuple[tuple[float, ...], ...]:
    """Independent verification of first-seen seeding and refinement."""
    def mean(points: Sequence[tuple[float, ...]]) -> tuple[float, ...]:
        return _vector(tuple(math.fsum(x[i] / len(points) for x in points)
                             for i in range(len(points[0]))))

    if limit == 1:
        return (mean(group),)
    centers = [group[0]]
    while len(centers) < limit:
        nearest = [min(_prototype_distances(value, centers)) for value in group]
        index = max(range(len(group)), key=lambda i: nearest[i])
        if nearest[index] == 0:
            break
        centers.append(group[index])
    for _ in range(steps):
        assigned: list[list[tuple[float, ...]]] = [[] for _ in centers]
        for value in group:
            distances = _prototype_distances(value, centers)
            assigned[min(range(len(centers)), key=lambda i: distances[i])].append(value)
        updated = [mean(points) if points else center
                   for points, center in zip(assigned, centers, strict=True)]
        if updated == centers:
            break
        centers = updated
    return tuple(centers)


class PrototypeEncoder:
    """A typed nearest-prototype interface fitted from vector observations."""

    def __init__(self, measurement: Module, centers: tuple[tuple[float, ...], ...],
                 cost: float) -> None:
        centers = tuple(_vector(center) for center in centers)
        if not centers or any(len(c) != len(centers[0]) for c in centers):
            raise ValueError("prototype centers must be nonempty with consistent dimensions")
        if not math.isfinite(cost) or cost < 0:
            raise ValueError("prototype cost must be finite and nonnegative")
        self.measurement, self.centers = measurement, centers
        self._packed_centers = array("d", (x for center in centers for x in center))
        self.constructor = Constructor("learned-prototype-partition", "1", 0,
            canonical({"source": measurement.manifest.contract.output, "centers": centers,
                       "meaning": "nearest Euclidean center; first center breaks ties"}).decode())
        self.manifest = replace(measurement.manifest,
            module_id=f"{measurement.manifest.module_id}/prototypes/{self.constructor.ref}",
            contract=replace(measurement.manifest.contract, output=self.constructor.type()),
            cost=measurement.manifest.cost + cost)

    def invoke(self, *inputs: Any) -> int:
        value = _vector(invoke_scoped(self.measurement, *inputs))
        if len(value) != len(self.centers[0]):
            raise ValueError("prototype input dimension differs from training")
        if not value:
            return 0
        if _PROTOTYPE_NATIVE is not None:
            try:
                selected = _PROTOTYPE_NATIVE.closest(array("d", value), self._packed_centers)
            except _PROTOTYPE_NATIVE.PrototypeError as error:
                raise ValueError("prototype distances exceed finite range") from error
            if not 0 <= selected < len(self.centers):
                raise RuntimeError("native prototype evaluator returned an invalid center")
            return selected
        distances = _prototype_distances(value, self.centers)
        return min(range(len(distances)), key=lambda i: distances[i])


def fit_prototype_encoder(measurement: Module, rows: Sequence[tuple[Any, ...]],
                          labels: Sequence[Hashable], *, max_centroids: int,
                          encoding_cost: float, centers_per_category: int = 1,
                          refinement_steps: int = 3) -> PrototypeEncoder:
    """Learn a reusable vector partition from opaque categories (§36.49).

    Group order follows category occurrence; labels are not retained. Equal
    centroids share a code. A group budget fails explicitly instead of dropping
    categories. Stable observations and independent whole-task selection are
    required; centroid geometry need not separate arbitrary categories.
    Opt-in multiple centers (§36.50) use first-observation/farthest-first seeds
    and bounded within-category Lloyd steps, keeping empty-cluster centers.
    The total budget rejects overflow rather than dropping fitted modes.
    Initialization and ties follow observation order; no global optimum is claimed.
    """
    if any(type(n) is not int or n < 1 for n in (max_centroids, centers_per_category)):
        raise ValueError("centroid budgets must be positive integers")
    if type(refinement_steps) is not int or refinement_steps < 0:
        raise ValueError("refinement steps must be a nonnegative integer")
    if centers_per_category > max_centroids:
        raise ValueError("per-category budget exceeds total centroid budget")
    if not math.isfinite(encoding_cost) or encoding_cost < 0:
        raise ValueError("prototype cost must be finite and nonnegative")
    centers, _ = _centroid_training(measurement, rows, labels, False, max_centroids,
                                     centers_per_category, refinement_steps)
    return PrototypeEncoder(measurement, tuple(dict.fromkeys(centers)), encoding_cost)


def fit_projection_encoders(measurement: Module, rows: Sequence[tuple[Any, ...]],
                            labels: Sequence[Hashable], *, limit: int,
                            projection_cost: float) -> list[ProjectionEncoder]:
    """Learn scalar measurements from opaque auxiliary categories (§36.38).

    Labels need not be the task's output type. Fit on training rows only, then
    use the projections in routing or another independent acquisition step.
    Pair order follows first label occurrence; limit bounds considered pairs,
    including equal-centroid pairs which emit no direction. Stable observations
    are assumed. Each encoder exposes its generated constructor; callers must
    propagate it when retaining a decomposition. No labels or samples are kept
    in the inference object, and nonlinear distinctions may be missed entirely.
    """
    projections, _ = _fit_projections(measurement, rows, labels, limit, projection_cost, False)
    return projections


def fit_regression_projection(measurement: Module, rows: Sequence[tuple[Any, ...]],
                              feedback: Sequence[float], *,
                              projection_cost: float) -> ProjectionEncoder | None:
    """Fit a scalar measurement from continuous training feedback (§36.41).

    Center observations/feedback and solve least squares with minimum-norm
    handling of rank deficiency. Only the direction is retained; a subsequent
    head can fit an offset. Return no measurement for an exactly zero direction.
    Stable finite observations are required; floating-point conditioning and
    generalization are not proved. No task output type is assigned to feedback.
    """
    if len(rows) < 2 or len(rows) != len(feedback):
        raise ValueError("regression projection needs aligned observations")
    contract = measurement.manifest.contract
    if any(len(row) != len(contract.inputs) + len(contract.slots) for row in rows):
        raise ValueError("training row arity differs from contract")
    if not math.isfinite(projection_cost) or projection_cost < 0:
        raise ValueError("projection cost must be finite and nonnegative")
    targets = tuple(map(_observation, feedback))
    values = tuple(_vector(invoke_scoped(measurement, *row)) for row in rows)
    direction = _regression_direction(values, targets)
    return ProjectionEncoder(measurement, direction, projection_cost) if any(direction) else None


def fit_graph_regression_projection(measurement: Module, source: GraphFloatRows, inputs: Packed,
                                    feedback: array | memoryview, *,
                                    projection_cost: float) -> ProjectionEncoder | None:
    """Fit centered slopes from the prepared graph that implements the measurement.

    The fitted encoder uses the measurement for inference. A zero direction
    produces no encoder.
    """
    count = len(feedback)
    if source.contract != measurement.manifest.contract or source.steps != count or count < 2:
        raise ValueError("native graph, measurement and feedback must have matching contracts and rows")
    if not math.isfinite(projection_cost) or projection_cost < 0:
        raise ValueError("projection cost must be finite and nonnegative")
    direction = None
    if type(source) is GraphFloatRows:
        direction = source._fit_centered(inputs, feedback, _PRECISION * max(count, source.width))
    if direction is None:
        direction = regression_direction_packed(source.observe(inputs), feedback, source.width)
    return ProjectionEncoder(measurement, direction, projection_cost) if any(direction) else None


def _regression_direction(values: Sequence[tuple[float, ...]],
                          targets: Sequence[float]) -> tuple[float, ...]:
    """Fit already validated, aligned finite training snapshots."""
    width = len(values[0])
    packed = _pack_regression_examples(values, targets, width) if width else None
    if packed is not None:
        return regression_direction_packed(*packed, width)
    if any(len(value) != width for value in values):
        raise ValueError("inconsistent vector dimensions")
    if not width:
        return ()
    design = array("d", (value for row in values for value in row))
    return regression_direction_packed(design, array("d", targets), width)


def _pack_regression_examples(values: Sequence[tuple[float, ...]],
                              targets: Sequence[float], width: int) -> tuple[array, array] | None:
    """Fill unpublished columns for exact tuples and finite floats."""
    if type(values) not in (list, tuple) or type(targets) not in (list, tuple) or len(values) != len(targets):
        return None
    pack = getattr(load("episodes"), "pack_regression_examples", None)
    if pack is None:
        return None
    zero = array("d", [0.0])
    design = zero * (len(values) * width)
    feedback = zero * len(targets)
    return (design, feedback) if pack(values, targets, width, design, feedback) else None


def propose_projections(incumbent: Module, measurement: Module,
                        rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable], *,
                        limit: int, projection_cost: float, encoding_cost: float,
                        decoder_cost: float,
                        place_boundary: Callable[[float, float], float] | None = None,
                        reuse_observations: bool = False) -> list[Proposal]:
    """Fit centroid-difference projections and threshold heads on training rows only.

    Target order determines budgeted pair order. No direction is proposed for
    equal centroids. Stable observations/models and independent selection are
    required. This family can miss nonlinear distinctions entirely. Opt-in reuse
    additionally asserts determinism, requires known empty effects and no slots,
    and never retains training snapshots in the proposed inference route.
    """
    contract = incumbent.manifest.contract
    if replace(measurement.manifest.contract, output=contract.output) != contract:
        raise ValueError("measurement must preserve inputs, slots and relevance")
    if any(not math.isfinite(c) or c < 0 for c in (encoding_cost, decoder_cost)):
        raise ValueError("costs must be finite and nonnegative")
    projections, observations = _fit_projections(measurement, rows, labels, limit,
                                                 projection_cost, reuse_observations)
    proposals = []
    for projection in projections:
        if reuse_observations:
            ordered = sorted(((projection.project(value), label) for value, label in observations),
                             key=lambda item: item[0])
            fitted = _partition_from_ordered(incumbent, projection, ordered, encoding_cost,
                                             decoder_cost, place_boundary)
        else:
            fitted = propose_partition(incumbent, projection, rows, labels,
                                       encoding_cost=encoding_cost, decoder_cost=decoder_cost,
                                       place_boundary=place_boundary)
        for proposal in fitted:
            proposals.append(replace(proposal,
                                    constructors=(projection.constructor,) + proposal.constructors))
    return proposals


def propose_polynomial_partitions(incumbent: Module, measurement: Module,
                                  rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable], *,
                                  degrees: Sequence[int], max_terms: int, limit: int,
                                  lifting_cost: float, projection_cost: float,
                                  encoding_cost: float, decoder_cost: float,
                                  place_boundary: Callable[[float, float], float] | None = None,
                                  reuse_observations: bool = False) -> list[Proposal]:
    """Propose polynomial decompositions using training observations only (§36.21).

    Caller-selected degrees define the search family; each degree gets at most
    limit centroid pairs. Over-budget lifts fail explicitly, without truncating
    their basis. Invoke inside independent discovery's training callback.
    """
    contract = incumbent.manifest.contract
    if replace(measurement.manifest.contract, output=contract.output) != contract:
        raise ValueError("measurement must preserve inputs, slots and relevance")
    if len(rows) < 2 or len(rows) != len(labels):
        raise ValueError("polynomial fitting needs aligned observations")
    if any(len(row) != len(contract.inputs) + len(contract.slots) for row in rows):
        raise ValueError("training row arity differs from contract")
    if reuse_observations and (measurement.manifest.effects != frozenset()
                               or measurement.manifest.contract.slots):
        raise ValueError("observation reuse requires known empty effects and no slots")
    dimension = len(_vector(invoke_scoped(measurement, *rows[0])))
    proposals = []
    for degree in degrees:
        lift = PolynomialEncoder(measurement, dimension, degree,
                                 max_terms=max_terms, cost=lifting_cost)
        for proposal in propose_projections(incumbent, lift, rows, labels, limit=limit,
                projection_cost=projection_cost, encoding_cost=encoding_cost,
                decoder_cost=decoder_cost, place_boundary=place_boundary,
                reuse_observations=reuse_observations):
            proposals.append(replace(proposal,
                                    constructors=(lift.constructor,) + proposal.constructors))
    return proposals


def _check_polynomial_regression_settings(max_degree: int, max_terms: int, max_error: float,
                                          lifting_cost: float, projection_cost: float) -> None:
    if any(type(n) is not int or n < 1 for n in (max_degree, max_terms)):
        raise ValueError("degree and term budgets must be positive integers")
    if any(not math.isfinite(c) or c < 0 for c in (max_error, lifting_cost, projection_cost)):
        raise ValueError("error tolerance and costs must be finite and nonnegative")


class PolynomialRegressionFitting:
    """Reuse the generated polynomial bases across fits of one measurement schema."""

    def __init__(self, measurement: Module, *, dimension: int, max_degree: int,
                 max_terms: int, max_error: float, lifting_cost: float,
                 projection_cost: float) -> None:
        _check_polynomial_regression_settings(max_degree, max_terms, max_error, lifting_cost, projection_cost)
        if type(dimension) is not int or dimension < 0:
            raise ValueError("polynomial regression needs a nonnegative input dimension")
        self._measurement, self._dimension = measurement, dimension
        self._max_terms, self._max_error = max_terms, max_error
        limit = (1 << 63) - 1
        self._native_budgets = min(max_degree, limit), min(max_terms, limit)
        self._lifting_cost, self._projection_cost = lifting_cost, projection_cost
        self._bases: dict[int, PolynomialEncoder] = {}

    def fit_graph_rows(self, source: GraphFloatRows, rows: Sequence[tuple[Any, ...]],
                       feedback: Sequence[float], *, input_width: int) -> list[Proposal]:
        """Use a caller-declared deterministic graph equivalent of the retained measurement.

        Each argument row contains one tuple of input_width floats. The graph
        consumes those floats in little-endian order without a length prefix.
        """
        check_snapshot(self._measurement, source.contract)
        inputs, targets = source.pack_unary(rows, feedback, input_width=input_width)
        check_snapshot(self._measurement, source.contract)
        proposals = self.fit_graph(source, inputs, targets)
        check_snapshot(self._measurement, source.contract)
        return proposals

    def fit_graph(self, source: GraphFloatRows, inputs: Packed,
                  feedback: array | memoryview) -> list[Proposal]:
        """Fit the graph's observations using the measurement it implements."""
        if (source.contract != self._measurement.manifest.contract or source.width != self._dimension
                or source.steps != len(feedback) or len(feedback) < 2):
            raise ValueError("native graph, measurement and feedback must have matching contracts and rows")
        if (type(self) is PolynomialRegressionFitting and type(source) is GraphFloatRows
                and self._dimension <= self._max_terms):
            grown = source._grow_polynomial(inputs, feedback, *self._native_budgets, _PRECISION, self._max_error)
            if grown is not None:
                return self._proposals(grown)
        return self.fit(source.observe(inputs), feedback)

    def fit(self, observations: array | memoryview, feedback: array | memoryview) -> list[Proposal]:
        """Fit from row-major FP64 snapshots and one target per row."""
        if len(feedback) < 2 or len(observations) != len(feedback) * self._dimension:
            raise ValueError("polynomial regression needs rectangular, aligned observations")
        if not self._dimension or self._dimension > self._max_terms:
            return []
        module = load("episodes")
        if module is None or not hasattr(module, "grow_polynomial_projections"):
            raise RuntimeError("packed polynomial growth requires the compiled episodes kernel")
        try:
            grown = module.grow_polynomial_projections(observations, self._dimension, feedback,
                *self._native_budgets, _PRECISION, self._max_error)
        except module.EpisodeError as error:
            raise ValueError("polynomial fit requires aligned finite data and a settled, finite solution") from error
        return self._proposals(grown)

    def _proposals(self, grown: "PolynomialGrowth") -> list[Proposal]:
        proposals = []
        begin = 0
        for degree, end in zip(grown["degrees"], grown["ends"], strict=True):
            lift = self._bases.get(degree)
            if lift is None:
                lift = PolynomialEncoder(self._measurement, self._dimension, degree,
                    max_terms=self._max_terms, cost=self._lifting_cost)
                self._bases[degree] = lift
            direction = tuple(grown["directions"][begin:end])
            begin = end
            projection = ProjectionEncoder(lift, direction, self._projection_cost)
            proposals.append(Proposal(projection, (lift.constructor, projection.constructor)))
        return proposals


def fit_polynomial_regression_packed(measurement: Module, observations: array | memoryview,
        feedback: array | memoryview, *, dimension: int, max_degree: int,
        max_terms: int, max_error: float, lifting_cost: float,
        projection_cost: float) -> list[Proposal]:
    """Grow a polynomial projection from packed snapshots for one set of feedback."""
    fitting = PolynomialRegressionFitting(measurement, dimension=dimension, max_degree=max_degree,
        max_terms=max_terms, max_error=max_error, lifting_cost=lifting_cost, projection_cost=projection_cost)
    return fitting.fit(observations, feedback)


def _capture_polynomial_rows(observations: Iterator[Any], count: int,
                             max_terms: int, capture: Callable[..., int]) -> tuple[array, int] | None:
    """Keep the scoped callback and let Elisa consume the resulting rows."""
    def normalize(observation: Any) -> tuple[float, ...]:
        try:
            return _vector(observation)
        except StopIteration as error:
            raise RuntimeError("generator raised StopIteration") from error

    try:
        observation = next(observations)
    except StopIteration:
        raise IndexError("tuple index out of range") from None
    first = normalize(observation)
    width = len(first)
    if not width or width > max_terms:
        for observation in observations:
            normalize(observation)
        return None
    design = array("d", [0.0]) * (count * width)
    design[:width] = array("d", first)
    result = capture(observations, normalize, width, memoryview(design)[width:])
    # The binding returns the ordinal of FloatRows.CaptureStatus.
    if result == 1:
        raise ValueError("polynomial input dimension differs from training")
    if result == 2:
        raise ValueError("numeric observations must be finite floats")
    if result != 0:
        raise ValueError("polynomial regression needs rectangular, aligned observations")
    return design, width


def fit_polynomial_regression_features(measurement: Module,
        rows: Sequence[tuple[Any, ...]], feedback: Sequence[float], *, max_degree: int,
        max_terms: int, max_error: float, lifting_cost: float,
        projection_cost: float, reuse_observations: bool = False) -> list[Proposal]:
    """Grow polynomial representations while training residuals remain (§36.42).

    Fit a centered regression projection at each complete degree, retaining its
    generated lift/projection declarations. Stop after the first fitted projection
    whose affine-offset residual meets max_error, or before a degree/term limit.
    The offset is used only for training stopping; fit an actual head separately.
    No basis is partially truncated. Limits bound represented families, not all
    runtime/memory use. Constant/zero directions emit no feature and search may
    continue. Use independent whole-task selection after head acquisition; this
    training stop can miss features that generalize better at higher degrees.
    Stable measurements and finite floating-point arithmetic remain assumptions.
    Opt-in reuse asserts determinism and requires known empty effects and no
    slots (§36.43). It observes each row once and retains snapshots only for this
    training call, trading temporary memory for fewer repeated evaluations.
    """
    _check_polynomial_regression_settings(max_degree, max_terms, max_error, lifting_cost, projection_cost)
    if len(rows) < 2 or len(rows) != len(feedback):
        raise ValueError("polynomial regression needs aligned observations")
    contract = measurement.manifest.contract
    arity = len(contract.inputs) + len(contract.slots)
    if any(len(row) != arity for row in rows):
        raise ValueError("training row arity differs from contract")
    if reuse_observations and (measurement.manifest.effects != frozenset() or contract.slots):
        raise ValueError("observation reuse requires known empty effects and no slots")
    if reuse_observations:
        columns: tuple[array, array] | None
        kernel = load("episodes")
        capture = getattr(kernel, "capture_regression_examples", None)
        observations = snapshot_results(measurement, contract, rows)
        if capture is not None:
            pack = getattr(kernel, "pack_feedback", None)
            if pack is not None and type(feedback) in (tuple, list):
                packed_targets = array("d", [0.0]) * len(feedback)
                if not pack(feedback, packed_targets):
                    raise ValueError("numeric observations must be finite floats")
            else:
                packed_targets = array("d", map(_observation, feedback))
            captured = _capture_polynomial_rows(observations, len(packed_targets), max_terms, capture)
            if captured is None:
                return []
            design, dimension = captured
            columns = design, packed_targets
        else:
            targets = tuple(map(_observation, feedback))
            snapshots = tuple(_vector(observation) for observation in observations)
            dimension = len(snapshots[0])
            if not dimension or dimension > max_terms:
                return []
            columns = _pack_regression_examples(snapshots, targets, dimension)
            if columns is None:
                if any(len(snapshot) != dimension for snapshot in snapshots):
                    raise ValueError("polynomial input dimension differs from training")
                columns = array("d", (value for snapshot in snapshots for value in snapshot)), array("d", targets)
            del snapshots
        return fit_polynomial_regression_packed(measurement, *columns,
            dimension=dimension, max_degree=max_degree, max_terms=max_terms, max_error=max_error,
            lifting_cost=lifting_cost, projection_cost=projection_cost)
    targets = tuple(map(_observation, feedback))
    dimension = len(_vector(invoke_scoped(measurement, *rows[0])))
    proposals = []
    for degree in range(1, max_degree + 1):
        if math.comb(dimension + degree, degree) - 1 > max_terms:
            break
        lift = PolynomialEncoder(measurement, dimension, degree, max_terms=max_terms, cost=lifting_cost)
        projection = fit_regression_projection(lift, rows, targets, projection_cost=projection_cost)
        if projection is None:
            continue
        proposals.append(Proposal(projection, (lift.constructor, projection.constructor)))
        predictions = (invoke_scoped(projection, *row) for row in rows)
        residuals = tuple(_observation(target - prediction)
                          for target, prediction in zip(targets, predictions, strict=True))
        offset = math.fsum(residual / len(rows) for residual in residuals)
        if max(abs(_observation(residual - offset)) for residual in residuals) <= max_error:
            break
    return proposals


def fit_prototype_features(measurement: Module, rows: Sequence[tuple[Any, ...]],
        labels: Sequence[Hashable], *, max_per_category: int, max_centroids: int,
        max_errors: int, encoding_cost: float, refinement_steps: int = 3,
        allocate_by_errors: bool = False,
        max_allocation_trials: int | None = None) -> list[Proposal]:
    """Grow prototype interfaces until empirical categorical ambiguity is small (§36.52).

    By default fit allowances 1..max_per_category, scoring modal labels per code.
    Stop at the first candidate with at most max_errors training mistakes, or
    before the conservative complete allocation (categories * allowance) exceeds
    max_centroids. No category is omitted to fit a budget. Duplicate centers can
    make actual models smaller than this allocation bound. Every fitted candidate
    remains available to downstream head fitting and independent selection.
    Stable observations and hashable labels are assumed; neither monotonic score
    improvement nor useful generalization is guaranteed. Budgets limit represented
    families, not total runtime/memory. No training samples or labels are retained.
    Optional allocate_by_errors (§36.53) increments just the eligible category
    with the most remaining modal training errors, ties by first occurrence.
    It reserves the sum of per-category allowances and stops if no error-bearing
    category can grow. This local heuristic can miss indirect improvements from
    growing a category with no current errors; all candidates still need selection.
    Optional max_allocation_trials (§36.54) enables bounded alternative allocation
    search with allocate_by_errors. Children may grow currently correct categories;
    frontier order uses parent error count, then grown-category errors and stable
    insertion order. Each allocation is fitted once. The bound counts all fits,
    including identical resulting models; it does not guarantee optimal allocation.
    """
    if any(type(n) is not int or n < 1 for n in (max_per_category, max_centroids)):
        raise ValueError("prototype growth budgets must be positive integers")
    if any(type(n) is not int or n < 0 for n in (max_errors, refinement_steps)):
        raise ValueError("error and refinement budgets must be nonnegative integers")
    if max_allocation_trials is not None and (
            type(max_allocation_trials) is not int or max_allocation_trials < 1
            or not allocate_by_errors):
        raise ValueError("allocation trial budget must be positive and requires error allocation")
    if not math.isfinite(encoding_cost) or encoding_cost < 0:
        raise ValueError("prototype cost must be finite and nonnegative")
    if len(rows) < 2 or len(rows) != len(labels):
        raise ValueError("prototype growth needs aligned observations")
    contract = measurement.manifest.contract
    if any(len(row) != len(contract.inputs) + len(contract.slots) for row in rows):
        raise ValueError("training row arity differs from contract")
    allowances = dict.fromkeys(labels, 1)
    order = tuple(allowances)
    seen = {tuple(allowances.values())}
    frontier: list[tuple[int, int, int, tuple[int, ...]]] = []
    serial = 0
    proposals = []
    while max(allowances.values()) <= max_per_category and sum(allowances.values()) <= max_centroids:
        centers, _ = _centroid_training(measurement, rows, labels, False, max_centroids,
                                         allowances, refinement_steps)
        encoder = PrototypeEncoder(measurement, tuple(dict.fromkeys(centers)), encoding_cost)
        proposals.append(Proposal(encoder, (encoder.constructor,)))
        counts: dict[int, Counter[Hashable]] = {}
        codes = tuple(invoke_scoped(encoder, *row) for row in rows)
        for code, label in zip(codes, labels, strict=True):
            counts.setdefault(code, Counter())[label] += 1
        modes = {code: histogram.most_common(1)[0][0] for code, histogram in counts.items()}
        errors = Counter(label for code, label in zip(codes, labels, strict=True)
                         if modes[code] != label)
        if sum(errors.values()) <= max_errors or (max_allocation_trials is not None
                                                  and len(proposals) >= max_allocation_trials):
            break
        if max_allocation_trials is not None:
            if sum(allowances.values()) < max_centroids:
                for label in order:
                    if allowances[label] >= max_per_category:
                        continue
                    child = dict(allowances)
                    child[label] += 1
                    state = tuple(child.values())
                    if state not in seen:
                        seen.add(state)
                        serial += 1
                        heappush(frontier, (sum(errors.values()), -errors[label], serial, state))
            if not frontier:
                break
            allowances = dict(zip(order, heappop(frontier)[-1], strict=True))
        elif allocate_by_errors:
            eligible = [label for label in allowances
                        if errors[label] and allowances[label] < max_per_category]
            if not eligible:
                break
            selected = max(eligible, key=lambda label: errors[label])
            allowances[selected] += 1
        else:
            allowances = {label: count + 1 for label, count in allowances.items()}
    return proposals
