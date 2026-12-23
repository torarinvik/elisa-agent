"""Supervised oblique intermediate interfaces from vector observations (§36.20)."""

import math
from array import array
from collections.abc import Callable, Hashable, Sequence
from dataclasses import replace
from functools import cached_property
from typing import TYPE_CHECKING, Any

from nca import native
from nca.abi import Manifest, Module
from nca.effects import check_snapshot, invoke_scoped
from nca.episodes import Packed
from nca.learning.discovery import Proposal
from nca.learning.numeric import _PRECISION, midpoint_boundary, regression_direction_packed, separated
from nca.learning.observations import GraphFloatRows
from nca.learning.observed import FLOATS, MOST, Observed, called, kept, numbers, vector
from nca.learning.polynomial import PolynomialEncoder as PolynomialEncoder
from nca.native import load
from nca.objects import Constructor, canonical

if TYPE_CHECKING:
    from nca.native.episodes import PolynomialGrowth
    from nca.native.vectors import MeasuredVectors


_UNSOLVED = "regression fit requires finite observations and a settled, finite solution"


class ProjectionEncoder:
    """A supplied measurement followed by a learned finite linear projection."""

    def __init__(self, measurement: Module, direction: tuple[float, ...], cost: float) -> None:
        self.measurement, self.direction = measurement, vector(direction)
        if not math.isfinite(cost) or cost < 0:
            raise ValueError("projection cost must be finite and nonnegative")
        self._packed, self._cost = array("d", self.direction), cost

    # A fit may be discarded unpublished, so its identity is built on first use.
    @cached_property
    def constructor(self) -> Constructor:
        return Constructor("learned-vector-projection", "1", 0,
            canonical({"source": self.measurement.manifest.contract.output,
                       "direction": self.direction, "meaning": "dot product with direction"}).decode())

    @cached_property
    def manifest(self) -> Manifest:
        source, output = self.measurement.manifest, self.constructor.type()
        return replace(source, module_id=f"{source.module_id}/projection/{output}",
                       contract=replace(source.contract, output=output), cost=source.cost + self._cost)

    def invoke(self, *inputs: Any) -> float:
        return self.project(invoke_scoped(self.measurement, *inputs))

    def project(self, value: tuple[float, ...]) -> float:
        """Project what the measurement gave for one case."""
        return called(native.required("vectors").project_vector, value, self._packed, *FLOATS,
                      Uneven="projection input dimension differs from training")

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
                                           self._packed, output)
        except module.EpisodeError as error:
            raise ValueError("polynomial projection needs aligned rows and finite products and scores") from error


def _check_measurement(incumbent: Module, measurement: Module, *costs: float) -> None:
    contract = incumbent.manifest.contract
    if replace(measurement.manifest.contract, output=contract.output) != contract:
        raise ValueError("measurement must preserve inputs, slots and relevance")
    if not all(math.isfinite(cost) and cost >= 0 for cost in costs):
        raise ValueError("costs must be finite and nonnegative")


def _check_projections(rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable], limit: int, cost: float) -> None:
    if type(limit) is not int or limit < 1:
        raise ValueError("projection limit must be a positive integer")
    if len(rows) < 2 or len(rows) != len(labels):
        raise ValueError("projection fitting needs aligned observations")
    if not math.isfinite(cost) or cost < 0:
        raise ValueError("costs must be finite and nonnegative")


def _cuts(observed: Observed, labels: Sequence[Hashable], degrees: Sequence[int], limit: int, terms: int,
          measured: "MeasuredVectors | None" = None) -> list[tuple[Any, ...]]:
    """The place of a degree, a direction, a boundary and a case with the commonest label on either side, for each cut."""
    place, found = observed.caller[-1], []
    called(native.required("vectors").cut_directions, observed.measured() if measured is None else measured, tuple(labels),
           array("q", (min(degree, MOST) for degree in degrees)), min(terms, MOST), min(limit, MOST), observed.once,
           0 if place is None else 1 if place is midpoint_boundary else 2, observed.caller, found,
           Uneven="projection input dimension differs from training", Crowded="polynomial term budget exceeded")
    return found


def _separated(incumbent: Module, projection: ProjectionEncoder, lifts: tuple[Constructor, ...], cut: Sequence[Any],
               labels: Sequence[Hashable], encoding_cost: float, decoder_cost: float) -> Proposal:
    boundary, below, above = cut
    proposal = separated(incumbent, projection, boundary, (labels[below], labels[above]), encoding_cost, decoder_cost)
    return replace(proposal, constructors=(*lifts, projection.constructor, *proposal.constructors))


def _regression(lift: PolynomialEncoder, direction: tuple[float, ...], cost: float) -> Proposal:
    projection = ProjectionEncoder(lift, direction, cost)
    return Proposal(projection, (lift.constructor, projection.constructor))


class PrototypeEncoder:
    """A typed nearest-prototype interface fitted from vector observations."""

    def __init__(self, measurement: Module, centers: tuple[tuple[float, ...], ...],
                 cost: float) -> None:
        uneven = "prototype centers must be nonempty with consistent dimensions"
        if not centers:
            raise ValueError(uneven)
        self._packed_centers = array("d", native.required("vectors").kept_numbers(kept(centers, Uneven=uneven)))
        centers = tuple(map(tuple, centers))
        if not math.isfinite(cost) or cost < 0:
            raise ValueError("prototype cost must be finite and nonnegative")
        self.measurement, self.centers = measurement, centers
        self.constructor = Constructor("learned-prototype-partition", "1", 0,
            canonical({"source": measurement.manifest.contract.output, "centers": centers,
                       "meaning": "nearest Euclidean center; first center breaks ties"}).decode())
        self.manifest = replace(measurement.manifest,
            module_id=f"{measurement.manifest.module_id}/prototypes/{self.constructor.ref}",
            contract=replace(measurement.manifest.contract, output=self.constructor.type()),
            cost=measurement.manifest.cost + cost)

    def invoke(self, *inputs: Any) -> int:
        return called(native.required("vectors").nearest_prototype, invoke_scoped(self.measurement, *inputs), self._packed_centers,
                      len(self.centers[0]), *FLOATS, Uneven="prototype input dimension differs from training",
                      Distant="prototype distances exceed finite range")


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
    if len(rows) < 2 or len(rows) != len(labels):
        raise ValueError("centroid fitting needs aligned observations")
    if len(set(labels)) > max_centroids:
        raise ValueError("centroid group budget exceeded")
    found: list[tuple[tuple[float, ...], ...]] = []
    called(native.required("vectors").fit_prototypes, Observed(measurement, rows).measured(), tuple(labels), min(max_centroids, MOST),
           min(centers_per_category, MOST), min(refinement_steps, MOST), found, Crowded="total centroid budget exceeded")
    return PrototypeEncoder(measurement, found[0], encoding_cost)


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
    _check_projections(rows, labels, limit, projection_cost)
    observed, directions = Observed(measurement, rows), []
    called(native.required("vectors").fit_directions, observed.measured(), tuple(labels), min(limit, MOST), directions)
    return [ProjectionEncoder(measurement, direction, projection_cost) for direction in directions]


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
    if not math.isfinite(projection_cost) or projection_cost < 0:
        raise ValueError("projection cost must be finite and nonnegative")
    observed, targets = Observed(measurement, rows), numbers(feedback)
    direction = tuple(called(native.required("vectors").regression_slopes, observed.measured(), targets, Infinite=_UNSOLVED, Unfitted=_UNSOLVED))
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
    _check_measurement(incumbent, measurement, encoding_cost, decoder_cost)
    _check_projections(rows, labels, limit, projection_cost)
    return [_separated(incumbent, ProjectionEncoder(measurement, direction, projection_cost), (), cut, labels, encoding_cost, decoder_cost)
            for _, direction, *cut in _cuts(Observed(measurement, rows, reuse=reuse_observations, place=place_boundary), labels, (), limit, 1)]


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
    _check_measurement(incumbent, measurement, encoding_cost, decoder_cost)
    _check_projections(rows, labels, limit, projection_cost)
    if not degrees:
        return []
    # Without reuse the first case alone tells how long vectors are, and each degree measures the cases for itself.
    observed = Observed(measurement, rows, reuse=reuse_observations, cases=None if reuse_observations else 1, place=place_boundary,
                        Uneven="polynomial input dimension differs from training")
    measured = observed.measured()
    lifts = [PolynomialEncoder(measurement, native.required("vectors").vector_width(measured), degree, max_terms=max_terms, cost=lifting_cost)
             for degree in degrees]
    return [_separated(incumbent, ProjectionEncoder(lifts[place], direction, projection_cost), (lifts[place].constructor,), cut, labels,
                       encoding_cost, decoder_cost)
            for place, direction, *cut in _cuts(observed, labels, degrees, limit, max_terms, measured)]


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
        self._native_budgets = min(max_degree, MOST), min(max_terms, MOST)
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
    # Without reuse the first case alone tells how long vectors are.
    observed = Observed(measurement, rows, reuse=reuse_observations, cases=None if reuse_observations else 1, most=max_terms,
                        Uneven="polynomial input dimension differs from training")
    targets, kernel, grown = numbers(feedback), native.required("vectors"), []
    measured = observed.measured()
    called(kernel.grow_polynomials, measured, targets, min(max_degree, MOST), min(max_terms, MOST), max_error, observed.once,
           observed.caller, grown, Uneven="polynomial input dimension differs from training", Unfitted=_UNSOLVED)
    return [_regression(PolynomialEncoder(measurement, kernel.vector_width(measured), degree, max_terms=max_terms, cost=lifting_cost),
                        direction, projection_cost) for degree, direction in grown]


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
    Each row is measured once. Hashable labels are assumed; neither monotonic score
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
    if max_centroids < len(set(labels)):
        return []
    found: list[tuple[tuple[int, ...], tuple[tuple[float, ...], ...]]] = []
    called(native.required("vectors").grow_prototypes, Observed(measurement, rows).measured(), tuple(labels),
           *(min(limit, MOST) for limit in (max_per_category, max_centroids, max_errors, refinement_steps)), allocate_by_errors,
           min(max_allocation_trials or 0, MOST), found)
    encoders = [PrototypeEncoder(measurement, centers, encoding_cost) for _, centers in found]
    return [Proposal(encoder, (encoder.constructor,)) for encoder in encoders]
