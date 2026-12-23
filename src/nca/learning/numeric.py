"""Learn a partition interface over supplied numeric measurements (§36.13)."""

import math
from array import array
from collections import Counter
from collections.abc import Callable, Hashable, Mapping, Sequence
from dataclasses import replace
from typing import Any

from nca import native
from nca.abi import Contract, Module
from nca.effects import invoke_scoped
from nca.learning.discovery import Decoded, Decoder, Proposal
from nca.objects import Constructor, canonical


SplitTieBreak = Callable[[Mapping[Hashable, int], Mapping[Hashable, int]], float]


def purity_tiebreak(left: Mapping[Hashable, int], right: Mapping[Hashable, int]) -> float:
    """Weighted child purity; labels are opaque and both children must be nonempty."""
    return float(native.required("intervals").cut_purity(array("q", left.values()), array("q", right.values())))


# The spacing of FP64 numbers at one, the relative cutoff of least squares per row or column.
_PRECISION = 2.220446049250313e-16


def least_squares(design: Sequence[Sequence[float]], targets: Sequence[Sequence[float]]) -> list[tuple[float, ...]]:
    """The solution of least norm of ``design @ solution ≈ targets``, one row for each design column.

    Both matrices are given by their rows, already finite and aligned. The episodes kernel fits it
    with Elisa Learn's Jacobi decomposition; singular values at or below the FP64 spacing at one
    times the longer side of the design, relative to the largest, count as nought, as in NumPy's
    ``lstsq`` with ``rcond=None``, so undetermined directions stay at nought.
    """
    rows, columns = len(design), len(design[0]) if design else 0
    outputs = len(targets[0]) if targets else 0
    if (len(targets) != rows or any(len(row) != columns for row in design)
            or any(len(row) != outputs for row in targets)):
        raise ValueError("least squares needs a rectangular design and one target row for each of its rows")
    if not columns:
        return []
    packed = array("d", (value for row in design for value in row))
    wanted = array("d", (value for row in targets for value in row))
    module = native.load("episodes")
    if module is None or not hasattr(module, "least_squares"):
        raise RuntimeError("least squares requires a compiled episodes extension with least_squares")
    solution = array("d", bytes(8 * columns * outputs))
    try:
        module.least_squares(packed, wanted, columns, _PRECISION * max(rows, columns), solution,
                             array("d", bytes(8 * (rows * columns + columns * columns))))
    except module.EpisodeError as error:
        raise ValueError("least-squares solver did not settle") from error
    return [tuple(solution[column * outputs:(column + 1) * outputs]) for column in range(columns)]


def regression_direction_packed(design: array | memoryview, targets: array | memoryview,
                                width: int) -> tuple[float, ...]:
    """Fit centered least-norm slopes from row-major FP64 inputs and scalar feedback."""
    if width < 1 or len(design) % width or not len(targets) or len(design) // width != len(targets):
        raise ValueError("regression fit needs rectangular inputs and one target per row")
    module = native.load("episodes")
    if module is None or not hasattr(module, "centered_regression"):
        raise RuntimeError("regression fit requires a compiled episodes extension with centered_regression")
    direction = array("d", bytes(8 * width))
    try:
        module.centered_regression(design, targets, width, _PRECISION * max(len(targets), width), direction)
    except module.EpisodeError as error:
        raise ValueError("regression fit requires finite observations and a settled, finite solution") from error
    return tuple(direction)


def _observation(value: Any) -> float:
    if type(value) is not float or not math.isfinite(value):
        raise ValueError("numeric observations must be finite floats")
    return value


def midpoint_boundary(lower: float, upper: float) -> float:
    """Finite gap midpoint, falling back to the upper edge if rounding closes it."""
    lower, upper = _observation(lower), _observation(upper)
    if not lower < upper:
        raise ValueError("boundary placement requires an increasing observed gap")
    return float(native.required("intervals").middle(lower, upper))


# What the kernel's refusals mean.
REFUSALS = {"Unmeasured": "numeric observations must be finite floats", "Unranked": "split tie score must be finite",
             "Misplaced": "placed boundary must stay inside the observed gap (lower, upper]"}


def _measured(measurement: Module, rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable]) -> array[float]:
    """What an expert measures of each row."""
    if len(rows) < 2 or len(rows) != len(labels):
        raise ValueError("partition training needs at least two aligned observations")
    contract, inputs = measurement.manifest.contract, tuple(map(tuple, rows))
    if set(map(len, inputs)) != {len(contract.slots) + len(contract.inputs)}:
        raise ValueError("rows must supply slot fillings followed by inputs")
    kernel, values = native.required("intervals"), array("d", bytes(8 * len(rows)))
    try:
        kernel.measure_cases(values, (invoke_scoped, measurement, inputs, float))
    except kernel.IntervalError as error:
        raise ValueError(REFUSALS.get(error.variant, str(error))) from None
    return values


def _fitted(values: array[float], labels: Sequence[Hashable], most: int | None,
            place: Callable[[float, float], float] | None, tie_break: SplitTieBreak | None
            ) -> tuple[tuple[float, ...], list[Hashable]]:
    """The boundaries of at most ``most`` intervals and the commonest label in each; without ``most`` of the one best cut."""
    kernel = native.required("intervals")
    numbers: dict[Hashable, int] = {}
    places, limit = array("q", bytes(8 * len(values))), min(most or 2, len(values))
    kernel.number_labels(list(labels), numbers, places)
    boundaries, rows = array("d", bytes(8 * limit)), array("q", bytes(8 * limit))
    ranking = 0 if tie_break is None else 1 if tie_break is purity_tiebreak else 2
    placing = 0 if place is None else 1 if place is midpoint_boundary else 2
    try:
        count = (kernel.fit_intervals if most else kernel.fit_cut)(
            values, places, len(numbers), ranking, placing, boundaries, rows,
            (None, None, None, float, list(numbers), Counter, tie_break, place))
    except kernel.IntervalError as error:
        raise ValueError(REFUSALS.get(error.variant, str(error))) from None
    return tuple(boundaries[:count - 1]), list(map(labels.__getitem__, rows[:count]))


class PartitionEncoder:
    """A learned threshold, with a generated source/boundary-specific interface."""

    def __init__(self, measurement: Module, boundary: float, cost: float) -> None:
        self.measurement, self.boundary = measurement, boundary
        self.constructor = Constructor("learned-numeric-partition", "1", 0,
            canonical({"source": measurement.manifest.contract.output, "boundary": boundary,
                       "meaning": "code 0 below boundary; code 1 at or above boundary"}).decode())
        self.manifest = replace(measurement.manifest,
                                module_id=f"{measurement.manifest.module_id}/partition",
                                contract=replace(measurement.manifest.contract,
                                                 output=self.constructor.type()),
                                cost=measurement.manifest.cost + cost)

    def invoke(self, *inputs: Any) -> int:
        return int(_observation(invoke_scoped(self.measurement, *inputs)) >= self.boundary)


def propose_partition(incumbent: Module, measurement: Module,
                      rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable], *,
                      encoding_cost: float, decoder_cost: float,
                      place_boundary: Callable[[float, float], float] | None = None) -> list[Proposal]:
    """Fit the empirical best observed threshold and two modal output labels.

    Use only training rows, e.g. inside discover's proposer. Labels are opaque
    hashable values; measurements are finite floats. Modal ties follow sorted
    observation order; boundary ties prefer the smallest value. Equal-valued
    observations are never split. A constant measurement yields no proposal.
    An optional placement policy chooses within the selected empty gap (§36.22),
    preserving training outcomes; the default is the upper observed edge.
    Sorting costs O(n log n); modal-count scans also depend on label cardinality.
    No persistence, calibration or unrestricted feature discovery is claimed.
    """
    _check(incumbent, measurement, encoding_cost, decoder_cost)
    return _partition(incumbent, measurement, _measured(measurement, rows, labels), labels, encoding_cost,
                      decoder_cost, place_boundary)


def _partition(incumbent: Module, measurement: Module, values: array[float], labels: Sequence[Hashable],
               encoding_cost: float, decoder_cost: float,
               place_boundary: Callable[[float, float], float] | None) -> list[Proposal]:
    """The proposal of the best cut of what was measured, if there is one."""
    boundaries, names = _fitted(values, labels, None, place_boundary, None)
    if not boundaries:
        return []
    encoder = PartitionEncoder(measurement, boundaries[0], encoding_cost)
    decoder = Decoder(Contract((encoder.constructor.type(),), incumbent.manifest.contract.output),
                      dict(enumerate(names)), names[0], decoder_cost)
    return [Proposal(Decoded(encoder, decoder, incumbent.manifest.contract), (encoder.constructor,))]


def _check(incumbent: Module, measurement: Module, encoding_cost: float, decoder_cost: float) -> None:
    if not all(math.isfinite(cost) and cost >= 0 for cost in (encoding_cost, decoder_cost)):
        raise ValueError("declared costs must be finite and nonnegative")
    contract = incumbent.manifest.contract
    if replace(measurement.manifest.contract, output=contract.output) != contract:
        raise ValueError("measurement must preserve inputs, slots and relevance")


def fit_partition_encoder(measurement: Module, rows: Sequence[tuple[Any, ...]],
                          labels: Sequence[Hashable], *, encoding_cost: float,
                          place_boundary: Callable[[float, float], float] | None = None,
                          tie_break: SplitTieBreak | None = None) -> PartitionEncoder | None:
    """Fit only the representation; labels supervise fitting without becoming an output type."""
    if not math.isfinite(encoding_cost) or encoding_cost < 0:
        raise ValueError("encoding cost must be finite and nonnegative")
    boundaries, _ = _fitted(_measured(measurement, rows, labels), labels, None, place_boundary, tie_break)
    return PartitionEncoder(measurement, boundaries[0], encoding_cost) if boundaries else None


def fit_intervals(values: array[float], labels: array[int], classes: int, starts: array[int],
                  commonest: array[int], *, purity: bool = False) -> int:
    """Refine packed observations into at most ``len(starts)`` intervals in one Elisa call (§36.14).

    ``values`` are finite and ordered and ``labels`` their label indices below ``classes``. Writes where each
    interval begins and its commonest label, and returns how many there are. ``purity`` ranks equally accurate
    cuts as ``purity_tiebreak`` does.
    """
    return int(native.required("episodes").fit_regions(values, labels, classes, purity, starts, commonest))


class RegionsEncoder:
    """Codes a learned, resource-bounded collection of scalar intervals."""

    def __init__(self, measurement: Module, boundaries: tuple[float, ...], cost: float) -> None:
        self.measurement, self.boundaries, self._edges = measurement, boundaries, array("d", boundaries)
        self.constructor = Constructor("learned-numeric-regions", "1", 0,
            canonical({"source": measurement.manifest.contract.output, "boundaries": boundaries,
                       "meaning": "code is the count of boundaries at or below the observation"}).decode())
        self.manifest = replace(measurement.manifest,
                                module_id=f"{measurement.manifest.module_id}/regions",
                                contract=replace(measurement.manifest.contract,
                                                 output=self.constructor.type()),
                                cost=measurement.manifest.cost + cost)

    def invoke(self, *inputs: Any) -> int:
        return int(native.required("intervals").interval_of(
            self._edges, _observation(invoke_scoped(self.measurement, *inputs))))


def propose_regions(incumbent: Module, measurement: Module,
                    rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable], *,
                    max_regions: int, encoding_cost: float, decoder_cost: float,
                    place_boundary: Callable[[float, float], float] | None = None,
                    tie_break: SplitTieBreak | None = None) -> list[Proposal]:
    """Greedily refine numeric intervals using training data alone (§36.14).

    Pure intervals are not split. Zero-gain refinements remain eligible, up to
    the explicit region budget. This is not a globally optimal segmentation.
    Features remain fixed; modal scan costs depend on label cardinality.
    Optional placement changes only thresholds inside empty observed gaps.
    A pure read-only histogram tie score may rank equally accurate cuts (§36.28).
    """
    if type(max_regions) is not int or max_regions < 1:
        raise ValueError("maximum regions must be a positive integer")
    _check(incumbent, measurement, encoding_cost, decoder_cost)
    boundaries, names = _fitted(_measured(measurement, rows, labels), labels, max_regions, place_boundary, tie_break)
    encoder = RegionsEncoder(measurement, boundaries, encoding_cost)
    decoder = Decoder(Contract((encoder.constructor.type(),), incumbent.manifest.contract.output),
                      dict(enumerate(names)), names[0], decoder_cost)
    return [Proposal(Decoded(encoder, decoder, incumbent.manifest.contract), (encoder.constructor,))]


def fit_regions_encoder(measurement: Module, rows: Sequence[tuple[Any, ...]],
                        labels: Sequence[Hashable], *, max_regions: int, encoding_cost: float,
                        place_boundary: Callable[[float, float], float] | None = None,
                        tie_break: SplitTieBreak | None = None) -> RegionsEncoder:
    """Fit only the bounded representation, with optional pure read-only histogram tie scores."""
    if type(max_regions) is not int or max_regions < 1:
        raise ValueError("maximum regions must be a positive integer")
    if not math.isfinite(encoding_cost) or encoding_cost < 0:
        raise ValueError("encoding cost must be finite and nonnegative")
    boundaries, _ = _fitted(_measured(measurement, rows, labels), labels, max_regions, place_boundary, tie_break)
    return RegionsEncoder(measurement, boundaries, encoding_cost)
