"""Learn a partition interface over supplied numeric measurements (§36.13)."""

import math
from array import array
from bisect import bisect_left, bisect_right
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
    return sum(count * count for count in left.values()) / sum(left.values()) + (
        sum(count * count for count in right.values()) / sum(right.values()))


# The most observations the kernel fits cuts for in one call (Partitions::MaxObservations).
_MAX_NATIVE_OBSERVATIONS = 1 << 26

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
    midpoint = lower / 2 + upper / 2
    return midpoint if lower < midpoint <= upper else upper


def _placed_boundary(lower: float, upper: float,
                     policy: Callable[[float, float], float] | None) -> float:
    boundary = upper if policy is None else _observation(policy(lower, upper))
    if not lower < boundary <= upper:
        raise ValueError("placed boundary must stay inside the observed gap (lower, upper]")
    return boundary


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
    ordered = _ordered(incumbent, measurement, rows, labels, encoding_cost, decoder_cost)
    return _partition_from_ordered(incumbent, measurement, ordered, encoding_cost,
                                   decoder_cost, place_boundary)


def _partition_from_ordered(incumbent: Module, measurement: Module,
                            ordered: Sequence[tuple[float, Hashable]], encoding_cost: float,
                            decoder_cost: float,
                            place_boundary: Callable[[float, float], float] | None
                            ) -> list[Proposal]:
    """Build a proposal from validated observations sorted by measured value."""
    best = _fitted_split(ordered, place_boundary)
    if best is None:
        return []
    boundary, lower_label, upper_label = best
    encoder = PartitionEncoder(measurement, boundary, encoding_cost)
    decoder = Decoder(Contract((encoder.constructor.type(),), incumbent.manifest.contract.output),
                      {0: lower_label, 1: upper_label}, lower_label, decoder_cost)
    return [Proposal(Decoded(encoder, decoder, incumbent.manifest.contract), (encoder.constructor,))]


def _ordered(incumbent: Module, measurement: Module,
             rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable],
             encoding_cost: float, decoder_cost: float) -> list[tuple[float, Hashable]]:
    if any(not math.isfinite(c) or c < 0 for c in (encoding_cost, decoder_cost)):
        raise ValueError("declared costs must be finite and nonnegative")
    contract = incumbent.manifest.contract
    if replace(measurement.manifest.contract, output=contract.output) != contract:
        raise ValueError("measurement must preserve inputs, slots and relevance")
    return _observations(measurement, rows, labels)


def _observations(measurement: Module, rows: Sequence[tuple[Any, ...]],
                  labels: Sequence[Hashable]) -> list[tuple[float, Hashable]]:
    if len(rows) < 2 or len(rows) != len(labels):
        raise ValueError("partition training needs at least two aligned observations")
    contract = measurement.manifest.contract
    if any(len(row) != len(contract.slots) + len(contract.inputs) for row in rows):
        raise ValueError("rows must supply slot fillings followed by inputs")
    return sorted(((_observation(invoke_scoped(measurement, *row)), label)
                      for row, label in zip(rows, labels, strict=True)), key=lambda item: item[0])


def _fitted_split(ordered: Sequence[tuple[float, Hashable]],
                  place_boundary: Callable[[float, float], float] | None,
                  tie_break: SplitTieBreak | None = None) -> tuple[float, Hashable, Hashable] | None:
    best, _ = _best_split(ordered, tie_break)
    if best is None:
        return None
    boundary, lower_label, upper_label = best
    if place_boundary is not None:
        lower = next(value for value, _ in reversed(ordered) if value < boundary)
        boundary = _placed_boundary(lower, boundary, place_boundary)
    return boundary, lower_label, upper_label


def fit_partition_encoder(measurement: Module, rows: Sequence[tuple[Any, ...]],
                          labels: Sequence[Hashable], *, encoding_cost: float,
                          place_boundary: Callable[[float, float], float] | None = None,
                          tie_break: SplitTieBreak | None = None) -> PartitionEncoder | None:
    """Fit only the representation; labels supervise fitting without becoming an output type."""
    if not math.isfinite(encoding_cost) or encoding_cost < 0:
        raise ValueError("encoding cost must be finite and nonnegative")
    best = _fitted_split(_observations(measurement, rows, labels), place_boundary, tie_break)
    return None if best is None else PartitionEncoder(measurement, best[0], encoding_cost)


def _packed(ordered: Sequence[tuple[float, Hashable]]) -> tuple[array[float], array[int], list[Hashable]]:
    """Ordered observations as the kernel reads them: the numbers, each label's index, and the labels."""
    index: dict[Hashable, int] = {}
    labels = array("q", [index.setdefault(label, len(index)) for _, label in ordered])
    return array("d", [value for value, _ in ordered]), labels, list(index)


def _kernel(tie_break: SplitTieBreak | None) -> Any | None:
    """The episodes kernel where it fits cuts ranked this way: by nothing more, or by ``purity_tiebreak``."""
    if tie_break is not None and tie_break is not purity_tiebreak:
        return None
    module = native.load("episodes")
    return module if module is not None and hasattr(module, "fit_regions") else None


def fit_intervals(values: array[float], labels: array[int], classes: int, starts: array[int],
                  commonest: array[int], *, purity: bool = False) -> int:
    """Refine packed observations into at most ``len(starts)`` intervals in one Elisa call (§36.14).

    ``values`` are finite and ordered and ``labels`` their label indices below ``classes``. Writes where each
    interval begins and its commonest label, and returns how many there are. ``purity`` ranks equally accurate
    cuts as ``purity_tiebreak`` does.
    """
    module = _kernel(None)
    if module is None:
        raise RuntimeError("fitting packed intervals requires a compiled episodes extension with fit_regions")
    return int(module.fit_regions(values, labels, classes, purity, starts, commonest))


def _best_split(ordered: Sequence[tuple[float, Hashable]],
                tie_break: SplitTieBreak | None = None) -> tuple[
        tuple[float, Hashable, Hashable] | None, int]:
    """The best cut, fitted in Elisa (``Partitions``) unless a caller's own tie score must be asked."""
    module = _kernel(tie_break)
    if module is None or len(ordered) > _MAX_NATIVE_OBSERVATIONS:
        return _best_split_reference(ordered, tie_break)
    values, labels, names = _packed(ordered)
    split = array("q", bytes(32))
    module.fit_split(values, labels, len(names), tie_break is not None, split)
    position, lower, upper, score = split
    return (None if position == 0 else (values[position], names[lower], names[upper])), score


def _best_split_reference(ordered: Sequence[tuple[float, Hashable]],
                          tie_break: SplitTieBreak | None = None) -> tuple[
        tuple[float, Hashable, Hashable] | None, int]:
    left: Counter[Hashable] = Counter()
    right = Counter(label for _, label in ordered)
    best: tuple[float, Hashable, Hashable] | None = None
    best_score, best_secondary = -1, 0.0
    for i in range(1, len(ordered)):
        label = ordered[i - 1][1]
        left[label] += 1
        right[label] -= 1
        if not right[label]:
            del right[label]
        if ordered[i - 1][0] == ordered[i][0]:
            continue
        lower, upper = left.most_common(1)[0], right.most_common(1)[0]
        score = lower[1] + upper[1]
        secondary = 0.0 if tie_break is None else tie_break(left, right)
        if not math.isfinite(secondary):
            raise ValueError("split tie score must be finite")
        if (score, secondary) > (best_score, best_secondary):
            best, best_score = (ordered[i][0], lower[0], upper[0]), score
            best_secondary = secondary
    return best, best_score


class RegionsEncoder:
    """Codes a learned, resource-bounded collection of scalar intervals."""

    def __init__(self, measurement: Module, boundaries: tuple[float, ...], cost: float) -> None:
        self.measurement, self.boundaries = measurement, boundaries
        self.constructor = Constructor("learned-numeric-regions", "1", 0,
            canonical({"source": measurement.manifest.contract.output, "boundaries": boundaries,
                       "meaning": "code is the count of boundaries at or below the observation"}).decode())
        self.manifest = replace(measurement.manifest,
                                module_id=f"{measurement.manifest.module_id}/regions",
                                contract=replace(measurement.manifest.contract,
                                                 output=self.constructor.type()),
                                cost=measurement.manifest.cost + cost)

    def invoke(self, *inputs: Any) -> int:
        return bisect_right(self.boundaries, _observation(invoke_scoped(self.measurement, *inputs)))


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
    ordered = _ordered(incumbent, measurement, rows, labels, encoding_cost, decoder_cost)
    boundaries, table = _region_parameters(ordered, max_regions, place_boundary, tie_break)
    encoder = RegionsEncoder(measurement, boundaries, encoding_cost)
    decoder = Decoder(Contract((encoder.constructor.type(),), incumbent.manifest.contract.output),
                      table, table[0], decoder_cost)
    return [Proposal(Decoded(encoder, decoder, incumbent.manifest.contract), (encoder.constructor,))]


def _region_parameters(ordered: Sequence[tuple[float, Hashable]], max_regions: int,
                       place_boundary: Callable[[float, float], float] | None,
                       tie_break: SplitTieBreak | None
                       ) -> tuple[tuple[float, ...], dict[int, Hashable]]:
    module = _kernel(tie_break)
    if module is not None and len(ordered) <= _MAX_NATIVE_OBSERVATIONS:
        packed, labels, names = _packed(ordered)
        limit = min(max_regions, len(ordered))
        starts, commonest = array("q", bytes(8 * limit)), array("q", bytes(8 * limit))
        count = module.fit_regions(packed, labels, len(names), tie_break is not None, starts, commonest)
        return (tuple(_placed_boundary(packed[start - 1], packed[start], place_boundary) for start in starts[1:count]),
                {index: names[commonest[index]] for index in range(count)})
    return _region_parameters_reference(ordered, max_regions, place_boundary, tie_break)


def _region_parameters_reference(ordered: Sequence[tuple[float, Hashable]], max_regions: int,
                                 place_boundary: Callable[[float, float], float] | None,
                                 tie_break: SplitTieBreak | None
                                 ) -> tuple[tuple[float, ...], dict[int, Hashable]]:
    values = [value for value, _ in ordered]
    regions = [(0, len(ordered))]
    while len(regions) < max_regions:
        chosen: tuple[int, int] | None = None
        best_gain = -1
        for index, (start, end) in enumerate(regions):
            count = Counter(label for _, label in ordered[start:end])
            if len(count) == 1:
                continue
            split, score = _best_split_reference(ordered[start:end], tie_break)
            if split is not None:
                gain = score - count.most_common(1)[0][1]
                if gain > best_gain:
                    chosen = index, bisect_left(values, split[0], start, end)
                    best_gain = gain
        if chosen is None:
            break
        index, middle = chosen
        start, end = regions[index]
        regions[index:index + 1] = [(start, middle), (middle, end)]
    boundaries = tuple(_placed_boundary(values[start - 1], values[start], place_boundary)
                       for start, _ in regions[1:])
    table = {index: Counter(label for _, label in ordered[start:end]).most_common(1)[0][0]
             for index, (start, end) in enumerate(regions)}
    return boundaries, table


def fit_regions_encoder(measurement: Module, rows: Sequence[tuple[Any, ...]],
                        labels: Sequence[Hashable], *, max_regions: int, encoding_cost: float,
                        place_boundary: Callable[[float, float], float] | None = None,
                        tie_break: SplitTieBreak | None = None) -> RegionsEncoder:
    """Fit only the bounded representation, with optional pure read-only histogram tie scores."""
    if type(max_regions) is not int or max_regions < 1:
        raise ValueError("maximum regions must be a positive integer")
    if not math.isfinite(encoding_cost) or encoding_cost < 0:
        raise ValueError("encoding cost must be finite and nonnegative")
    boundaries, _ = _region_parameters(_observations(measurement, rows, labels), max_regions,
                                       place_boundary, tie_break)
    return RegionsEncoder(measurement, boundaries, encoding_cost)
