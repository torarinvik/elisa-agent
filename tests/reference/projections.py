"""Representations of vectors learned as it was done in Python, to compare the native way with (§36.20 to §36.54)."""

from __future__ import annotations

import math
from array import array
from collections import Counter
from collections.abc import Callable, Hashable, Iterable, Iterator, Mapping, Sequence
from dataclasses import replace
from functools import cached_property
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement
from operator import itemgetter
from typing import Any

from reference.numeric import partition_from_ordered, propose_partition

from nca.abi import Contract, Manifest, Module
from nca.effects import check_snapshot, invoke_scoped, invoke_snapshot
from nca.learning.discovery import Proposal
from nca.learning.numeric import regression_direction_packed
from nca.learning.projections import fit_polynomial_regression_packed
from nca.objects import Constructor, canonical


def _observation(value: Any) -> float:
    if type(value) is not float or not math.isfinite(value):
        raise ValueError("numeric observations must be finite floats")
    return value


def snapshot_results(module: Module, contract: Contract, rows: Iterable[tuple[Any, ...]]) -> Iterator[Any]:
    """What an expert without effects gives for each row, with its declaration checked before every call and at the end."""
    for row in rows:
        yield invoke_snapshot(contract, module, *row)
    check_snapshot(module, contract)


def _vector(value: Any) -> tuple[float, ...]:
    if not isinstance(value, tuple):
        raise ValueError("vector observations must be tuples of finite floats")
    return tuple(_observation(x) for x in value)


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


class PolynomialEncoder:
    """Resource-bounded nonconstant monomials, with an explicit generated interface."""

    def __init__(self, measurement: Module, dimension: int, degree: int, *,
                 max_terms: int, cost: float) -> None:
        if (type(dimension) is not int or dimension < 0 or type(degree) is not int
                or degree < 1 or type(max_terms) is not int or max_terms < 1):
            raise ValueError("invalid polynomial dimensions, degree or term budget")
        if not math.isfinite(cost) or cost < 0:
            raise ValueError("polynomial cost must be finite and nonnegative")
        if math.comb(dimension + degree, degree) - 1 > max_terms:
            raise ValueError("polynomial term budget exceeded")
        self.measurement, self.dimension, self.degree = measurement, dimension, degree
        self.constructor = Constructor("polynomial-lift", "1", 0,
            canonical({"source": measurement.manifest.contract.output,
                       "dimension": dimension, "degree": degree,
                       "meaning": "nonconstant monomials by degree then coordinate index"}).decode())
        output = self.constructor.type()
        self.manifest = replace(measurement.manifest,
            module_id=f"{measurement.manifest.module_id}/polynomial/{output}",
            contract=replace(measurement.manifest.contract, output=output),
            cost=measurement.manifest.cost + cost)

    @cached_property
    def terms(self) -> tuple[tuple[int, ...], ...]:
        powers = range(1, self.degree + 1) if self.dimension else ()
        return tuple(term for power in powers
                     for term in combinations_with_replacement(range(self.dimension), power))

    def invoke(self, *inputs: Any) -> tuple[float, ...]:
        return self.encode(invoke_scoped(self.measurement, *inputs))

    def encode(self, value: tuple[float, ...]) -> tuple[float, ...]:
        """Evaluate a training snapshot using the same validated polynomial path."""
        value = _vector(value)
        if len(value) != self.dimension:
            raise ValueError("polynomial input dimension differs from training")
        return _vector(tuple(math.prod(value[i] for i in term) for term in self.terms))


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
        # A nought loses its sign even where nothing else changes.
        settled, centers = updated == centers, updated
        if settled:
            break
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
        distances = _prototype_distances(value, self.centers)
        return min(range(len(distances)), key=lambda i: distances[i])


def fit_prototype_encoder(measurement: Module, rows: Sequence[tuple[Any, ...]],
                          labels: Sequence[Hashable], *, max_centroids: int,
                          encoding_cost: float, centers_per_category: int = 1,
                          refinement_steps: int = 3) -> PrototypeEncoder:
    """Learn a reusable vector partition from opaque categories (§36.49)."""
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
    """Learn scalar measurements from opaque auxiliary categories (§36.38)."""
    projections, _ = _fit_projections(measurement, rows, labels, limit, projection_cost, False)
    return projections


def fit_regression_projection(measurement: Module, rows: Sequence[tuple[Any, ...]],
                              feedback: Sequence[float], *,
                              projection_cost: float) -> ProjectionEncoder | None:
    """Fit a scalar measurement from continuous training feedback (§36.41)."""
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


def _regression_direction(values: Sequence[tuple[float, ...]],
                          targets: Sequence[float]) -> tuple[float, ...]:
    """Fit already validated, aligned finite training snapshots."""
    width = len(values[0])
    if any(len(value) != width for value in values):
        raise ValueError("inconsistent vector dimensions")
    if not width:
        return ()
    design = array("d", (value for row in values for value in row))
    return regression_direction_packed(design, array("d", targets), width)


def propose_projections(incumbent: Module, measurement: Module,
                        rows: Sequence[tuple[Any, ...]], labels: Sequence[Hashable], *,
                        limit: int, projection_cost: float, encoding_cost: float,
                        decoder_cost: float,
                        place_boundary: Callable[[float, float], float] | None = None,
                        reuse_observations: bool = False) -> list[Proposal]:
    """Fit centroid-difference projections and threshold heads on training rows only."""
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
            values, targets = zip(*observations, strict=True)
            ordered = sorted(zip(map(projection.project, values), targets, strict=True), key=itemgetter(0))
            fitted = partition_from_ordered(incumbent, projection, ordered, encoding_cost, decoder_cost, place_boundary)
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
    """Propose polynomial decompositions using training observations only (§36.21)."""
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


def fit_polynomial_regression_features(measurement: Module,
        rows: Sequence[tuple[Any, ...]], feedback: Sequence[float], *, max_degree: int,
        max_terms: int, max_error: float, lifting_cost: float,
        projection_cost: float, reuse_observations: bool = False) -> list[Proposal]:
    """Grow polynomial representations while training residuals remain (§36.42)."""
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
        targets = tuple(map(_observation, feedback))
        snapshots = tuple(_vector(observation) for observation in snapshot_results(measurement, contract, rows))
        dimension = len(snapshots[0])
        if not dimension or dimension > max_terms:
            return []
        if any(len(snapshot) != dimension for snapshot in snapshots):
            raise ValueError("polynomial input dimension differs from training")
        return fit_polynomial_regression_packed(measurement, array("d", (x for row in snapshots for x in row)), array("d", targets),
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
    """Grow prototype interfaces until empirical categorical ambiguity is small (§36.52)."""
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
