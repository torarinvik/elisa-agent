"""Watching, doing, and what would have been (THEORY §91).

A ``Causal`` model makes each variable from its parents and a noise of its own. ``chances`` answers what goes
with what (watching) and, given settings, what happens when variables are made so (doing). ``would_have``
answers what would have been in a case already seen: it weighs the noises by what was seen, makes the settings,
and reads the rest off the mechanisms (91.1).

``Structures`` weighs competing structures by the rows watched or made (91.2). A variable that was set says
nothing of how it is made, so rows made by doing tell apart structures that watching cannot. ``telling`` is how
much a setting's row is expected to tell about which structure holds.

Enumeration covers every choice of noise and every row, using floating-point probabilities. It suits
few variables with few values. The variables, values and mechanisms are the caller's.
"""

from __future__ import annotations

from array import array
from collections import Counter
from collections.abc import Callable, Hashable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from itertools import accumulate, combinations, product
from math import exp, fsum, isclose, isfinite, log, prod
from types import MappingProxyType

from nca import native
from nca.evidence.experiments import expected_test_gain

Variable = Hashable
Value = Hashable
Row = Mapping[Variable, Value]

# How many cases of a model's noises are made at once.
_CASES = 4096


@dataclass(frozen=True)
class Mechanism:
    """How a variable is made: from its parents' values, in order, and a noise of its own."""

    parents: tuple[Variable, ...]
    noise: Mapping[Hashable, float]
    make: Callable[[tuple[Value, ...], Hashable], Value]


@dataclass(frozen=True)
class CausalQuery:
    """Query a value under hypothetical settings, conditional on the observed world."""

    variable: Variable
    evidence: Row = field(default_factory=dict)
    observed: Row = field(default_factory=dict)
    hypothetical: Row = field(default_factory=dict)


class Causal:
    """A causal model: each variable made by its mechanism, the noises independent (91.1)."""

    def __init__(self, mechanisms: Mapping[Variable, Mechanism]) -> None:
        frozen: dict[Variable, Mechanism] = {}
        for variable, mechanism in mechanisms.items():
            if not set(mechanism.parents) <= frozen.keys():
                raise ValueError("each variable's parents must come before it")
            noise = dict(mechanism.noise)
            if not all(0 <= p <= 1 for p in noise.values()) or not isclose(fsum(noise.values()), 1.0):
                raise ValueError("noise probabilities must form a distribution")
            if len(set(mechanism.parents)) != len(mechanism.parents):
                raise ValueError("duplicate parent")
            frozen[variable] = Mechanism(tuple(mechanism.parents), MappingProxyType(noise), mechanism.make)
        self.mechanisms = MappingProxyType(frozen)

    def prepare(self, domains: Mapping[Variable, Sequence[Value]], *,
                max_cases: int = (1 << 63) - 1) -> CausalBatch:
        """Install finite local response tables for repeated native queries."""
        return CausalBatch(self.mechanisms, domains, max_cases)

    def made(self, noises: Mapping[Variable, Hashable], settings: Row | None = None) -> dict[Variable, Value]:
        """Every variable's value for a choice of noises, with the variables in ``settings`` made so."""
        if settings and not self.mechanisms.keys() >= settings.keys():
            raise ValueError("unknown intervention variable")
        values: dict[Variable, Value] = {}
        for variable, mechanism in self.mechanisms.items():
            if settings and variable in settings:
                values[variable] = settings[variable]
            else:
                values[variable] = mechanism.make(tuple(values[parent] for parent in mechanism.parents),
                                                  noises[variable])
        return values

    def cases(self) -> Iterator[tuple[float, dict[Variable, Hashable]]]:
        """Every choice of noises, with its chance."""
        return ((exp(log_mass), noises) for log_mass, noises in self._log_cases())

    def _log_cases(self) -> Iterator[tuple[float, dict[Variable, Hashable]]]:
        names = list(self.mechanisms)
        noises = [[noise for noise, chance in self.mechanisms[name].noise.items() if chance > 0] for name in names]
        chances = array("d", (chance for name in names for chance in self.mechanisms[name].noise.values() if chance > 0))
        ends, kernel, first = array("q", accumulate(map(len, noises))), native.required("judging"), 0
        while (rows := kernel.weighed_cases(ends, chances, first, _CASES))["masses"]:
            chosen = iter(rows["choices"])
            for mass in rows["masses"]:
                yield mass, {name: options[next(chosen)] for name, options in zip(names, noises, strict=True)}
            first += len(rows["masses"])

    def chances(self, variable: Variable, *, given: Row | None = None, settings: Row | None = None
                ) -> dict[Value, float]:
        """The chance of each value of ``variable`` where ``given`` is seen, with ``settings`` made so: watching
        without settings, doing with them."""
        return self._conditional(variable, given or {}, settings, settings)

    def would_have(self, variable: Variable, *, seen: Row, settings: Row) -> dict[Value, float]:
        """The chance of each value ``variable`` would have had, in the case where ``seen`` was seen, had
        ``settings`` been made so (91.1)."""
        return self._conditional(variable, seen, None, settings)

    def _conditional(self, variable: Variable, evidence: Row, observed: Row | None,
                     hypothetical: Row | None) -> dict[Value, float]:
        numbers: dict[Value, int] = {}
        found, masses = array("q"), array("d")
        for log_mass, noises in self._log_cases():
            values = self.made(noises, observed)
            if not all(values[name] == value for name, value in evidence.items()):
                continue
            asked = values if hypothetical is observed else self.made(noises, hypothetical)
            found.append(numbers.setdefault(asked[variable], len(numbers)))
            masses.append(log_mass)
        if not numbers:
            raise ValueError("evidence has no chance")
        return dict(zip(numbers, native.required("judging").value_shares(found, masses, len(numbers)), strict=True))


class CausalBatch:
    """An installed finite causal model. Settings and evidence use declared domain values."""

    def __init__(self, mechanisms: Mapping[Variable, Mechanism], domains: Mapping[Variable, Sequence[Value]],
                 max_cases: int) -> None:
        kernel = native.load("causal")
        if kernel is None:
            raise RuntimeError("installed causal models require the native causal extension")
        if not mechanisms or mechanisms.keys() != domains.keys():
            raise ValueError("require a nonempty domain for each mechanism")
        if not 1 <= max_cases < 1 << 63:
            raise ValueError("case budget must be a positive i64")
        self._kernel, self._max_cases = kernel, max_cases
        self._names = {variable: index for index, variable in enumerate(mechanisms)}
        self._values = tuple(tuple(domains[variable]) for variable in mechanisms)
        self._codes = tuple({value: index for index, value in enumerate(values)} for values in self._values)
        if any(not codes or len(codes) != len(values)
               for codes, values in zip(self._codes, self._values, strict=True)):
            raise ValueError("domains must contain distinct values and be nonempty")
        self._sizes = array("q", map(len, self._values))
        self._parents, self._parent_ends = array("q"), array("q")
        self._noise, self._noise_ends = array("d"), array("q")
        self._responses = array("q")
        for variable, mechanism in mechanisms.items():
            parent_ids = tuple(self._names[parent] for parent in mechanism.parents)
            self._parents.extend(parent_ids)
            self._parent_ends.append(len(self._parents))
            support = [(noise, probability) for noise, probability in mechanism.noise.items() if probability > 0.]
            self._noise.extend(probability for _, probability in support)
            self._noise_ends.append(len(self._noise))
            codes = self._codes[self._names[variable]]
            for row in product(*(self._values[parent] for parent in parent_ids)):
                for noise, _ in support:
                    value = mechanism.make(row, noise)
                    if value not in codes:
                        raise ValueError("mechanism returned a value outside its declared domain")
                    self._responses.append(codes[value])

    def _row(self, mapping: Row) -> list[int]:
        row = [-1] * len(self._names)
        for variable, value in mapping.items():
            if variable not in self._names:
                raise ValueError("unknown causal variable")
            column = self._names[variable]
            if value not in self._codes[column]:
                raise ValueError("value outside the declared domain")
            row[column] = self._codes[column][value]
        return row

    def encode(self, queries: Sequence[CausalQuery]) -> array[int]:
        """Pack queries as codes: each target, then its observed, evidence and hypothetical rows."""
        requests = array("q")
        for query in queries:
            if query.variable not in self._names:
                raise ValueError("unknown causal variable")
            requests.append(self._names[query.variable])
            for row in (query.observed, query.evidence, query.hypothetical):
                requests.extend(self._row(row))
        return requests

    def masses(self, requests: array[int]) -> int:
        """How many masses ``evaluate_encoded`` writes for packed ``requests``."""
        stride = 1 + 3 * len(self._names)
        if len(requests) % stride:
            raise ValueError("packed queries must be whole")
        return sum(self._sizes[requests[start]] for start in range(0, len(requests), stride))

    def evaluate_encoded(self, requests: array[int], masses: array[float]) -> None:
        """Write each query's distribution into ``masses``, one mass per value of its target in
        domain order, with -1 where the value cannot occur."""
        try:
            self._kernel.infer_into(self._sizes, self._parent_ends, self._parents, self._noise_ends,
                                    self._noise, self._responses, requests, self._max_cases, masses)
        except self._kernel.CausalError as error:
            raise _query_error(error) from error

    def evaluate(self, queries: Sequence[CausalQuery]) -> list[dict[Value, float]]:
        """Answer observational, interventional and counterfactual queries in one native call."""
        requests = self.encode(queries)
        targets = [self._names[query.variable] for query in queries]
        try:
            probabilities = iter(self._kernel.infer(self._sizes, self._parent_ends, self._parents,
                                                    self._noise_ends, self._noise, self._responses,
                                                    requests, self._max_cases))
        except self._kernel.CausalError as error:
            raise _query_error(error) from error
        results = []
        for target in targets:
            masses = (next(probabilities) for _ in self._values[target])
            results.append({value: mass for value, mass in zip(self._values[target], masses, strict=True)
                            if mass >= 0.})
        return results


def _query_error(error: Exception) -> ValueError:
    code = getattr(error, "code", 0)
    if code == 3:
        return ValueError("causal model exceeds its noise case budget")
    if code == 4:
        return ValueError("evidence has no chance")
    return ValueError(f"invalid causal model or query: {error}")


Structure = Mapping[Variable, tuple[Variable, ...]]


def _acyclic(structure: Structure) -> bool:
    remaining = set(structure)
    while remaining:
        ready = {v for v in remaining if remaining.isdisjoint(structure[v])}
        if not ready:
            return False
        remaining -= ready
    return True


def structures(variables: Sequence[Variable], most_parents: int, *,
               max_graphs: int = (1 << 63) - 1) -> list[dict[Variable, tuple[Variable, ...]]]:
    """Enumerate acyclic candidate structures in declaration order."""
    names = tuple(variables)
    if len(set(names)) != len(names) or type(most_parents) is not int or most_parents < 0:
        raise ValueError("require distinct variables and a nonnegative parent limit")
    if type(max_graphs) is not int or not 1 <= max_graphs < 1 << 63:
        raise ValueError("graph budget must be a positive i64")
    kernel = native.load("causal")
    if kernel is None:
        return _reference_structures(names, most_parents, max_graphs)
    try:
        counts_and_parents: list[int] = kernel.enumerate_structures(
            len(names), min(most_parents, len(names)), max_graphs)
    except kernel.CausalError as error:
        raise ValueError("causal graph enumeration exceeds its resource budget") from error
    records = iter(counts_and_parents)
    graphs = []
    for _ in range(next(records)):
        graph = {}
        for child in names:
            graph[child] = tuple(names[next(records)] for _ in range(next(records)))
        graphs.append(graph)
    return graphs


def _reference_structures(variables: Sequence[Variable], most_parents: int,
                          max_graphs: int) -> list[dict[Variable, tuple[Variable, ...]]]:
    choices = [[parents for size in range(min(most_parents, len(variables) - 1) + 1)
                for parents in combinations([other for other in variables if other != variable], size)]
               for variable in variables]
    found: list[dict[Variable, tuple[Variable, ...]]] = []
    for choice in product(*choices):
        structure = dict(zip(variables, choice, strict=True))
        if _acyclic(structure):
            if len(found) == max_graphs:
                raise ValueError("causal graph enumeration exceeds its resource budget")
            found.append(structure)
    return found


class Structures:
    """Competing causal structures over variables of finitely many values, weighed by the rows seen (91.2).

    Each structure gives every variable's values, for each choice of its parents' values, a Dirichlet prior of
    weight ``sample_size / (q r)`` on each of ``r`` values for ``q`` choices of parents, so that structures that
    watching cannot tell apart are given the same evidence by watched rows."""

    def __init__(self, domains: Mapping[Variable, Sequence[Value]], candidates: Sequence[Structure], *,
                 prior: Sequence[float] | None = None, sample_size: float = 1.0) -> None:
        if not candidates:
            raise ValueError("there must be at least one structure")
        self.domains = {variable: tuple(values) for variable, values in domains.items()}
        if any(not values or len(set(values)) != len(values) for values in self.domains.values()):
            raise ValueError("domains must contain distinct values and be nonempty")
        if not isfinite(sample_size) or sample_size <= 0:
            raise ValueError("sample size must be finite and positive")
        self.candidates = [{v: tuple(parents) for v, parents in c.items()} for c in candidates]
        for graph in self.candidates:
            if graph.keys() != self.domains.keys() or any(
                len(set(parents)) != len(parents) or not set(parents) <= graph.keys()
                for parents in graph.values()
            ) or not _acyclic(graph):
                raise ValueError("each structure must be a directed acyclic graph over the domains")
        weights = [1.0] * len(candidates) if prior is None else prior
        if (len(weights) != len(candidates) or not any(weights)
                or any(not isfinite(w) or w < 0 for w in weights)):
            raise ValueError("require one finite nonnegative weight per structure and positive total mass")
        self._log = [log(weight) if weight > 0.0 else float("-inf") for weight in weights]
        self.sample_size = sample_size
        self._counts: dict[tuple[Variable, tuple[Variable, ...], tuple[Value, ...]], Counter[Value]] = {}

    def prepare(self, *, max_cells: int | None = None) -> StructureBatch:
        """Snapshot graphs, current posterior and counts for native batch learning."""
        return StructureBatch(self, max_cells)

    def _alpha(self, variable: Variable, parents: tuple[Variable, ...]) -> float:
        choices = 1
        for parent in parents:
            choices *= len(self.domains[parent])
        return self.sample_size / (choices * len(self.domains[variable]))

    def predictive(self, index: int, row: Row, settings: Iterable[Variable] = ()) -> float:
        """The chance structure ``index`` gives the values of ``row`` not set, after the rows seen so far."""
        return exp(self._log_predictive(index, row, self._validate(row, settings)))

    def _validate(self, row: Row, settings: Iterable[Variable]) -> set[Variable]:
        fixed = set(settings)
        if (row.keys() != self.domains.keys() or not fixed <= row.keys()
                or any(value not in self.domains[v] for v, value in row.items())):
            raise ValueError("require a complete row of domain values and known interventions")
        return fixed

    def _log_predictive(self, index: int, row: Row, fixed: set[Variable]) -> float:
        terms = []
        for variable, parents in self.candidates[index].items():
            if variable in fixed:
                continue
            counts = self._counts.get((variable, parents, tuple(row[parent] for parent in parents)), Counter())
            alpha = self._alpha(variable, parents)
            if alpha == 0:
                raise ArithmeticError("Dirichlet concentration underflow")
            terms.append(log(counts[row[variable]] + alpha) - log(counts.total() + alpha * len(self.domains[variable])))
        return fsum(terms)

    def seen(self, row: Row, settings: Iterable[Variable] = ()) -> None:
        """Weigh the structures by a row in which the variables in ``settings`` were set, then count it."""
        fixed = self._validate(row, settings)
        self._log = [weight + self._log_predictive(index, row, fixed)
                     for index, weight in enumerate(self._log)]
        for key in {(variable, parents) for candidate in self.candidates for variable, parents in candidate.items()
                    if variable not in fixed}:
            variable, parents = key
            self._counts.setdefault((variable, parents, tuple(row[parent] for parent in parents)),
                                    Counter())[row[variable]] += 1

    def weights(self) -> list[float]:
        top = max(self._log)
        raw = [exp(value - top) for value in self._log]
        total = fsum(raw)
        return [value / total for value in raw]

    def rows(self, settings: Row) -> list[dict[Variable, Value]]:
        """Every row a setting may give: the set variables as set, the rest any of their values."""
        if any(v not in self.domains or value not in self.domains[v] for v, value in settings.items()):
            raise ValueError("intervention outside domain")
        free = [variable for variable in self.domains if variable not in settings]
        return [dict(settings) | dict(zip(free, values, strict=True))
                for values in product(*(self.domains[variable] for variable in free))]

    def telling(self, settings: Row) -> float:
        """How much a row made with ``settings`` (watching, where empty) is expected to tell, in nats, about
        which structure holds."""
        rows = self.rows(settings)
        likelihoods = [[self.predictive(index, row, settings) for row in rows]
                       for index in range(len(self.candidates))]
        return expected_test_gain(self.weights(), likelihoods,
                                  lambda belief: fsum(weight * log(weight) for weight in belief if weight > 0.0),
                                  1, 0.0)


class StructureBatch:
    """Independent native learner for a finite set of causal structures."""

    def _configure(self, domains: Mapping[Variable, Sequence[Value]], sample_size: float) -> None:
        kernel = native.load("causal")
        if kernel is None:
            raise RuntimeError("batch structure learning requires the native causal extension")
        if not domains:
            raise ValueError("native structure learning needs at least one variable")
        if not isfinite(sample_size) or sample_size <= 0:
            raise ValueError("sample size must be finite and positive")
        self._kernel = kernel
        self._names = tuple(domains)
        self._generated: object | None = None
        self._columns = {variable: index for index, variable in enumerate(self._names)}
        self._codes = {variable: {value: index for index, value in enumerate(domains[variable])}
                       for variable in self._names}
        if any(not codes or len(codes) != len(domains[variable]) for variable, codes in self._codes.items()):
            raise ValueError("domains must contain distinct values and be nonempty")
        self._sizes = array("q", (len(self._codes[variable]) for variable in self._names))
        self._sample_size = sample_size

    @classmethod
    def generate(cls, domains: Mapping[Variable, Sequence[Value]], most_parents: int, *,
                 sample_size: float = 1.0, max_graphs: int = (1 << 63) - 1,
                 max_cells: int = (1 << 60) - 1) -> StructureBatch:
        """Generate and install a uniformly weighted candidate set in Elisa."""
        if type(most_parents) is not int or most_parents < 0:
            raise ValueError("require a nonnegative parent limit")
        if type(max_graphs) is not int or not 1 <= max_graphs < 1 << 63:
            raise ValueError("graph budget must be a positive i64")
        if type(max_cells) is not int or not 1 <= max_cells < 1 << 60:
            raise ValueError("count cell budget must be between 1 and 2**60 - 1")
        learner = cls.__new__(cls)
        learner._configure(domains, sample_size)
        try:
            learner._generated = learner._kernel.generate_learner(
                learner._sizes, min(most_parents, len(domains)), max_graphs, max_cells, sample_size)
        except learner._kernel.CausalError as error:
            raise ValueError("causal graph enumeration or count cells exceed the resource budget") from error
        return learner

    def __init__(self, source: Structures, max_cells: int | None) -> None:
        self._configure(source.domains, source.sample_size)
        self._members, self._children, self._ends, self._parents = (array("q") for _ in range(4))
        self._log = array("d", source._log)
        layout: dict[tuple[Variable, tuple[Variable, ...]], tuple[int, int]] = {}
        cells = 0
        for graph in source.candidates:
            for child in self._names:
                parents = graph[child]
                family = (child, parents)
                if family not in layout:
                    layout[family] = len(layout), cells
                    self._children.append(self._columns[child])
                    self._parents.extend(self._columns[parent] for parent in parents)
                    self._ends.append(len(self._parents))
                    cells += (len(self._codes[child]) + 1) * prod(len(self._codes[parent]) for parent in parents)
                    if max_cells is not None and cells > max_cells:
                        raise ValueError("structure counts exceed the cell budget")
                self._members.append(layout[family][0])
        self._counts = array("q", [0]) * cells
        for (child, parents, parent_values), counts in source._counts.items():
            context = 0
            for parent, value in zip(parents, parent_values, strict=True):
                domain = self._codes[parent]
                context = context * len(domain) + domain[value]
            codes = self._codes[child]
            base = layout[child, parents][1] + (len(codes) + 1) * context
            for value, count in counts.items():
                self._counts[base + codes[value]] = count
            self._counts[base + len(codes)] = counts.total()

    def encode(self, observations: Iterable[tuple[Row, Iterable[Variable]]]) -> array[int]:
        """Snapshot labeled rows for repeated learning without updating any counts.

        Reuse the returned buffer only with the same variable and domain order.
        Intervened values use -1 minus their domain index.
        """
        rows = array("q")
        variables = self._codes.keys()
        domains = self._codes.items()
        for row, interventions in observations:
            if row.keys() != variables:
                raise ValueError("require a complete row of domain values and known interventions")
            start = len(rows)
            for variable, domain in domains:
                code = domain.get(row[variable])
                if code is None:
                    raise ValueError("value outside the declared domain")
                rows.append(code)
            for variable in interventions:
                column = self._columns.get(variable)
                if column is None:
                    raise ValueError("require a complete row of domain values and known interventions")
                index = start + column
                if rows[index] >= 0:
                    rows[index] = -1 - rows[index]
        return rows

    def learn(self, observations: Iterable[tuple[Row, Iterable[Variable]]]) -> list[float]:
        """Assimilate complete rows in order and return the updated posterior."""
        return self.learn_encoded(self.encode(observations))

    def learn_encoded(self, rows: Sequence[int]) -> list[float]:
        """Apply the same integer rows as apply_encoded and return the updated posterior."""
        try:
            if self._generated is not None:
                return self._kernel.update_learner(self._generated, rows)
            weights = self._kernel.learn_structures(self._sizes, self._children, self._ends, self._parents,
                                                    self._members, rows, self._sample_size, self._counts, self._log)
        except self._kernel.CausalError as error:
            raise ValueError(f"invalid structure model or exhausted counter capacity: {error}") from error
        return weights

    @property
    def candidate_count(self) -> int:
        """Number of structures represented by the posterior."""
        if self._generated is not None:
            return self._kernel.candidate_count(self._generated)
        return len(self._log)

    def apply_flagged(self, values: Sequence[int], flags: Sequence[int]) -> None:
        """Observe row-major domain indices and one intervention byte per value.

        A one marks a fixed variable, a zero an observed variable. Supply
        contiguous signed 64-bit values and unsigned bytes to avoid packing.
        """
        try:
            if self._generated is not None:
                self._kernel.observe_flagged_learner(self._generated, values, flags)
                return
            self._kernel.observe_flagged_structures(
                self._sizes, self._children, self._ends, self._parents, self._members,
                values, flags, self._sample_size, self._counts, self._log)
        except self._kernel.CausalError as error:
            raise ValueError(f"invalid structure observations or exhausted counter capacity: {error}") from error

    def apply_encoded(self, rows: Sequence[int]) -> None:
        """Update from a flat row-major integer buffer without extracting the posterior.

        Columns and value codes follow the declared domain order. A set
        variable uses the negative code `-1 - value_code`.
        """
        try:
            if self._generated is not None:
                self._kernel.observe_learner(self._generated, rows)
                return
            self._kernel.observe_structures(self._sizes, self._children, self._ends, self._parents,
                                           self._members, rows, self._sample_size, self._counts, self._log)
        except self._kernel.CausalError as error:
            raise ValueError(f"invalid structure model or exhausted counter capacity: {error}") from error

    def weights(self) -> list[float]:
        """Return the posterior after the last successful batch."""
        if self._generated is not None:
            return self._kernel.learner_posterior(self._generated)
        posterior: list[float] = self._kernel.structure_posterior(self._log)
        return posterior

    def information(self, settings: Sequence[Row], *, max_outcomes: int = (1 << 63) - 1) -> list[float]:
        """Return expected information in nats for each intervention or observation."""
        width = len(self._names)
        requests = array("q", [-1]) * (len(settings) * width)
        for index, setting in enumerate(settings):
            start = index * width
            for variable, value in setting.items():
                try:
                    requests[start + self._columns[variable]] = self._codes[variable][value]
                except KeyError as error:
                    raise ValueError("intervention outside the declared domain") from error
        if not 1 <= max_outcomes < 1 << 63:
            raise ValueError("outcome budget must be a positive i64")
        try:
            if self._generated is not None:
                return self._kernel.learner_information(self._generated, requests, max_outcomes)
            gains: list[float] = self._kernel.structure_telling(
                self._sizes, self._children, self._ends, self._parents, self._members, requests,
                self._sample_size, self._counts, self._log, max_outcomes)
        except self._kernel.CausalError as error:
            if error.code == 3:
                raise ValueError("intervention exceeds its outcome budget") from error
            raise ValueError(f"invalid structure model or intervention: {error}") from error
        return gains
