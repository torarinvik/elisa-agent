"""The causal structures over some variables as they were enumerated and weighed in Python, one row at a time with exact
sums, to compare the native ones with."""

from collections import Counter
from collections.abc import Iterable, Mapping, Sequence
from itertools import combinations, product
from math import exp, fsum, isfinite, log

from nca.evidence.causes import Row, Structure, Structures, Value, Variable
from nca.evidence.experiments import expected_test_gain


def _acyclic(structure: Structure) -> bool:
    remaining = set(structure)
    while remaining:
        ready = {v for v in remaining if remaining.isdisjoint(structure[v])}
        if not ready:
            return False
        remaining -= ready
    return True


def structures(variables: Sequence[Variable], most_parents: int,
               max_graphs: int = (1 << 63) - 1) -> list[dict[Variable, tuple[Variable, ...]]]:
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


class WeighedStructures:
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
        self.sample_size, self.prior = sample_size, weights
        self._rows: list[tuple[Row, set[Variable]]] = []
        self._counts: dict[tuple[Variable, tuple[Variable, ...], tuple[Value, ...]], Counter[Value]] = {}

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
        self._rows.append((dict(row), fixed))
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

    def native(self) -> Structures:
        """The same structures in the kernel, after the same rows."""
        made = Structures(self.domains, self.candidates, prior=self.prior, sample_size=self.sample_size)
        for row, settings in self._rows:
            made.seen(row, settings)
        return made
