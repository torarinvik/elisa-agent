"""Typed, proposal-only witness specifications for composition search.

Witnesses are supplied by expert packages. Their suggestions are not
certificates: callers must validate candidate routes on independent cases.
"""

from array import array
from collections.abc import Callable, Generator, Iterable, Iterator, Sequence
from dataclasses import dataclass, field
from itertools import accumulate, chain, product
from math import isfinite
from pathlib import Path
from typing import Any

from nca import native
from nca.abi import (Binding, Contract, Manifest, Message, Module, Term, TypeId, canonical_type,
                     format_type, match_type, parse_type, type_variables)
from nca.objects import loaders
from nca.planner import Apply, Given, Plan, uses
from nca.router import infer
from nca.runtime import BudgetExceeded, UnresolvedRequest, execute
from nca.workspace import Workspace


@dataclass(frozen=True)
class Example:
    """One desired output on an ordered tuple of inputs."""

    inputs: tuple[Any, ...]
    output: Any


@dataclass(frozen=True)
class Specification:
    """A ground route goal and the examples it should satisfy."""

    contract: Contract
    examples: tuple[Example, ...]
    required: frozenset[int] = frozenset()

    def __post_init__(self) -> None:
        if self.contract.slots or self.contract.variables:
            raise ValueError("witness goals must be ground and slot-free")
        if any(len(example.inputs) != len(self.contract.inputs) for example in self.examples):
            raise ValueError("witness examples must match their input scope")
        if (not isinstance(self.required, frozenset) or
                any(type(index) is not int or not 0 <= index < len(self.contract.inputs) for index in self.required)):
            raise ValueError("required positions must be in the input scope")


@dataclass(frozen=True)
class Request:
    """A target plus an instantiated expert contract and optional argument values.

    Each arguments row contains that expert's ordinary input values for the
    corresponding target example. The rows are proposals, not observations
    of hidden intermediate labels. ``agree`` is the caller's declared output
    comparison and does not establish equivalence for internal representations.
    """

    target: Specification
    expert: Contract
    arguments: tuple[tuple[Any, ...], ...] | None = None
    agree: Callable[[Any, Any], bool] = lambda left, right: bool(left == right)

    def __post_init__(self) -> None:
        if self.expert.variables or self.expert.output != self.target.contract.output:
            raise ValueError("expert must be ground and produce the target type")
        if self.arguments is not None and (len(self.arguments) != len(self.target.examples)
                or any(len(row) != len(self.expert.inputs) for row in self.arguments)):
            raise ValueError("argument proposals must match examples and expert inputs")


@dataclass(frozen=True)
class Decomposition:
    """Subgoals for ordinary inputs and higher-order slots, in contract order."""

    inputs: tuple[Specification, ...]
    slots: tuple[Specification, ...]


@dataclass(frozen=True)
class Need:
    """A witness request for final answers on ordered task inputs."""

    inputs: tuple[tuple[Any, ...], ...]


@dataclass(frozen=True)
class Progress:
    """A cooperative provider checkpoint that is not a decomposition."""


@dataclass
class QuerySession:
    """Budget and account for proposal labels from a caller-supplied oracle.

    This oracle must be separate from every fresh certification stream. Only
    the original task goal can use it; nested subgoal queries are refused.
    A denied batch returns ``None`` without calling the oracle. Calls are
    charged before execution, including calls that raise. The oracle must be
    deterministic: an input answered before is answered from the session's
    record without another call or label. Inputs without a safe value key are
    always asked.
    """

    oracle: Callable[[tuple[Any, ...]], Any]
    limit: int
    labels: int = 0
    target: Specification | None = None
    reserved: int = 0
    answered: dict[tuple[Any, ...], Any] = field(default_factory=dict, repr=False)

    def __post_init__(self) -> None:
        if type(self.limit) is not int or self.limit < 0 or self.labels != 0 or self.reserved != 0:
            raise ValueError("query limit must be nonnegative and accounting must be fresh")

    def bind(self, target: Specification) -> None:
        """Fix the original task goal before nested subgoals are searched."""
        if self.target is not None and self.target is not target:
            raise ValueError("query session is bound to a different task goal")
        self.target = target

    def ask(self, need: Need, target: Specification) -> tuple[Any, ...] | None:
        steps = self.ask_steps(need, target)
        while True:
            try:
                next(steps)
            except StopIteration as done:
                return done.value

    def ask_steps(self, need: Need, target: Specification) -> Generator[None, None, tuple[Any, ...] | None]:
        """Reserve a whole batch and issue at most one oracle call per step."""
        if self.target is not None and self.target is not target:
            return None
        self.bind(target)
        if any(len(inputs) != len(target.contract.inputs) for inputs in need.inputs):
            raise ValueError("query inputs must match the task scope")
        keys = []
        for inputs in need.inputs:
            try:
                keys.append(_value_key(inputs))
            except (TypeError, RecursionError):
                keys.append(None)
        new = [key is None or key not in self.answered for key in keys]
        new = [fresh and (key is None or key not in keys[:index])
               for index, (fresh, key) in enumerate(zip(new, keys, strict=True))]
        if sum(new) > self.limit - self.labels - self.reserved:
            return None
        self.reserved += sum(new)
        answers = []
        remaining = sum(new)
        try:
            for inputs, key, fresh in zip(need.inputs, keys, new, strict=True):
                if not fresh:
                    answers.append(self.answered[key] if key in self.answered
                                   else answers[keys.index(key)])
                    continue
                self.reserved -= 1
                remaining -= 1
                self.labels += 1
                answer = self.oracle(inputs)
                if key is not None:
                    self.answered[key] = answer
                answers.append(answer)
                yield None
            return tuple(answers)
        finally:
            self.reserved -= remaining


@dataclass
class SearchStats:
    """Work charged by witness search, excluding caller-owned callbacks."""

    expansions: int = 0
    evaluations: int = 0
    path: tuple[str, ...] = ()


def decomposition_steps(manifest: Manifest, request: Request,
                        queries: QuerySession | None = None) -> Iterator[Decomposition | None]:
    """Call a declared witness and reject suggestions with mismatched scopes.

    Missing witnesses yield no suggestions, allowing a search to fall back to
    enumeration. Semantic soundness of suggestions is a witness obligation;
    the function neither evaluates nor admits a resulting route.
    """
    if manifest.witness is None:
        return
    pattern = manifest.contract
    expert = request.expert
    if (len(pattern.inputs) != len(expert.inputs) or len(pattern.slots) != len(expert.slots)
            or any(len(a[0]) != len(b[0]) for a, b in zip(pattern.slots, expert.slots, strict=True))):
        raise ValueError("expert contract is not an instance of the manifest")
    patterns = (*pattern.inputs, pattern.output,
                *(typ for inputs, output in pattern.slots for typ in (*inputs, output)))
    ground = (*expert.inputs, expert.output,
              *(typ for inputs, output in expert.slots for typ in (*inputs, output)))
    binding: dict[str, Term] = {}
    if (not all(match_type(parse_type(left), parse_type(right), binding)
                for left, right in zip(patterns, ground, strict=True))
            or pattern.instance(tuple(sorted((name, format_type(value)) for name, value in binding.items()))) != expert):
        raise ValueError("expert contract is not an instance of the manifest")
    provider = loaders.resolve(manifest.witness)
    source = iter(provider(request))
    pending: Any = None
    sending = False
    denied = False
    while True:
        try:
            if sending:
                send = getattr(source, "send", None)
                if send is None:
                    raise TypeError("a querying witness must support response delivery")
                candidate = send(pending)
                sending = False
            else:
                candidate = next(source)
        except StopIteration:
            return
        if isinstance(candidate, Need):
            if not candidate.inputs:
                raise ValueError("witness query must contain at least one input")
            if denied:
                return
            if queries is None:
                pending = None
                yield None
            else:
                pending = yield from queries.ask_steps(candidate, request.target)
            denied = pending is None
            sending = True
            continue
        if isinstance(candidate, Progress):
            yield None
            continue
        if not isinstance(candidate, Decomposition):
            raise TypeError("witness must return Decomposition values")
        expected_inputs = tuple(Contract(request.target.contract.inputs, typ)
                                for typ in request.expert.inputs)
        expected_slots = tuple(Contract(inputs, output) for inputs, output in request.expert.slots)
        if (tuple(goal.contract for goal in candidate.inputs) != expected_inputs
                or tuple(goal.contract for goal in candidate.slots) != expected_slots):
            raise ValueError("witness subgoals do not match the expert's contract")
        if any(goal.required for goal in candidate.slots):
            raise ValueError("witness slots cannot require parameter positions")
        yield candidate


def decompositions(manifest: Manifest, request: Request,
                   queries: QuerySession | None = None) -> Iterator[Decomposition]:
    """Return decompositions while consuming cooperative progress events."""
    for candidate in decomposition_steps(manifest, request, queries):
        if candidate is not None:
            yield candidate


def _value_key(value: Any) -> tuple[Any, ...]:
    """Preserve scalar and container types; refuse values without a safe key."""
    if type(value) in (type(None), bool, int, str, bytes):
        return (type(value).__name__, value)
    if type(value) is float:
        if not isfinite(value):
            raise TypeError("nonfinite float is not safely memoizable")
        return ("float", value.hex())
    if type(value) in (tuple, list):
        return (type(value).__name__, tuple(_value_key(item) for item in value))
    if type(value) is dict and all(type(key) is str for key in value):
        return ("dict", tuple((key, _value_key(value[key])) for key in sorted(value)))
    raise TypeError("value is not safely memoizable")


def propose(modules: Sequence[Module], target: Specification, *, types: Sequence[TypeId],
            depth: int, expansions: int, execution_budget: int,
            fallback: Callable[[Specification, int], Plan | None],
            hints: Callable[[Module, Contract, Specification], Iterable[tuple[tuple[Any, ...], ...]]] | None = None,
            stats: SearchStats | None = None,
            queries: QuerySession | None = None,
            charge: Callable[[], bool] | None = None,
            agree: Callable[[Any, Any], bool] = lambda left, right: bool(left == right)) -> Plan | None:
    """Search witness subgoals, then use a caller-supplied enumeration fallback.

    The bounds limit recursive goal visits, grounded expert instances, witness
    suggestions and per-example execution, not work inside a witness, hint
    provider, or fallback; those callbacks must enforce their own limits.
    Memoization assumes fixed, deterministic callbacks.
    Every returned route is type-checked and checked on the goal's examples;
    this is proposal search and never a fresh-case certificate.
    """
    if any(type(n) is not int or n < 1 for n in (depth, expansions, execution_budget)):
        raise ValueError("search budgets must be positive integers")
    universe = tuple(dict.fromkeys(types))
    if not universe or any(canonical_type(typ) != typ or type_variables(parse_type(typ)) for typ in universe):
        raise ValueError("type universe must contain canonical ground types")
    if any(module.manifest.effects != frozenset() for module in modules):
        raise ValueError("witness search requires experts declaring pure effects")
    if queries is not None:
        queries.bind(target)
    stats = stats if stats is not None else SearchStats()
    if stats.expansions or stats.evaluations:
        raise ValueError("search statistics must be fresh")
    memo: dict[tuple[Any, ...], Plan] = {}
    active: set[tuple[Any, ...]] = set()
    remaining = expansions

    def spend() -> bool:
        nonlocal remaining
        if remaining <= 0:
            return False
        if charge is not None and not charge():
            return False
        remaining -= 1
        stats.expansions += 1
        return True

    def valid(goal: Specification, route: Plan) -> bool:
        if (infer(modules, goal.contract.inputs, route) != goal.contract.output
                or not goal.required <= uses(route, goal.contract.inputs)):
            return False
        for index, example in enumerate(goal.examples):
            messages = tuple(Message(typ, value, "witness-input", message_id=f"{index}:{position}")
                             for position, (typ, value) in enumerate(zip(
                                 goal.contract.inputs, example.inputs, strict=True)))
            workspace = Workspace()
            try:
                if charge is not None and not charge():
                    return False
                stats.evaluations += 1
                result = execute(route, messages, workspace, execution_budget).payload
                if not agree(result, example.output):
                    return False
            except (BudgetExceeded, UnresolvedRequest, ValueError, TypeError, IndexError, KeyError):
                return False
        return True

    def solve(goal: Specification, fuel: int) -> Plan | None:
        previous = stats.path
        try:
            return solve_scoped(goal, fuel)
        finally:
            stats.path = previous

    def solve_scoped(goal: Specification, fuel: int) -> Plan | None:
        if fuel <= 0 or not spend():
            return None
        try:
            key = (goal.contract, goal.required, fuel, tuple((_value_key(example.inputs), _value_key(example.output))
                                             for example in goal.examples))
        except (TypeError, RecursionError):
            key = None
        if key is not None and key in memo:
            return memo[key]
        active_key = None if key is None else (key[0], key[1], key[3])
        if active_key is not None and active_key in active:
            return None
        if active_key is not None:
            active.add(active_key)
        try:
            return search(goal, fuel, key)
        finally:
            if active_key is not None:
                active.remove(active_key)

    def search(goal: Specification, fuel: int, key: tuple[Any, ...] | None) -> Plan | None:
        for position, typ in enumerate(goal.contract.inputs):
            if typ == goal.contract.output:
                route = Given(typ, position)
                if valid(goal, route):
                    if key is not None:
                        memo[key] = route
                    return route
        for module in modules:
            pattern = module.manifest.contract
            if pattern.inputs or pattern.slots:
                continue
            binding = pattern.producing(goal.contract.output)
            if binding is None or frozenset(name for name, _ in binding) != pattern.variables:
                continue
            if not spend():
                return None
            route = Apply(module, (), binding=binding)
            if valid(goal, route):
                if key is not None:
                    memo[key] = route
                return route
        # A single pure application to available inputs is a complete shallow
        # route; trying it before recursive decompositions prevents elementary
        # slot bodies from being hidden behind unrelated witness branches.
        for module in modules:
            pattern = module.manifest.contract
            if not pattern.inputs or pattern.slots:
                continue
            matched = pattern.producing(goal.contract.output)
            if matched is None or any(value not in universe for _, value in matched):
                continue
            free = tuple(sorted(pattern.variables - dict(matched).keys()))
            for values in product(universe, repeat=len(free)):
                if not spend():
                    return None
                binding = tuple(sorted((*matched, *zip(free, values, strict=True))))
                instance = pattern.instance(binding)
                choices = tuple(tuple(Given(typ, position) for position, available in
                                      enumerate(goal.contract.inputs) if typ == available)
                                for typ in instance.inputs)
                for arguments in product(*choices):
                    if not spend():
                        return None
                    route = Apply(module, arguments, binding=binding)
                    if valid(goal, route):
                        if key is not None:
                            memo[key] = route
                        return route
        if goal.required:
            route = fallback(goal, fuel)
            if route is not None and valid(goal, route):
                if key is not None:
                    memo[key] = route
                return route
        parent_path = stats.path
        for module in sorted(modules, key=lambda module: not (queries is not None and
                                                               module.manifest.witness_queries)):
            stats.path = (*parent_path, module.manifest.ref)
            pattern = module.manifest.contract
            if module.manifest.witness is None:
                continue
            matched = pattern.producing(goal.contract.output)
            if matched is None or any(value not in universe for _, value in matched):
                continue
            free = tuple(sorted(pattern.variables - dict(matched).keys()))
            for values in product(universe, repeat=len(free)):
                if not spend():
                    return None
                binding = tuple(sorted((*matched, *zip(free, values, strict=True))))
                expert = pattern.instance(binding)
                options = (None,) if hints is None else chain((None,), hints(module, expert, goal))
                for arguments in options:
                    if not spend():
                        return None
                    for split in decompositions(module.manifest, Request(goal, expert, arguments, agree), queries):
                        if not spend():
                            return None
                        children: list[Plan] = []
                        for child in (*split.inputs, *split.slots):
                            result = solve(child, fuel - 1)
                            if result is None:
                                break
                            children.append(result)
                        else:
                            count = len(split.inputs)
                            route = Apply(module, tuple(children[:count]), tuple(children[count:]), binding)
                            if valid(goal, route):
                                if key is not None:
                                    memo[key] = route
                                return route
        stats.path = parent_path
        route = None if goal.required else fallback(goal, fuel)
        if route is not None and valid(goal, route):
            if key is not None:
                memo[key] = route
            return route
        return None

    return solve(target, depth)


_CONSTANT, _APPLIED, _DECOMPOSED = 0, 1, 2


def _ground_rules(modules: Sequence[Module], universe: tuple[TypeId, ...]) -> list[tuple[int, TypeId, int, Contract, Binding]]:
    """Every ground rule `propose` may try, grouped by output type and phase in its order."""
    rules = []
    for goal in universe:
        for index, module in enumerate(modules):
            pattern = module.manifest.contract
            binding = pattern.producing(goal)
            if not pattern.inputs and not pattern.slots and binding is not None and \
                    frozenset(name for name, _ in binding) == pattern.variables:
                rules.append((index, goal, _CONSTANT, pattern.instance(binding), binding))
        for phase in (_APPLIED, _DECOMPOSED):
            for index, module in enumerate(modules):
                pattern = module.manifest.contract
                if (phase == _APPLIED and (not pattern.inputs or pattern.slots)) or \
                        (phase == _DECOMPOSED and module.manifest.witness is None):
                    continue
                matched = pattern.producing(goal)
                if matched is None or any(value not in universe for _, value in matched):
                    continue
                free = tuple(sorted(pattern.variables - dict(matched).keys()))
                for values in product(universe, repeat=len(free)):
                    binding = tuple(sorted((*matched, *zip(free, values, strict=True))))
                    rules.append((index, goal, phase, pattern.instance(binding), binding))
    return rules


class NativeWitnessLibrary:
    """Experts without slots that run natively, with their rules set up once for many searches.

    ``libraries[i]`` is module ``i``'s native library: its ``nca_step_v2`` or ``nca_step_v1`` runs
    it and its ``nca_witness_v1`` or ``nca_witness_next_v1`` decomposes goals. Each search is
    ``propose``'s without hints, queries or a fallback, with its own memo and expansions, and with
    no execution budget beyond one step a rule.
    """

    def __init__(self, modules: Sequence[Module], libraries: Sequence[Path], contract: Contract, *,
                 types: Sequence[TypeId]) -> None:
        self._kernel = native.load("episodes")
        if self._kernel is None:
            raise RuntimeError("missing episodes extension")
        if len(libraries) != len(modules) or contract.slots:
            raise ValueError("one library per module and a contract without slots are required")
        if any(module.manifest.contract.slots or module.manifest.effects != frozenset() for module in modules):
            raise ValueError("native witness search takes pure experts without slots")
        self.modules, self.contract = tuple(modules), contract
        self._rules = _ground_rules(modules, tuple(dict.fromkeys(types)))
        ids: dict[TypeId, int] = {}
        def type_id(typ: TypeId) -> int:
            return ids.setdefault(typ, len(ids))
        paths = [native.library_path(library) for library in libraries]
        self._paths, self._path_ends = b"".join(paths), array("q", accumulate(map(len, paths)))
        columns: list[int] = []
        record_ends: list[int] = []
        for index, goal, phase, instance, _ in self._rules:
            columns += [index, type_id(goal), phase, *map(type_id, instance.inputs)]
            record_ends.append(len(columns))
        self._columns, self._record_ends = array("q", columns), array("q", record_ends)
        self._scope, self._goal = array("q", map(type_id, contract.inputs)), type_id(contract.output)

    def search(self, values: bytes, value_ends: array, target_ends: array, *, depth: int,
               expansions: int, room: int | None = None) -> tuple[array, array]:
        """Every target's route, packed: entries and where each target's ends (empty: none found).

        Each example is its input values and then its answer, one value ending at each of
        ``value_ends``; target t's examples end at example ``target_ends[t]``. ``room`` is the
        route entries first offered (16 a target unless given); more is offered when needed.
        """
        if room is not None and room < 0:
            raise ValueError("room must be non-negative")
        route_ends = array("q", bytes(8 * len(target_ends)))
        room = 16 * len(target_ends) if room is None else room
        while True:
            routes = array("q", bytes(8 * room))
            written = self._kernel.search_witnesses(
                self._paths, self._path_ends, self._columns, self._record_ends, self._scope, self._goal,
                values, value_ends, target_ends, depth, expansions, routes, route_ends)
            if written >= 0:
                return routes[:written], route_ends
            room = -2 - written

    def plan(self, route: Sequence[int]) -> Plan:
        """The plan a packed route stands for."""
        entries = iter(route)
        def decoded() -> Plan:
            entry = next(entries)
            if entry < 0:
                return Given(self.contract.inputs[-1 - entry], -1 - entry)
            index, _, _, instance, binding = self._rules[entry]
            return Apply(self.modules[index], tuple(decoded() for _ in instance.inputs), binding=binding)
        return decoded()


def propose_native(modules: Sequence[Module], libraries: Sequence[Path], target: Specification, *,
                   types: Sequence[TypeId], depth: int, expansions: int,
                   encode: Callable[[TypeId, Any], bytes]) -> Plan | None:
    """`propose` in one native call; ``encode`` gives a value's bytes as the libraries read them."""
    return propose_many_native(modules, libraries, [target], types=types, depth=depth,
                               expansions=expansions, encode=encode)[0]


def propose_many_native(modules: Sequence[Module], libraries: Sequence[Path], targets: Sequence[Specification], *,
                        types: Sequence[TypeId], depth: int, expansions: int,
                        encode: Callable[[TypeId, Any], bytes]) -> list[Plan | None]:
    """`propose` for targets sharing one contract, in one native call (see `NativeWitnessLibrary`)."""
    if not targets or any(target.contract != targets[0].contract or target.required or not target.examples
                          for target in targets):
        raise ValueError("targets need one contract, examples and no required inputs")
    library = NativeWitnessLibrary(modules, libraries, targets[0].contract, types=types)
    ports = (*library.contract.inputs, library.contract.output)
    pieces = [encode(typ, value) for target in targets for example in target.examples
              for typ, value in zip(ports, (*example.inputs, example.output), strict=True)]
    routes, route_ends = library.search(b"".join(pieces), array("q", accumulate(map(len, pieces))),
                                        array("q", accumulate(len(target.examples) for target in targets)),
                                        depth=depth, expansions=expansions)
    starts = (0, *route_ends[:-1])
    return [library.plan(routes[start:end]) if end > start else None
            for start, end in zip(starts, route_ends, strict=True)]
