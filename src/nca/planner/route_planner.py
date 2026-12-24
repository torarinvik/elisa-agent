"""The Elisa planner over installed modules (``nca/native/planner``).

It keeps its results as modules are added. Here contracts are written as text,
and plans, which it returns as rows of numbers, become ``Plan`` objects.
"""

from __future__ import annotations

from array import array
import sys
from collections.abc import Callable, Collection, Iterable, Iterator, Sequence, Set
from dataclasses import dataclass
from functools import partial
from itertools import accumulate, chain, count, islice
from types import ModuleType
from typing import Any, overload

from nca import native
from nca.abi import Contract, Module, Request, TypeId
from nca.planner.terms import Apply, Given, Map, Plan, UnsupportedContract

MOST_STEPS = 1 << 24
"""The goals and priced choices one request may take before the planner gives it up."""

MOST_NESTED = 2000
"""How many goals may nest in one request. Each takes about 2 KB of the thread's stack."""

_UNSUPPORTED = {"Malformed": "malformed request types", "Open": "open request types",
                "Price": "a price is not a number or a length no count"}

_REASONS = ("Malformed", "Open", "Exceeded", "Unknown", "Price", "Unsupported")
"""Why a request of a batch was refused, numbered from 1."""


def contract_text(contract: Contract) -> str:
    """``contract`` as the native planner reads it, for example ``(?a -> ?b) seq[?a] -> seq[?b]``."""
    slots = [f"({' '.join((*inputs, '->', output))})" for inputs, output in contract.slots]
    return " ".join((*slots, *contract.inputs, "->", contract.output))


def _calls(module: Module) -> list[float]:
    """Each slot's worst-case and expected calls. A slot without a declaration is not charged."""
    manifest = module.manifest
    expected = manifest.calls if manifest.expected_calls is None else manifest.expected_calls
    return [number for slot in range(len(manifest.contract.slots)) for calls in (manifest.calls, expected)
            for number in ((calls[slot].fixed, calls[slot].per_element) if slot < len(calls) else (0.0, 0.0))]


Judge = Callable[[Module, Iterable[tuple[Plan, float, float]]], tuple[float, float]]


class RouteRequests:
    """Requests ``(available, goal)`` as the native planner reads them, to be asked of any library and
    again without writing them again. ``required`` has for each the positions its plan must use, or is
    empty where none must use any. ``called`` has for each the place in the library of the module that its
    plan must call on the request's types in their order, or -1, or is empty where none must; only
    ``RoutePlanner.routes`` answers such requests."""

    def __init__(self, requests: Iterable[tuple[Sequence[TypeId], TypeId]],
                 required: Sequence[Set[int]] = (), called: Sequence[int] = ()) -> None:
        rows = list(requests)
        lines = [" ".join((*available, "->", goal)) for available, goal in rows]
        self.text = "\n".join(lines).encode()
        if self.text.count(b"\n") >= len(lines) > 0:
            # A line of its own would shift the requests after it.
            self.text = "\n".join(["-" if "\n" in line else line for line in lines]).encode()
        self.inputs = array("q", [len(available) for available, _ in rows])
        self.required, self.required_ends = array("q"), array("q")
        if required and len(required) != len(rows):
            raise ValueError("give the required positions of every request or of none")
        if called and len(called) != len(rows):
            raise ValueError("give the module to call of every request or of none")
        self.called = array("q", called)
        for positions in required:
            self.required.extend(sorted(positions))
            self.required_ends.append(len(self.required))

    def __len__(self) -> int:
        return len(self.inputs)


class PlannedRoutes(Sequence[Plan | None]):
    """Each request's plan, or ``None`` where it has none. Plans are built when the first is read.

    Reading the plan of a refused request raises what asking for it alone raises."""

    def __init__(self, planner: RoutePlanner, batch: Any) -> None:
        kernel = planner.kernel
        self.planner, self._batch = planner, batch
        self._numbers: memoryview = kernel.batch_plans(batch)
        self.runs: memoryview = kernel.batch_runs(batch)
        """How many of the modules installed first each plan is from."""
        self.statuses: memoryview = kernel.batch_statuses(batch)
        """0 for each request that was answered."""
        self._plans: dict[int, Plan] | None = None

    def programs(self, calls: Sequence[int]) -> tuple[memoryview, memoryview, memoryview]:
        """Each plan as a program of the slotted runner (THEORY §20.27).

        ``calls[rule]`` is the runner's call for each module, or -1 for one it cannot call.
        Gives the programs' words, where each one ends, and each request's status. A request
        without a plan has no words, and a plan with a map or a module without a call is
        unsupported."""
        kernel = self.planner.kernel
        made = kernel.programs(self.planner.native, self._batch, calls)
        return kernel.program_words(made), kernel.program_ends(made), kernel.program_statuses(made)

    def __len__(self) -> int:
        return len(self._numbers)

    @overload
    def __getitem__(self, index: int) -> Plan | None: ...

    @overload
    def __getitem__(self, index: slice) -> Sequence[Plan | None]: ...

    def __getitem__(self, index: int | slice) -> Plan | None | Sequence[Plan | None]:
        if isinstance(index, slice):
            return [self[item] for item in range(*index.indices(len(self)))]
        number = self._numbers[index]
        if status := self.statuses[index]:
            raise self.planner.refusal(index, status)
        if self._plans is None:
            self._plans = self.planner.decoded(self.planner.kernel.batch_nodes(self._batch).tolist())
        return self._plans.get(number)


class PlannedPrices:
    """The plans of each request for each query, the cheapest first.

    ``costs`` and ``risks`` have them one after the other, those of cell ``c`` up to ``ends[c]``. The cells
    go through the requests and fastest through the queries."""

    def __init__(self, planner: RoutePlanner, batch: Any, queries: int) -> None:
        kernel = planner.kernel
        self.planner, self._batch, self._queries = planner, batch, queries
        self._numbers: memoryview = kernel.price_plans(batch)
        self._plans: dict[int, Plan] | None = None
        self.ends: memoryview = kernel.price_ends(batch)
        self.costs: memoryview = kernel.price_costs(batch)
        self.risks: memoryview = kernel.price_risks(batch)
        self.statuses: memoryview = kernel.price_statuses(batch)
        """0 for each request that was answered."""

    def options(self, request: int, query: int = 0) -> list[tuple[Plan, float, float]]:
        """The plans of one request for one query with their costs and error bounds. A refused request raises
        what asking for it alone raises."""
        if status := self.statuses[request]:
            raise self.planner.refusal(request, status)
        cell = range(len(self.statuses))[request] * self._queries + range(self._queries)[query]
        if self._plans is None:
            self._plans = self.planner.decoded(self.planner.kernel.price_nodes(self._batch).tolist())
        first = self.ends[cell - 1] if cell else 0
        return [(self._plans[self._numbers[place]], self.costs[place], self.risks[place])
                for place in range(first, self.ends[cell])]


class PlannedOffers:
    """What each row of evidence allows to ask. Row ``r`` has the offers up to ``ends[r]``: ``modules`` has the
    place of each one's module and ``outputs`` the number of the type it gives, which ``planner.type_name``
    names. The places in its row of the evidence each takes follow in ``places``, those of row ``r`` up to
    ``place_ends[r]``."""

    def __init__(self, planner: RoutePlanner, batch: Any) -> None:
        kernel = planner.kernel
        self.planner = planner
        self.ends: memoryview = kernel.offer_ends(batch)
        self.modules: memoryview = kernel.offer_rules(batch)
        self.outputs: memoryview = kernel.offer_outputs(batch)
        self.place_ends: memoryview = kernel.offer_place_ends(batch)
        self.places: memoryview = kernel.offer_places(batch)


class RoutePlanner:
    """The native planner with ``modules`` installed in order."""

    def __init__(self, kernel: ModuleType, modules: Sequence[Module] = (),
                 twin_of: RoutePlanner | None = None) -> None:
        """``twin_of`` is a planner to start from, which stays as it is."""
        self.modules: list[Module] = [] if twin_of is None else list(twin_of.modules)
        self.places: dict[int, int] = {} if twin_of is None else dict(twin_of.places)
        """Where each module, by its identity, is installed."""
        self.kernel = kernel
        self.native: Any = kernel.create(MOST_STEPS, MOST_NESTED) if twin_of is None else kernel.twin(twin_of.native)
        self._types: list[TypeId] = []
        self._plans: dict[int, Plan] = {}
        self._stand_ins: dict[int, Module] = {}
        self.install(modules)

    @classmethod
    def available(cls, modules: Sequence[Module] = ()) -> RoutePlanner:
        """A planner of the compiled kernel."""
        return cls(native.required("planner"), modules)

    def install(self, modules: Sequence[Module]) -> None:
        """Install further modules after the others. No route found before changes (Theorem 3.3)."""
        if modules:
            self.kernel.install(
                self.native, "\n".join([contract_text(m.manifest.contract) for m in modules]).encode(),
                [float(m.manifest.cost) for m in modules], [calls for m in modules for calls in _calls(m)])
            self.places.update(zip(map(id, modules), count(len(self.modules))))
            self.modules += modules

    def shallow(self, available: Sequence[TypeId], goal: TypeId, fuel: int, required: Set[int]) -> Plan | None:
        """The first plan at the least depth."""
        found = self._ask(self.kernel.shallow, available, goal, fuel, required)
        return self.decoded(found["nodes"]).get(found["plan"])

    def disjoint(self, available: Sequence[TypeId], goal: TypeId, fuel: int, count: int,
                 shared: Callable[[Module], bool]) -> list[Plan]:
        """Up to ``count`` plans, each the first at the least depth of the modules that none before it calls.
        ``shared`` is asked of the modules of each plan and admits those that others may call too."""
        found = self._ask(self.kernel.disjoint, available, goal, fuel, (), tuple(self.modules), shared, count)
        return list(map(self.decoded(found["nodes"]).__getitem__, found["plans"]))

    def stable(self, available: Sequence[TypeId], goal: TypeId, fuel: int, required: Set[int],
               ) -> tuple[int, Plan | None]:
        """The plan of the shortest prefix of the modules that has one and that prefix's length, or the
        number of modules and ``None``."""
        found = self._ask(self.kernel.stable, available, goal, fuel, required)
        return found["run"], self.decoded(found["nodes"]).get(found["plan"])

    def resolved(self, names: Any, request: Request, fuel: int, chain: Sequence[str]) -> Plan | None:
        """The stable plan without the modules that ``chain`` names, or one that calls the module that the request names on
        its types in their order. ``names`` are the kernel's, of every installed module."""
        number = self.asked(self.kernel.resolve, names, request.types, request.type_id, fuel,
                            tuple(request.required), chain, request.provider)
        if number >= 0 and number not in self._plans:
            self.decoded(self.kernel.described(self.native, number))
        return self._plans.get(number)

    def made_by(self, nodes: Sequence[Plan], available: Sequence[TypeId]) -> TypeId | None:
        """The type that a plan of installed modules makes, or ``None`` if a part of it does not fit. ``nodes`` are all of
        its nodes, each after those that it is made of."""
        types, places, rows, words, ends = list(available), {}, {}, array("q"), array("q")

        def place(type_id: TypeId) -> int:
            if type_id not in places:
                places[type_id] = len(types)
                types.append(type_id)
            return places[type_id]

        for row, node in enumerate(nodes):
            rows[id(node)] = row
            if isinstance(node, Given):
                # A position below nought is none that there is, and -1 says that the plan names none.
                position = -1 if node.position is None else node.position if node.position >= 0 else sys.maxsize
                words.extend((-1, place(node.type_id), position))
            elif isinstance(node, Map):
                words.extend((-2, place(node.element), rows[id(node.body)], rows[id(node.source)]))
            else:
                contract, binding = node.module.manifest.contract, dict(node.binding)
                if (len(node.args) != len(contract.inputs) or len(node.slots) != len(contract.slots)
                        or len(binding) != len(node.binding) or binding.keys() != contract.variables):
                    return None
                words.extend((self.places[id(node.module)], *(rows[id(part)] for part in (*node.args, *node.slots)),
                              *(place(binding[name]) for name in sorted(binding))))
            ends.append(len(words))
        try:
            made = self.kernel.plan_type(self.native, types, len(available), words, ends)
        except self.kernel.PlannerError as error:
            if error.variant not in ("Malformed", "Open"):
                raise
            return None
        return None if made < 0 else self.type_name(made)

    def routes(self, requests: RouteRequests, fuel: int, *, stable: bool = False) -> PlannedRoutes:
        """The plan of every request in one call: the first at the least depth, or with ``stable`` the one
        of the shortest prefix of the modules that has any. Each request has its own steps."""
        return PlannedRoutes(self, self.kernel.routes(
            self.native, requests.text, requests.inputs, fuel, requests.required, requests.required_ends,
            requests.called, stable))

    def bound(self, module: Module, inputs: Sequence[TypeId], output: TypeId, fuel: int) -> Plan | None:
        """The plan that calls ``module``, an installed one, on ``inputs`` in their order."""
        found = self._ask(self.kernel.bound, inputs, output, fuel, (), self.places[id(module)])
        return self.decoded(found["nodes"]).get(found["plan"])

    def offers(self, evidence: Sequence[Sequence[TypeId]], *, work: int = -1, most: int = -1) -> PlannedOffers:
        """What the modules can be asked given each row of evidence, in one call. ``work`` bounds the modules
        and choices tried for a row and ``most`` its offers."""
        return PlannedOffers(self, self.asked(
            self.kernel.offers, "\n".join(chain.from_iterable(evidence)).encode(),
            [*accumulate(map(len, evidence))], work, most))

    def offered(self, evidence: Sequence[TypeId], work: int = -1) -> Iterator[tuple[int, TypeId, tuple[int, ...]]]:
        """The offers for one row of evidence as they are read: the place of the module, the type it would
        give and the places of the evidence it would take."""
        return self._further(self.asked(self.kernel.offer_search, "\n".join(evidence).encode(), len(evidence), work))

    def _further(self, search: Any) -> Iterator[tuple[int, TypeId, tuple[int, ...]]]:
        most = 8
        while True:
            found = self.kernel.more_offers(self.native, search, most)
            places = iter(found["places"])
            for rule, output in zip(found["rules"], found["outputs"]):
                yield rule, self.type_name(output), tuple(islice(places, len(self.modules[rule].manifest.contract.inputs)))
            if len(found["rules"]) < most:
                return
            most = min(4 * most, 2048)

    def priced(self, available: Sequence[TypeId], goal: TypeId, fuel: int, required: Set[int], length: int,
               expected: bool, errors: Sequence[float] = (), *, judged: Sequence[int] = (),
               judge: Judge | None = None) -> list[tuple[Plan, float, float]]:
        """The cheapest plan with its cost and 0. With each module's error rate, negative or not a number
        where it is unknown, every plan no other beats in cost and error bound, with both.

        ``judge`` says what the slots of the modules at the places ``judged``, in rising order, come to with the plans in
        them, each with its cost and its error bound, where that is not their sum."""
        count = length if type(length) is int and length < 1 << 63 else -1
        if judged:
            assert judge is not None
            found = self._ask(self.kernel.priced_by, available, goal, fuel, required, count, expected, errors, judged,
                              partial(self._judged, judge), len(self._types))
        else:
            found = self._ask(self.kernel.priced, available, goal, fuel, required, count, expected, errors)
        plans = self.decoded(found["nodes"])
        return [(plans[plan], cost, risk) for plan, cost, risk in zip(found["plans"], found["costs"], found["risks"])]

    def _judged(self, judge: Judge, place: int, types: str, nodes: tuple[int, ...], plans: tuple[int, ...],
                costs: tuple[float, ...], errors: tuple[float, ...]) -> tuple[float, float]:
        self._types += types.split()
        return judge(self.modules[place], zip(map(self.decoded(nodes).__getitem__, plans), costs, errors))

    def prices(self, requests: RouteRequests, lengths: Sequence[int], fuel: int, *, expected: bool = False,
               rates: Sequence[float] = (), max_error: float | None = None) -> PlannedPrices:
        """The cheapest plan of every request for a query of each length, in one call.

        ``rates`` has a row for each query with each module's error rate, negative or not a number where that is
        unknown, as ``RiskProgram.evaluate`` gives them.
        A query then gets every plan no other beats in cost and error bound, or with ``max_error`` the
        cheapest whose bound is at most that."""
        if max_error is not None and not max_error >= 0:
            raise ValueError("an error bound is not negative")
        if requests.called:
            raise ValueError("prices are not given for a module to call")
        return PlannedPrices(self, self.kernel.prices(
            self.native, requests.text, requests.inputs, fuel, requests.required, requests.required_ends, lengths,
            rates, -1.0 if max_error is None else max_error, expected), len(lengths))

    def subset_prices(self, available: Sequence[TypeId], goal: TypeId, optional: Sequence[int],
                      masks: Sequence[int] | bytes | bytearray | memoryview, lengths: Sequence[int], fuel: int, *,
                      required: Set[int] = frozenset(), expected: bool = False,
                      costs: array[float] | memoryview | None = None) -> array[float] | memoryview:
        """The cost of the cheapest plan for each subset of the inputs, not a number where it has none.

        ``masks`` has a row for each entry of ``lengths``, and in it a byte for each input at a place in
        ``optional``, 0 where that is missing. The costs go into ``costs`` where it is given. The ways to
        meet the goal are worked out once, with every input there."""
        if len(masks) != len(optional) * len(lengths):
            raise ValueError("give a mask of the optional inputs for each length")
        if costs is None:
            costs = array("d", bytes(8 * len(lengths)))
        self._ask(self.kernel.subset_prices, available, goal, fuel, required, optional, masks, lengths, expected, costs)
        return costs

    def gaps(self, available: Sequence[TypeId], goal: TypeId, fuel: int, required: Set[int], arity: int,
             stand_in: Callable[[Contract], Module]) -> list[tuple[Contract, Plan]]:
        """Every contract with up to ``arity`` inputs that would give the request a route, and that route, with
        ``stand_in`` of the contract in it."""
        twin = RoutePlanner(self.kernel, twin_of=self)
        found = twin._ask(self.kernel.gaps, available, goal, fuel, required, arity)
        contracts = twin.contracts(found)
        twin._stand_ins = dict(zip(found["experts"], map(stand_in, contracts)))
        plans = twin.decoded(found["nodes"])
        return [(contract, plans[plan]) for contract, plan in zip(contracts, found["plans"])]

    def connectors(self, available: Sequence[TypeId], goal: TypeId, most: int,
                   refused: Set[tuple[TypeId, TypeId]]) -> list[tuple[TypeId, TypeId]] | None:
        """The new connectors on a way to the goal that needs the fewest, at most ``most``, or ``None``."""
        pairs = "\n".join([f"{source} -> {target}" for source, target in sorted(refused)]).encode()
        found = [int(term) for term in self._ask(self.kernel.connectors, available, goal, 1, (), most, pairs)]
        if found == [-1]:
            return None
        return [(self.type_name(source), self.type_name(target)) for source, target in zip(found[::2], found[1::2])]

    def contracts(self, turn: dict[str, list[int]]) -> list[Contract]:
        """The contracts whose inputs stand row after row."""
        starts = [0, *turn["ends"]]
        return [Contract(tuple(map(self.type_name, turn["inputs"][first:stop])), self.type_name(output))
                for first, stop, output in zip(starts, starts[1:], turn["outputs"])]

    def repairing(self, available: Sequence[TypeId], goal: TypeId, fuel: int, required: Set[int], attempts: int, missing: int,
                  arity: int, ranked: bool, media: Sequence[TypeId] | None, hubs: Sequence[TypeId]) -> Repairing:
        """A repair of this library for a request; ``media`` allows a medium, unless one of ``hubs`` leads to the goal."""
        return Repairing(self, self._ask(self.kernel.begin_repair, available, goal, fuel, required, attempts, missing, arity,
                                         ranked, media is not None, "\n".join(media or ()).encode(), "\n".join(hubs).encode()))

    def refusal(self, index: int, status: int) -> Exception:
        """Why request ``index`` was refused, as an error to raise."""
        reason = _REASONS[status - 1]
        if reason in _UNSUPPORTED:
            return UnsupportedContract(f"request {index}: {_UNSUPPORTED[reason]}")
        error = self.kernel.PlannerError(f"request {index}: PlannerError.{reason}")
        error.code, error.variant = status, reason
        return error

    def _ask(self, search: Any, available: Sequence[TypeId], goal: TypeId, fuel: int, required: Set[int] | tuple[()],
             *rest: Any) -> Any:
        return self.asked(search, " ".join((*available, "->", goal)).encode(), len(available), fuel,
                          sorted(required), *rest)

    def asked(self, search: Any, *question: Any) -> Any:
        """What a native function answers for this planner. What it cannot search raises ``UnsupportedContract``."""
        try:
            return search(self.native, *question)
        except self.kernel.PlannerError as error:
            reason = _UNSUPPORTED.get(error.variant)
            if reason is None:
                raise
            raise UnsupportedContract(reason) from error

    def decoded(self, words: Sequence[int]) -> dict[int, Plan]:
        """The plans found so far by their numbers, with those ``words`` describes."""
        plans, at = self._plans, 0
        while at < len(words):
            number, first = words[at], at + 2
            at = first + words[at + 1]
            if number not in plans:
                plans[number] = self._plan(words[first], words[first + 1:at])
        return plans

    def _plan(self, kind: int, words: list[int]) -> Plan:
        plans = self._plans
        if kind == -1:
            return Given(self.type_name(words[0]), None if words[1] < 0 else words[1])
        if kind == -2:
            return Map(self.type_name(words[0]), plans[words[1]], plans[words[2]])
        module = self.modules[kind] if kind < len(self.modules) else self._stand_ins[kind]
        contract = module.manifest.contract
        arguments = len(contract.inputs)
        slots = arguments + len(contract.slots)
        return Apply(module, tuple([plans[node] for node in words[:arguments]]),
                     tuple([plans[node] for node in words[arguments:slots]]),
                     tuple(zip(sorted(contract.variables), map(self.type_name, words[slots:]))))

    def type_name(self, number: int) -> TypeId:
        """The type with this number."""
        if number >= len(self._types):
            self._types += self.kernel.type_names(self.native, len(self._types)).decode().split()
        return self._types[number]


class ProducerIndex:
    """A library to which modules may be added between requests. The routes found for it stay (Theorem 12.18)."""

    def __init__(self, modules: Sequence[Module] = ()) -> None:
        self.modules: list[Module] = list(modules)
        self._planner: RoutePlanner | None = None

    @property
    def size(self) -> int:
        return len(self.modules)

    @property
    def planner(self) -> RoutePlanner:
        """The native planner over the modules, made when it is first asked."""
        if self._planner is None:
            self._planner = RoutePlanner.available()
        self._planner.install(self.modules[len(self._planner.modules):])
        return self._planner

    def append(self, module: Module) -> None:
        """Install a module after the others."""
        self.modules.append(module)

    def extend(self, modules: Sequence[Module]) -> None:
        """Install modules, in this order after the others."""
        self.modules += modules

    def replace(self, position: int, module: Module) -> None:
        """Swap the module at ``position`` for one with the same contract. Routes name modules, so they are found anew."""
        old = self.modules[position]
        if old.manifest.contract != module.manifest.contract:
            raise ValueError(f"contract mismatch replacing {old.manifest.module_id}")
        self.modules[position] = module
        self._planner = None

    def without(self, positions: Collection[int]) -> ProducerIndex:
        """An index of the modules other than those at ``positions``."""
        return ProducerIndex([module for place, module in enumerate(self.modules) if place not in positions])


@dataclass(frozen=True)
class Reached:
    """There is a route now, after so many requests."""

    route: Plan
    requests: int


@dataclass(frozen=True)
class Wanted:
    """An expert with this contract is asked for."""

    contract: Contract


@dataclass(frozen=True)
class Ranking:
    """Each of these contracts would complete the route alone, and is to be given its worth."""

    contracts: Sequence[Contract]


class Founding:
    """A medium is to be founded on the goal."""


class Repairing:
    """A repair as the kernel goes on with it. Each turn but the last is answered before the next one is asked for."""

    def __init__(self, planner: RoutePlanner, native: Any) -> None:
        self._planner, self._native = planner, native

    def next(self) -> Reached | Wanted | Ranking | Founding | None:
        """What the repair says next, or ``None`` if there is no route to be had."""
        turn = self._planner.asked(self._planner.kernel.next_step, self._native)
        match turn["kind"]:
            case 0:
                return Reached(self._planner.decoded(turn["nodes"])[turn["plan"]], turn["requests"])
            case 1:
                return Wanted(self._planner.contracts(turn)[0])
            case 2:
                return Ranking(self._planner.contracts(turn))
            case 3:
                return Founding()
        return None

    def supplied(self) -> None:
        """The first expert installed since is the one wanted."""
        self._planner.kernel.supplied(self._planner.native, self._native)

    def refused(self) -> None:
        self._planner.kernel.refused(self._native)

    def ranked(self, worths: Sequence[float]) -> None:
        self._planner.kernel.ranked(self._native, worths)

    def founded(self, hub: TypeId) -> None:
        """The type ``hub`` is joined to the goal both ways by experts installed since."""
        self._planner.asked(self._planner.kernel.founded, self._native, hub.encode())


def plan_batch(modules: Sequence[Module], requests: Iterable[tuple[Sequence[TypeId], TypeId]] | RouteRequests, *,
               fuel: int = 8, required: Sequence[Set[int]] = (), stable: bool = False) -> PlannedRoutes:
    """Plan many requests over one library in one native call, each as ``plan`` or, with ``stable``,
    ``plan_stable`` does. Keep a ``RoutePlanner`` and use its ``routes`` to ask a library again."""
    if not isinstance(requests, RouteRequests):
        requests = RouteRequests(requests, required)
    elif required:
        raise ValueError("written requests have their required positions already")
    return RoutePlanner.available(modules).routes(requests, fuel, stable=stable)
