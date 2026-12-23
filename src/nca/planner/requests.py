"""Discover concrete kernel requests from installed signatures and typed observations."""
from __future__ import annotations

from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass
import sys
from typing import overload

from nca.abi import Message, Module, Request, TypeId
from nca.planner.route_planner import PlannedOffers, ProducerIndex, RoutePlanner
from nca.planner.terms import Plan


class ProviderGroup(Sequence[Module]):
    """Read-only, installation-ordered view of providers for one request signature."""

    def __init__(self) -> None:
        self._items: list[Module] = []
        self._refs: dict[str, Module | None] = {}

    def _append(self, module: Module) -> None:
        ref = module.manifest.ref
        self._refs[ref] = None if ref in self._refs else module
        self._items.append(module)

    def __len__(self) -> int:
        return len(self._items)

    @overload
    def __getitem__(self, key: int) -> Module: ...

    @overload
    def __getitem__(self, key: slice) -> list[Module]: ...

    def __getitem__(self, key: int | slice) -> Module | list[Module]:
        return self._items[key]

    def by_ref(self, ref: str) -> Module | None:
        """Look up a unique installed provider without scanning its peers."""
        return self._refs.get(ref)


@dataclass(frozen=True)
class RequestCandidate:
    request: Request
    providers: ProviderGroup
    """Compatible declarations in installation order. Implementations remain unloaded."""


class RequestTemplates:
    """An append-only index of distinct request signatures, independent of expert weights."""

    def __init__(self, modules: Iterable[Module] = ()) -> None:
        self._firsts: list[Module] = []
        self._providers: dict[tuple[tuple[str, ...], str], ProviderGroup] = {}
        self._planner: RoutePlanner | None = None
        for module in modules:
            self.add(module)

    def add(self, module: Module) -> None:
        contract = module.manifest.contract
        signature = contract.inputs, contract.output
        if signature not in self._providers:
            self._providers[signature] = ProviderGroup()
            self._firsts.append(module)
        self._providers[signature]._append(module)

    def _native(self) -> RoutePlanner:
        """The Elisa planner over the first provider of each signature."""
        if self._planner is None:
            self._planner = RoutePlanner.available()
        self._planner.install(self._firsts[len(self._planner.modules):])
        return self._planner

    def candidates(self, messages: Sequence[Message], *, work: int | None = None) -> Iterator[RequestCandidate]:
        """Yield bindings lazily, including distinct values of the same type.

        Only ground result types inferred from the supplied inputs are offered.
        A template is a proposal. The resolver checks reachability and slot fillings.
        A finite work allowance charges each signature visit and each attempted operand match.
        """
        if work is not None and (type(work) is not int or work < 0):
            raise ValueError("binding work must be a nonnegative integer")
        found = self._native().offered([message.type_id for message in messages],
                                       -1 if work is None else min(work, sys.maxsize))
        for place, output, places in found:
            yield RequestCandidate(
                Request(output, tuple([(messages[i].type_id, messages[i].payload) for i in places])),
                self.providers(place))

    def offers(self, evidence: Sequence[Sequence[TypeId]], *, work: int | None = None,
               most: int | None = None) -> PlannedOffers:
        """What ``candidates`` finds for the types of each row of evidence, in one native call, as columns of
        numbers. ``most`` bounds the offers of a row. ``providers`` gives those of an offer's module."""
        return self._native().offers(evidence, work=-1 if work is None else work, most=-1 if most is None else most)

    def providers(self, place: int) -> ProviderGroup:
        """The providers of the signature that was the ``place``-th to be installed, from 0."""
        contract = self._firsts[place].manifest.contract
        return self._providers[contract.inputs, contract.output]

    def requests(self, messages: Sequence[Message]) -> Iterator[Request]:
        """Concrete type-based requests using the kernel's stable routing policy."""
        for candidate in self.candidates(messages):
            yield candidate.request


def bound_route(module: Module, inputs: tuple[str, ...], output: str, index: ProducerIndex | None,
                fuel: int) -> Plan | None:
    """Type-check a provider call on its explicitly bound operands and plan its slots.

    ``index`` has the modules that slots may use, ``module`` among them. Without slots it is not needed, but
    an index kept from call to call spares each a planner of its own."""
    if index is None and module.manifest.contract.slots:
        raise ValueError("planning a bound module slot requires a producer index")
    planner = RoutePlanner.available([module]) if index is None else index.planner
    return planner.bound(module, inputs, output, fuel)
