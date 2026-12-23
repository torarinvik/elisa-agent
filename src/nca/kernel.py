"""The kernel's request resolver.

Mirrors ``NCA.resolve`` (``lean/NCA/Execution/Request.lean``): a request is planned with
the stable planner over the installed modules minus every module in the
request chain. Resolution is proved well-typed (``resolve_sound``), never
re-enters the chain (``resolve_avoids``), and nested request chains are no
longer than the number of installed modules (``RequestChain.length_le``).

``Kernel(recursive=True)`` excludes no one, so an expert may ask its own
question again. Termination then rests on the runtime's budgets, which
decrease with every invocation (``NCA.serve``); chain exclusion is the
default.

With an ``acquire`` hook, a request no installed expert can serve becomes a
typed sub-goal: the kernel asks the hook for the fewest missing connectors
through ``planner.gaps.repair`` (``NCA.Repair``), installs what it supplies and
serves the request through them. Acquired experts are appended, so every route found
before remains (Theorem 3.3).

A host may also append installed modules between requests. One native planner
serves every chain and keeps the plans found for earlier requests. A route that
needs only modules installed before the first of a chain serves that chain too.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from typing import Any

from nca.abi import Contract, Module, Request, TypeId
from nca.planner import Plan, ProducerIndex
from nca.planner.gaps import Acquire, repair
from nca.planner.requests import RequestTemplates


class Kernel:
    def __init__(self, modules: Sequence[Module], recursive: bool = False,
                 index: ProducerIndex | None = None, acquire: Acquire | None = None,
                 attempts: int = 8, missing: int = 1,
                 media: Sequence[TypeId] | None = None, *, arity: int = 1,
                 priority: Callable[[Contract], float] | None = None, fuel: int = 8) -> None:
        """``index``, if given, must index exactly ``modules``; it is shared.
        ``acquire`` is asked at most ``attempts`` times per request, for
        routes needing at most ``missing`` new connectors, inventing media
        grown over the types in ``media`` if given. ``arity`` bounds acquired
        input counts and ``priority`` scores valid single-gap candidates.
        ``fuel`` bounds planning depth, separately from runtime execution budgets."""
        self.modules = tuple(modules)
        self._library = ProducerIndex(self.modules) if index is None else index
        self._borrowed = index is not None
        self._names: Any = None
        """The kernel's names of the installed modules, given when a request is first planned."""
        self._templates: RequestTemplates | None = None
        self.acquire, self.attempts, self.missing = acquire, attempts, missing
        self.media = media
        self.arity, self.priority = arity, priority
        self.fuel = fuel
        self.acquired: list[Module] = []
        self.recursive = recursive
        self.requests = 0

    @property
    def templates(self) -> RequestTemplates:
        """Manifest-derived proposals, built when first used and maintained on installation."""
        if self._templates is None:
            self._templates = RequestTemplates(self.modules)
        return self._templates

    def install(self, modules: Sequence[Module]) -> None:
        """Append providers between decisions; an existing resolved route keeps its priority."""
        added = tuple(modules)
        if not added:
            return
        if self._borrowed:
            # The caller's library stays as it is.
            self._library, self._borrowed = ProducerIndex(self.modules), False
        self.modules += added
        self._library.extend(added)
        if self._names is not None:
            self._name(added)
        if self._templates is not None:
            for module in added:
                self._templates.add(module)

    def _name(self, modules: Sequence[Module]) -> None:
        manifests = [module.manifest for module in modules]
        self._library.planner.kernel.name_experts(
            self._names, [manifest.module_id for manifest in manifests], [manifest.ref for manifest in manifests])

    def plan(self, request: Request, chain: tuple[str, ...] = ()) -> Plan | None:
        """Plan with installed manifests, without acquiring or running an expert."""
        planner = self._library.planner
        if self._names is None:
            self._names = planner.kernel.expert_names()
            self._name(self.modules)
        if self.fuel <= 0 or any(not 0 <= place < len(request.inputs) for place in request.required):
            return None
        return planner.resolved(self._names, request.types, request.type_id, self.fuel, request.required,
                                () if self.recursive else chain, request.provider)

    def resolve(self, request: Request, chain: tuple[str, ...]) -> Plan | None:
        self.requests += 1
        route = self.plan(request, chain)
        if route is not None or self.acquire is None or request.provider is not None:
            return route
        excluded = frozenset() if self.recursive else frozenset(chain)
        usable = [m for m in self.modules if m.manifest.module_id not in excluded]
        repaired = repair(usable, request.types, request.type_id, self.acquire, self.attempts,
                          self.missing, fuel=self.fuel, media=self.media, arity=self.arity,
                          priority=self.priority, required=request.required)
        if repaired is None:
            return None
        self.install(repaired.acquired)
        self.acquired += repaired.acquired
        return repaired.route
